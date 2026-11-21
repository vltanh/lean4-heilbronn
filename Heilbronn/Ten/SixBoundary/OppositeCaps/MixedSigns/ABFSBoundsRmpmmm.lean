module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route BoundsRmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.BoundsRmpmmm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf10 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,8,5) true) :: tb10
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨1,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 6 8 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 38, 24], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 0, [7, 41, 25], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [64, 56, 62, 59, 17], ⟨areaIndex (0,4,1), true, (139953/1000000)⟩⟩, ⟨.polynomial 2, [49, 44, 48, 45, 10], ⟨areaIndex (2,3,5), true, (6239/50000)⟩⟩, ⟨.polynomial 3, [45, 40, 44, 43, 2], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 4, [50, 36, 48, 37, 7], ⟨areaIndex (2,3,4), true, (11851/125000)⟩⟩, ⟨.polynomial 4, [51, 37, 49, 38, 15], ⟨areaIndex (3,1,8), true, (99119/1000000)⟩⟩, ⟨.polynomial 5, [4, 34, 62, 36, 20], ⟨areaIndex (4,1,8), true, (32919/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,8), true, (32919/250000)⟩, ⟨areaIndex (3,1,8), true, (99119/1000000)⟩, ⟨areaIndex (2,3,4), true, (11851/125000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (2,3,5), true, (6239/50000)⟩, ⟨areaIndex (0,4,1), true, (139953/1000000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [74, 32, 61, 49, 19], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩, ⟨.polynomial 7, [41, 34, 39, 38, 12], ⟨areaIndex (4,1,6), true, (164701/1000000)⟩⟩, ⟨.polynomial 8, [73, 34, 63, 48, 9], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 9, [53, 62, 40, 75, 52, 67, 18], ⟨areaIndex (0,5,6), true, (120287/1000000)⟩⟩, ⟨.polynomial 10, [44, 59, 2, 70, 42, 67, 22], ⟨areaIndex (3,4,6), true, (107219/1000000)⟩⟩, ⟨.polynomial 11, [46, 52, 42, 57, 45, 8, 16], ⟨areaIndex (2,4,6), true, (96953/1000000)⟩⟩, ⟨.polynomial 12, [70, 7, 61, 46, 69, 44, 28], ⟨areaIndex (4,6,8), true, (56543/500000)⟩⟩, ⟨.polynomial 13, [77, 39, 47, 68, 75, 43, 27], ⟨areaIndex (3,5,7), true, (15167/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7), true, (15167/125000)⟩, ⟨areaIndex (4,6,8), true, (56543/500000)⟩, ⟨areaIndex (2,4,6), true, (96953/1000000)⟩, ⟨areaIndex (3,4,6), true, (107219/1000000)⟩, ⟨areaIndex (0,5,6), true, (120287/1000000)⟩, ⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (4,1,6), true, (164701/1000000)⟩, ⟨areaIndex (2,5,7), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [80, 4, 11], ⟨areaIndex (0,2,5), true, (162657/500000)⟩⟩, ⟨.polynomial 15, [76, 73, 4], ⟨areaIndex (0,3,4), true, (293219/1000000)⟩⟩, ⟨.polynomial 16, [74, 65, 3], ⟨areaIndex (0,4,8), true, (149543/500000)⟩⟩, ⟨.polynomial 17, [72, 8, 43], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 18, [0], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 19, [50], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [41, 8, 78, 86, 2, 63, 51], ⟨areaIndex (5,1,6), true, (33747/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [42, 9, 79, 87, 76, 14, 51], ⟨areaIndex (5,6,7), true, (1546/15625)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,6,7), true, (1546/15625)⟩, ⟨areaIndex (5,1,6), true, (33747/100000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (297043/1000000)⟩, ⟨areaIndex (0,5,1), true, (297043/1000000)⟩, ⟨areaIndex (0,4,8), true, (149543/500000)⟩, ⟨areaIndex (0,3,4), true, (293219/1000000)⟩, ⟨areaIndex (0,2,5), true, (162657/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [43, 10, 80, 88, 13, 62, 50], ⟨areaIndex (1,6,7), true, (30151/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [41, 61, 73, 89, 86, 21, 9], ⟨areaIndex (3,5,6), true, (817/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 0, 14, 85, 7, 57, 53], ⟨areaIndex (4,6,8), true, (131419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [38, 51, 16, 80, 45, 44], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [39, 52, 17, 81, 11, 69], ⟨areaIndex (2,5,7), true, (8977/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [40, 53, 18, 82, 94, 35], ⟨areaIndex (2,1,7), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 54, 19, 83, 12, 63, 62], ⟨areaIndex (3,4,7), true, (94911/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 55, 20, 84, 10, 34], ⟨areaIndex (3,1,7), false, (293811/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,7), false, (293811/500000)⟩, ⟨areaIndex (3,4,7), true, (94911/500000)⟩, ⟨areaIndex (2,1,7), false, (589683/1000000)⟩, ⟨areaIndex (2,5,7), true, (8977/62500)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (4,6,8), true, (131419/1000000)⟩, ⟨areaIndex (3,5,6), true, (817/5000)⟩, ⟨areaIndex (1,6,7), true, (30151/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [43, 56, 21, 85, 13, 59, 24], ⟨areaIndex (4,7,8), true, (127489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 54, 80, 84, 100, 78, 76], ⟨areaIndex (2,3,6), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, true⟩, [40, 11, 73, 29, 39, 34], ⟨areaIndex (5,6,9), false, (6269/10000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 10, 71, 74, 76, 6], ⟨areaIndex (2,5,6), true, (16513/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [6, 11, 72, 75, 30, 68, 5], ⟨areaIndex (3,4,6), true, (10111/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 61, 63, 65, 93, 25, 88], ⟨areaIndex (0,6,7), true, (1522/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 58, 60, 14, 18, 89, 87], ⟨areaIndex (0,1,7), true, (123269/1000000)⟩⟩, ⟨.polynomial 20, [20, 49], ⟨areaIndex (4,1,8), true, (7093/40000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,8), true, (7093/40000)⟩, ⟨areaIndex (0,1,7), true, (123269/1000000)⟩, ⟨areaIndex (0,6,7), true, (1522/15625)⟩, ⟨areaIndex (3,4,6), true, (10111/62500)⟩, ⟨areaIndex (2,5,6), true, (16513/125000)⟩, ⟨areaIndex (5,6,9), false, (6269/10000)⟩, ⟨areaIndex (2,3,6), true, (28993/250000)⟩, ⟨areaIndex (4,7,8), true, (127489/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [104, 28, 4], ⟨areaIndex (0,2,5), true, (345391/1000000)⟩⟩, ⟨.polynomial 22, [105, 3, 77], ⟨areaIndex (0,2,7), true, (17713/62500)⟩⟩, ⟨.polynomial 23, [101, 98, 5], ⟨areaIndex (0,3,4), true, (5434/15625)⟩⟩, ⟨.polynomial 24, [99, 90, 16], ⟨areaIndex (0,4,8), true, (317419/1000000)⟩⟩, ⟨.polynomial 25, [97, 5, 68], ⟨areaIndex (0,5,1), true, (309269/1000000)⟩⟩, ⟨.polynomial 26, [11, 84, 75], ⟨areaIndex (2,3,1), true, (75493/250000)⟩⟩, ⟨.polynomial 27, [85, 82, 21], ⟨areaIndex (2,1,7), true, (76651/250000)⟩⟩, ⟨.polynomial 4, [1, 78, 90, 79, 49], ⟨areaIndex (2,3,4), true, (6119/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,4), true, (6119/62500)⟩, ⟨areaIndex (2,1,7), true, (76651/250000)⟩, ⟨areaIndex (2,3,1), true, (75493/250000)⟩, ⟨areaIndex (0,5,1), true, (309269/1000000)⟩, ⟨areaIndex (0,4,8), true, (317419/1000000)⟩, ⟨areaIndex (0,3,4), true, (5434/15625)⟩, ⟨areaIndex (0,2,7), true, (17713/62500)⟩, ⟨areaIndex (0,2,5), true, (345391/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [7, 72, 101, 89, 59], ⟨areaIndex (2,5,7), true, (146461/1000000)⟩⟩, ⟨.polynomial 28, [114, 73, 4, 2, 55], ⟨areaIndex (0,1,7), true, (123279/1000000)⟩⟩, ⟨.polynomial 29, [82, 86, 76, 16, 19, 89, 18], ⟨areaIndex (2,4,6), true, (115567/1000000)⟩⟩, ⟨.polynomial 17, [104, 1, 75], ⟨areaIndex (0,5,1), true, (309279/1000000)⟩⟩, ⟨.polynomial 30, [8, 71], ⟨areaIndex (2,4,8), true, (25831/250000)⟩⟩, ⟨.polynomial 18, [1], ⟨areaIndex (0,3,1), true, (309279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [73, 3, 110, 118, 2, 95, 83], ⟨areaIndex (5,1,6), true, (170003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [74, 4, 111, 119, 108, 6, 83], ⟨areaIndex (5,6,7), true, (20041/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,7), true, (20041/200000)⟩, ⟨areaIndex (5,1,6), true, (170003/500000)⟩, ⟨areaIndex (0,3,1), true, (309279/1000000)⟩, ⟨areaIndex (2,4,8), true, (25831/250000)⟩, ⟨areaIndex (0,5,1), true, (309279/1000000)⟩, ⟨areaIndex (2,4,6), true, (115567/1000000)⟩, ⟨areaIndex (0,1,7), true, (123279/1000000)⟩, ⟨areaIndex (2,5,7), true, (146461/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [75, 5, 112, 120, 6, 9, 82], ⟨areaIndex (1,6,7), true, (126861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [29, 93, 19, 121, 13, 4, 24], ⟨areaIndex (4,6,8), true, (35783/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 82, 8, 111, 15, 91, 90], ⟨areaIndex (3,4,7), true, (19751/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [70, 83, 9, 112, 5, 62], ⟨areaIndex (3,1,7), false, (292949/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [71, 84, 10, 113, 16, 87, 20], ⟨areaIndex (4,7,8), true, (27301/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 82, 108, 112, 128, 15, 104], ⟨areaIndex (2,3,6), true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, true⟩, [68, 7, 101, 26, 67, 62], ⟨areaIndex (5,6,9), false, (77407/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [33, 6, 99, 102, 104, 14], ⟨areaIndex (2,5,6), true, (2651/20000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,5,6), true, (2651/20000)⟩, ⟨areaIndex (5,6,9), false, (77407/125000)⟩, ⟨areaIndex (2,3,6), true, (118809/1000000)⟩, ⟨areaIndex (4,7,8), true, (27301/200000)⟩, ⟨areaIndex (3,1,7), false, (292949/500000)⟩, ⟨areaIndex (3,4,7), true, (19751/100000)⟩, ⟨areaIndex (4,6,8), true, (35783/250000)⟩, ⟨areaIndex (1,6,7), true, (126861/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [34, 7, 100, 103, 16, 96, 5], ⟨areaIndex (3,4,6), true, (41277/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 85, 87, 9, 13, 116, 114], ⟨areaIndex (0,1,7), true, (3137/25000)⟩⟩, ⟨.polynomial 20, [22, 76], ⟨areaIndex (4,1,8), true, (94097/500000)⟩⟩, ⟨.polynomial 21, [131, 55, 3], ⟨areaIndex (0,2,5), true, (345837/1000000)⟩⟩, ⟨.polynomial 23, [127, 124, 3], ⟨areaIndex (0,3,4), true, (87777/250000)⟩⟩, ⟨.polynomial 24, [125, 116, 11], ⟨areaIndex (0,4,8), true, (82283/250000)⟩⟩, ⟨.polynomial 25, [123, 4, 94], ⟨areaIndex (0,5,1), true, (7787/25000)⟩⟩, ⟨.polynomial 26, [9, 110, 101], ⟨areaIndex (2,3,1), true, (304809/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,1), true, (304809/1000000)⟩, ⟨areaIndex (0,5,1), true, (7787/25000)⟩, ⟨areaIndex (0,4,8), true, (82283/250000)⟩, ⟨areaIndex (0,3,4), true, (87777/250000)⟩, ⟨areaIndex (0,2,5), true, (345837/1000000)⟩, ⟨areaIndex (4,1,8), true, (94097/500000)⟩, ⟨areaIndex (0,1,7), true, (3137/25000)⟩, ⟨areaIndex (3,4,6), true, (41277/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 27, [111, 108, 15], ⟨areaIndex (2,1,7), true, (312861/1000000)⟩⟩, ⟨.polynomial 4, [1, 104, 116, 105, 75], ⟨areaIndex (2,3,4), true, (98287/1000000)⟩⟩, ⟨.polynomial 6, [6, 98, 127, 115, 85], ⟨areaIndex (2,5,7), true, (36631/250000)⟩⟩, ⟨.polynomial 28, [140, 99, 4, 2, 81], ⟨areaIndex (0,1,7), true, (126409/1000000)⟩⟩, ⟨.polynomial 29, [108, 112, 102, 14, 17, 115, 16], ⟨areaIndex (2,4,6), true, (117577/1000000)⟩⟩, ⟨.polynomial 17, [130, 1, 101], ⟨areaIndex (0,5,1), true, (312409/1000000)⟩⟩, ⟨.polynomial 31, [84, 5, 102], ⟨areaIndex (2,5,7), false, (433469/1000000)⟩⟩, ⟨.polynomial 30, [9, 98], ⟨areaIndex (2,4,8), true, (1674/15625)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,8), true, (1674/15625)⟩, ⟨areaIndex (2,5,7), false, (433469/1000000)⟩, ⟨areaIndex (0,5,1), true, (312409/1000000)⟩, ⟨areaIndex (2,4,6), true, (117577/1000000)⟩, ⟨areaIndex (0,1,7), true, (126409/1000000)⟩, ⟨areaIndex (2,5,7), true, (36631/250000)⟩, ⟨areaIndex (2,3,4), true, (98287/1000000)⟩, ⟨areaIndex (2,1,7), true, (312861/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [2], ⟨areaIndex (0,3,1), true, (312409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [100, 4, 137, 145, 134, 6, 109], ⟨areaIndex (5,6,7), true, (50107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [101, 5, 138, 146, 6, 9, 108], ⟨areaIndex (1,6,7), true, (64163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [55, 119, 45, 147, 13, 3, 22], ⟨areaIndex (4,6,8), true, (74567/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 108, 8, 137, 15, 117, 116], ⟨areaIndex (3,4,7), true, (197979/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [96, 109, 9, 138, 4, 88], ⟨areaIndex (3,1,7), false, (585457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [97, 110, 10, 139, 16, 113, 19], ⟨areaIndex (4,7,8), true, (139687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [97, 108, 134, 138, 154, 15, 130], ⟨areaIndex (2,3,6), true, (2979/25000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,6), true, (2979/25000)⟩, ⟨areaIndex (4,7,8), true, (139687/1000000)⟩, ⟨areaIndex (3,1,7), false, (585457/1000000)⟩, ⟨areaIndex (3,4,7), true, (197979/1000000)⟩, ⟨areaIndex (4,6,8), true, (74567/500000)⟩, ⟨areaIndex (1,6,7), true, (64163/500000)⟩, ⟨areaIndex (5,6,7), true, (50107/500000)⟩, ⟨areaIndex (0,3,1), true, (312409/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [58, 5, 124, 127, 129, 13], ⟨areaIndex (2,5,6), true, (1657/12500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [59, 6, 125, 128, 15, 121, 4], ⟨areaIndex (3,4,6), true, (41361/250000)⟩⟩, ⟨.polynomial 20, [20, 100], ⟨areaIndex (4,1,8), true, (195139/1000000)⟩⟩, ⟨.polynomial 21, [155, 79, 2], ⟨areaIndex (0,2,5), true, (345847/1000000)⟩⟩, ⟨.polynomial 23, [151, 148, 2], ⟨areaIndex (0,3,4), true, (87861/250000)⟩⟩, ⟨.polynomial 24, [149, 140, 9], ⟨areaIndex (0,4,8), true, (167567/500000)⟩⟩, ⟨.polynomial 26, [6, 133, 124], ⟨areaIndex (2,3,1), true, (7629/25000)⟩⟩, ⟨.polynomial 32, [101, 6, 134], ⟨areaIndex (5,1,6), false, (61377/100000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,1,6), false, (61377/100000)⟩, ⟨areaIndex (2,3,1), true, (7629/25000)⟩, ⟨areaIndex (0,4,8), true, (167567/500000)⟩, ⟨areaIndex (0,3,4), true, (87861/250000)⟩, ⟨areaIndex (0,2,5), true, (345847/1000000)⟩, ⟨areaIndex (4,1,8), true, (195139/1000000)⟩, ⟨areaIndex (3,4,6), true, (41361/250000)⟩, ⟨areaIndex (2,5,6), true, (1657/12500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [135, 132, 13], ⟨areaIndex (2,1,7), true, (157163/500000)⟩⟩, ⟨.polynomial 33, [15, 119, 117], ⟨areaIndex (5,6,9), true, (143107/500000)⟩⟩, ⟨.polynomial 4, [3, 129, 141, 130, 100], ⟨areaIndex (2,3,4), true, (49167/500000)⟩⟩, ⟨.polynomial 6, [7, 123, 152, 140, 110], ⟨areaIndex (2,5,7), true, (73263/500000)⟩⟩, ⟨.polynomial 8, [58, 124, 153, 3, 21], ⟨areaIndex (0,1,7), true, (64121/500000)⟩⟩, ⟨.polynomial 29, [133, 137, 127, 13, 16, 140, 15], ⟨areaIndex (2,4,6), true, (29449/250000)⟩⟩, ⟨.polynomial 17, [155, 1, 126], ⟨areaIndex (0,5,1), true, (157121/500000)⟩⟩, ⟨.polynomial 31, [109, 6, 127], ⟨areaIndex (2,5,7), false, (108001/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,7), false, (108001/250000)⟩, ⟨areaIndex (0,5,1), true, (157121/500000)⟩, ⟨areaIndex (2,4,6), true, (29449/250000)⟩, ⟨areaIndex (0,1,7), true, (64121/500000)⟩, ⟨areaIndex (2,5,7), true, (73263/500000)⟩, ⟨areaIndex (2,3,4), true, (49167/500000)⟩, ⟨areaIndex (5,6,9), true, (143107/500000)⟩, ⟨areaIndex (2,1,7), true, (157163/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [4, 138, 126], ⟨areaIndex (2,5,9), true, (166263/500000)⟩⟩, ⟨.polynomial 30, [11, 124], ⟨areaIndex (2,4,8), true, (10909/100000)⟩⟩, ⟨.polynomial 18, [3], ⟨areaIndex (0,3,1), true, (157121/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [126, 5, 163, 171, 6, 10, 133], ⟨areaIndex (1,6,7), true, (128847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [80, 144, 70, 172, 14, 2, 21], ⟨areaIndex (4,6,8), true, (151969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [120, 133, 8, 162, 16, 142, 141], ⟨areaIndex (3,4,7), true, (99013/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [121, 134, 9, 163, 3, 113], ⟨areaIndex (3,1,7), false, (292599/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [122, 135, 10, 164, 17, 138, 20], ⟨areaIndex (4,7,8), true, (141511/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,7,8), true, (141511/1000000)⟩, ⟨areaIndex (3,1,7), false, (292599/500000)⟩, ⟨areaIndex (3,4,7), true, (99013/500000)⟩, ⟨areaIndex (4,6,8), true, (151969/1000000)⟩, ⟨areaIndex (1,6,7), true, (128847/1000000)⟩, ⟨areaIndex (0,3,1), true, (157121/500000)⟩, ⟨areaIndex (2,4,8), true, (10909/100000)⟩, ⟨areaIndex (2,5,9), true, (166263/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [122, 133, 159, 163, 179, 17, 155], ⟨areaIndex (2,3,6), true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [83, 5, 149, 152, 14, 145, 3], ⟨areaIndex (3,4,6), true, (165483/1000000)⟩⟩, ⟨.polynomial 20, [20, 124], ⟨areaIndex (4,1,8), true, (99349/500000)⟩⟩, ⟨.polynomial 23, [174, 171, 1], ⟨areaIndex (0,3,4), true, (351483/1000000)⟩⟩, ⟨.polynomial 24, [172, 163, 7], ⟨areaIndex (0,4,8), true, (337969/1000000)⟩⟩, ⟨.polynomial 26, [4, 156, 147], ⟨areaIndex (2,3,1), true, (305203/1000000)⟩⟩, ⟨.polynomial 27, [157, 154, 10], ⟨areaIndex (2,1,7), true, (314847/1000000)⟩⟩, ⟨.polynomial 4, [1, 150, 162, 151, 121], ⟨areaIndex (2,3,4), true, (4917/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,4), true, (4917/50000)⟩, ⟨areaIndex (2,1,7), true, (314847/1000000)⟩, ⟨areaIndex (2,3,1), true, (305203/1000000)⟩, ⟨areaIndex (0,4,8), true, (337969/1000000)⟩, ⟨areaIndex (0,3,4), true, (351483/1000000)⟩, ⟨areaIndex (4,1,8), true, (99349/500000)⟩, ⟨areaIndex (3,4,6), true, (165483/1000000)⟩, ⟨areaIndex (2,3,6), true, (119203/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [78, 144, 173, 1, 16], ⟨areaIndex (0,1,7), true, (128789/1000000)⟩⟩, ⟨.polynomial 29, [153, 157, 147, 8, 11, 160, 10], ⟨areaIndex (2,4,6), true, (58931/500000)⟩⟩, ⟨.polynomial 17, [175, 1, 146], ⟨areaIndex (0,5,1), true, (314789/1000000)⟩⟩, ⟨.polynomial 31, [129, 4, 147], ⟨areaIndex (2,5,7), false, (431483/1000000)⟩⟩, ⟨.polynomial 30, [7, 143], ⟨areaIndex (2,4,8), true, (110013/1000000)⟩⟩, ⟨.polynomial 18, [2], ⟨areaIndex (0,3,1), true, (314789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [145, 4, 182, 190, 5, 7, 152], ⟨areaIndex (1,6,7), true, (64507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [99, 163, 89, 191, 10, 2, 15], ⟨areaIndex (4,6,8), true, (76681/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,6,8), true, (76681/500000)⟩, ⟨areaIndex (1,6,7), true, (64507/500000)⟩, ⟨areaIndex (0,3,1), true, (314789/1000000)⟩, ⟨areaIndex (2,4,8), true, (110013/1000000)⟩, ⟨areaIndex (2,5,7), false, (431483/1000000)⟩, ⟨areaIndex (0,5,1), true, (314789/1000000)⟩, ⟨areaIndex (2,4,6), true, (58931/500000)⟩, ⟨areaIndex (0,1,7), true, (128789/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [139, 152, 7, 181, 12, 161, 160], ⟨areaIndex (3,4,7), true, (12377/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [140, 153, 8, 182, 3, 132], ⟨areaIndex (3,1,7), false, (585121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [141, 154, 9, 183, 13, 157, 15], ⟨areaIndex (4,7,8), true, (35603/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [141, 152, 178, 182, 198, 13, 174], ⟨areaIndex (2,3,6), true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [102, 5, 168, 171, 12, 164, 3], ⟨areaIndex (3,4,6), true, (165489/1000000)⟩⟩, ⟨.polynomial 20, [16, 143], ⟨areaIndex (4,1,8), true, (100189/500000)⟩⟩, ⟨.polynomial 23, [193, 190, 1], ⟨areaIndex (0,3,4), true, (351489/1000000)⟩⟩, ⟨.polynomial 24, [191, 182, 7], ⟨areaIndex (0,4,8), true, (169681/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,8), true, (169681/500000)⟩, ⟨areaIndex (0,3,4), true, (351489/1000000)⟩, ⟨areaIndex (4,1,8), true, (100189/500000)⟩, ⟨areaIndex (3,4,6), true, (165489/1000000)⟩, ⟨areaIndex (2,3,6), true, (14901/125000)⟩, ⟨areaIndex (4,7,8), true, (35603/250000)⟩, ⟨areaIndex (3,1,7), false, (585121/1000000)⟩, ⟨areaIndex (3,4,7), true, (12377/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 26, [4, 175, 166], ⟨areaIndex (2,3,1), true, (38151/125000)⟩⟩, ⟨.polynomial 27, [176, 173, 10], ⟨areaIndex (2,1,7), true, (157507/500000)⟩⟩, ⟨.polynomial 8, [96, 162, 191, 0, 14], ⟨areaIndex (0,1,7), true, (128981/1000000)⟩⟩, ⟨.polynomial 29, [171, 175, 165, 7, 10, 178, 9], ⟨areaIndex (2,4,6), true, (2947/25000)⟩⟩, ⟨.polynomial 17, [193, 1, 164], ⟨areaIndex (0,5,1), true, (314981/1000000)⟩⟩, ⟨.polynomial 31, [147, 3, 165], ⟨areaIndex (2,5,7), false, (107829/250000)⟩⟩, ⟨.polynomial 30, [6, 161], ⟨areaIndex (2,4,8), true, (55233/500000)⟩⟩, ⟨.polynomial 18, [2], ⟨areaIndex (0,3,1), true, (314981/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,1), true, (314981/1000000)⟩, ⟨areaIndex (2,4,8), true, (55233/500000)⟩, ⟨areaIndex (2,5,7), false, (107829/250000)⟩, ⟨areaIndex (0,5,1), true, (314981/1000000)⟩, ⟨areaIndex (2,4,6), true, (2947/25000)⟩, ⟨areaIndex (0,1,7), true, (128981/1000000)⟩, ⟨areaIndex (2,1,7), true, (157507/500000)⟩, ⟨areaIndex (2,3,1), true, (38151/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [163, 4, 200, 208, 5, 6, 170], ⟨areaIndex (1,6,7), true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [117, 181, 107, 209, 9, 2, 14], ⟨areaIndex (4,6,8), true, (154047/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [157, 170, 7, 199, 11, 179, 178], ⟨areaIndex (3,4,7), true, (198033/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [158, 171, 8, 200, 3, 150], ⟨areaIndex (3,1,7), false, (292547/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [159, 172, 9, 201, 12, 175, 14], ⟨areaIndex (4,7,8), true, (28569/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [159, 170, 196, 200, 216, 12, 192], ⟨areaIndex (2,3,6), true, (119209/1000000)⟩⟩, ⟨.polynomial 20, [14, 160], ⟨areaIndex (4,1,8), true, (50301/250000)⟩⟩, ⟨.polynomial 24, [207, 198, 5], ⟨areaIndex (0,4,8), true, (340047/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,8), true, (340047/1000000)⟩, ⟨areaIndex (4,1,8), true, (50301/250000)⟩, ⟨areaIndex (2,3,6), true, (119209/1000000)⟩, ⟨areaIndex (4,7,8), true, (28569/200000)⟩, ⟨areaIndex (3,1,7), false, (292547/500000)⟩, ⟨areaIndex (3,4,7), true, (198033/1000000)⟩, ⟨areaIndex (4,6,8), true, (154047/1000000)⟩, ⟨areaIndex (1,6,7), true, (12907/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [2, 191, 182], ⟨areaIndex (2,3,1), true, (305209/1000000)⟩⟩, ⟨.polynomial 27, [192, 189, 8], ⟨areaIndex (2,1,7), true, (31507/100000)⟩⟩, ⟨.polynomial 4, [1, 185, 197, 186, 156], ⟨areaIndex (2,3,4), true, (98341/1000000)⟩⟩, ⟨.polynomial 8, [113, 179, 208, 1, 13], ⟨areaIndex (0,1,7), true, (129043/1000000)⟩⟩, ⟨.polynomial 29, [188, 192, 182, 6, 9, 195, 8], ⟨areaIndex (2,4,6), true, (58943/500000)⟩⟩, ⟨.polynomial 35, [199, 178, 186, 192, 198, 11, 164], ⟨areaIndex (5,6,8), true, (10539/62500)⟩⟩, ⟨.polynomial 17, [211, 2, 182], ⟨areaIndex (0,5,1), true, (315043/1000000)⟩⟩, ⟨.polynomial 36, [147, 206, 1], ⟨areaIndex (0,5,8), true, (381911/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,8), true, (381911/1000000)⟩, ⟨areaIndex (0,5,1), true, (315043/1000000)⟩, ⟨areaIndex (5,6,8), true, (10539/62500)⟩, ⟨areaIndex (2,4,6), true, (58943/500000)⟩, ⟨areaIndex (0,1,7), true, (129043/1000000)⟩, ⟨areaIndex (2,3,4), true, (98341/1000000)⟩, ⟨areaIndex (2,1,7), true, (31507/100000)⟩, ⟨areaIndex (2,3,1), true, (305209/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [166, 6, 184], ⟨areaIndex (2,5,7), false, (21563/50000)⟩⟩, ⟨.polynomial 30, [9, 180], ⟨areaIndex (2,4,8), true, (110689/1000000)⟩⟩, ⟨.polynomial 18, [3], ⟨areaIndex (0,3,1), true, (315043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [182, 6, 219, 227, 7, 9, 189], ⟨areaIndex (1,6,7), true, (129089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [136, 200, 126, 228, 12, 2, 15], ⟨areaIndex (4,6,8), true, (154383/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [176, 189, 9, 218, 2, 168], ⟨areaIndex (3,1,7), false, (292543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [177, 190, 10, 219, 14, 193, 15], ⟨areaIndex (4,7,8), true, (71529/500000)⟩⟩, ⟨.polynomial 20, [15, 177], ⟨areaIndex (4,1,8), true, (20161/100000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,1,8), true, (20161/100000)⟩, ⟨areaIndex (4,7,8), true, (71529/500000)⟩, ⟨areaIndex (3,1,7), false, (292543/500000)⟩, ⟨areaIndex (4,6,8), true, (154383/1000000)⟩, ⟨areaIndex (1,6,7), true, (129089/1000000)⟩, ⟨areaIndex (0,3,1), true, (315043/1000000)⟩, ⟨areaIndex (2,4,8), true, (110689/1000000)⟩, ⟨areaIndex (2,5,7), false, (21563/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [224, 215, 3], ⟨areaIndex (0,4,8), true, (340383/1000000)⟩⟩, ⟨.polynomial 27, [208, 205, 5], ⟨areaIndex (2,1,7), true, (315089/1000000)⟩⟩, ⟨.polynomial 8, [128, 194, 223, 0, 9], ⟨areaIndex (0,1,7), true, (16133/125000)⟩⟩, ⟨.polynomial 29, [203, 207, 197, 21, 24, 210, 5], ⟨areaIndex (2,4,6), true, (117887/1000000)⟩⟩, ⟨.polynomial 37, [4, 225, 222, 200, 3, 196, 184], ⟨areaIndex (5,7,8), true, (101399/1000000)⟩⟩, ⟨.polynomial 38, [200, 2, 13, 199, 4, 197, 186], ⟨areaIndex (1,7,8), true, (28687/250000)⟩⟩, ⟨.polynomial 17, [227, 3, 198], ⟨areaIndex (0,5,1), true, (39383/125000)⟩⟩, ⟨.polynomial 31, [181, 5, 199], ⟨areaIndex (2,5,7), false, (431241/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,5,7), false, (431241/1000000)⟩, ⟨areaIndex (0,5,1), true, (39383/125000)⟩, ⟨areaIndex (1,7,8), true, (28687/250000)⟩, ⟨areaIndex (5,7,8), true, (101399/1000000)⟩, ⟨areaIndex (2,4,6), true, (117887/1000000)⟩, ⟨areaIndex (0,1,7), true, (16133/125000)⟩, ⟨areaIndex (2,1,7), true, (315089/1000000)⟩, ⟨areaIndex (0,4,8), true, (340383/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [200, 3, 2], ⟨areaIndex (5,1,8), true, (309147/1000000)⟩⟩, ⟨.polynomial 30, [8, 196], ⟨areaIndex (2,4,8), true, (110799/1000000)⟩⟩, ⟨.polynomial 18, [3], ⟨areaIndex (0,3,1), true, (39383/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [198, 7, 235, 243, 8, 9, 205], ⟨areaIndex (1,6,7), true, (25819/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [152, 216, 142, 244, 11, 2, 13], ⟨areaIndex (4,6,8), true, (38637/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [192, 205, 10, 234, 2, 184], ⟨areaIndex (3,1,7), false, (585083/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [193, 206, 11, 235, 13, 209, 14], ⟨areaIndex (4,7,8), true, (143163/1000000)⟩⟩, ⟨.polynomial 24, [239, 230, 2], ⟨areaIndex (0,4,8), true, (85137/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,8), true, (85137/250000)⟩, ⟨areaIndex (4,7,8), true, (143163/1000000)⟩, ⟨areaIndex (3,1,7), false, (585083/1000000)⟩, ⟨areaIndex (4,6,8), true, (38637/250000)⟩, ⟨areaIndex (1,6,7), true, (25819/200000)⟩, ⟨areaIndex (0,3,1), true, (39383/125000)⟩, ⟨areaIndex (2,4,8), true, (110799/1000000)⟩, ⟨areaIndex (5,1,8), true, (309147/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [223, 220, 4], ⟨areaIndex (2,1,7), true, (63019/200000)⟩⟩, ⟨.polynomial 8, [143, 209, 238, 0, 9], ⟨areaIndex (0,1,7), true, (129071/1000000)⟩⟩, ⟨.polynomial 29, [218, 222, 212, 36, 39, 225, 4], ⟨areaIndex (2,4,6), true, (1842/15625)⟩⟩, ⟨.polynomial 40, [228, 218, 10, 32, 224, 220, 165], ⟨areaIndex (2,5,8), true, (7179/40000)⟩⟩, ⟨.polynomial 17, [241, 2, 212], ⟨areaIndex (0,5,1), true, (315071/1000000)⟩⟩, ⟨.polynomial 31, [195, 4, 213], ⟨areaIndex (2,5,7), false, (86247/200000)⟩⟩, ⟨.polynomial 30, [6, 209], ⟨areaIndex (2,4,8), true, (27713/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [210, 4, 247, 255, 2, 232, 220], ⟨areaIndex (5,1,6), true, (341097/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,6), true, (341097/1000000)⟩, ⟨areaIndex (2,4,8), true, (27713/250000)⟩, ⟨areaIndex (2,5,7), false, (86247/200000)⟩, ⟨areaIndex (0,5,1), true, (315071/1000000)⟩, ⟨areaIndex (2,5,8), true, (7179/40000)⟩, ⟨areaIndex (2,4,6), true, (1842/15625)⟩, ⟨areaIndex (0,1,7), true, (129071/1000000)⟩, ⟨areaIndex (2,1,7), true, (63019/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [211, 5, 248, 256, 6, 7, 218], ⟨areaIndex (1,6,7), true, (129097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [165, 229, 155, 257, 9, 2, 10], ⟨areaIndex (4,6,8), true, (38657/250000)⟩⟩, ⟨.polynomial 24, [250, 241, 0], ⟨areaIndex (0,4,8), true, (85157/250000)⟩⟩, ⟨.polynomial 27, [234, 231, 2], ⟨areaIndex (2,1,7), true, (315097/1000000)⟩⟩, ⟨.polynomial 41, [43, 8, 239, 237, 200], ⟨areaIndex (2,3,5), true, (1777/12500)⟩⟩, ⟨.polynomial 42, [258, 226, 8, 230, 200], ⟨areaIndex (0,4,5), true, (89747/500000)⟩⟩, ⟨.polynomial 8, [156, 222, 251, 2, 8], ⟨areaIndex (0,1,7), true, (129073/1000000)⟩⟩, ⟨.polynomial 17, [252, 0, 223], ⟨areaIndex (0,5,1), true, (315073/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,1), true, (315073/1000000)⟩, ⟨areaIndex (0,1,7), true, (129073/1000000)⟩, ⟨areaIndex (0,4,5), true, (89747/500000)⟩, ⟨areaIndex (2,3,5), true, (1777/12500)⟩, ⟨areaIndex (2,1,7), true, (315097/1000000)⟩, ⟨areaIndex (0,4,8), true, (85157/250000)⟩, ⟨areaIndex (4,6,8), true, (38657/250000)⟩, ⟨areaIndex (1,6,7), true, (129097/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [0], ⟨areaIndex (0,3,1), true, (315073/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, true⟩, [207, 225, 5, 101, 209, 204], ⟨areaIndex (3,5,7), false, (533761/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [106, 9, 120, 226, 5, 49, 52], ⟨areaIndex (2,3,7), true, (30881/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,7), true, (30881/200000)⟩, ⟨areaIndex (3,5,7), false, (533761/1000000)⟩, ⟨areaIndex (0,3,1), true, (315073/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-315073/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-85157/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-166263/500000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-143107/500000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-1657/12500),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-30881/200000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-129073/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-73263/500000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-341097/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-315097/1000000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (130439241/100000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-77063141/100000000),[2]), ((77063141/100000000),[1]), ((130439241/100000000),[2, 9]), ((-130439241/100000000),[1, 9])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (26697889/25000000)
end CoordinateRelation31
def factor31 : Polynomial := [((220/251),[2, 11]), ((1201170139/6275000000),[0, 2]), ((-1201170139/6275000000),[0, 10]), ((-26697889/25000000),[4, 11]), ((26697889/25000000),[10]), ((-26697889/25000000),[2])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (323761/250000)
end CoordinateRelation32
def factor32 : Polynomial := [((220/251),[2, 11]), ((-26264011/62750000),[5, 10]), ((26264011/62750000),[2, 5]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor38 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (315073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((315073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (85157/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((85157/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (166263/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((166263/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (143107/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((143107/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨areaIndex (2,5,6), true, (1657/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((1657/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (30881/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((30881/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (129073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((129073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (73263/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((73263/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (341097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((341097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨areaIndex (2,1,7), true, (315097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((315097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (5323/10000) (3049/10000) (130439241/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (5323/10000) (17713/62500) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (17713/62500)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (533761/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((533761/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (1059/2500) (26697889/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (1059/2500) (89747/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,0), true, (89747/500000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,3,5), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2641/5000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,1), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((63173/500000),(229853/500000)), ((15557/125000),(10227/20000)), ((144079/200000),(430073/500000)), ((466139/1000000),(791323/1000000)), ((144079/200000),(430073/500000)), ((108057/200000),(436797/500000)), ((156361/1000000),(117821/250000)), ((109649/500000),(130797/250000)), ((5102/15625),(122639/200000)), ((590797/1000000),(214209/250000)), ((881407/1000000),1), ((63173/500000),(452339/1000000)), ((15557/125000),(123619/250000)), ((357199/500000),1)]

def box0 : Box := [((31/251),(20681/40000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((19319/40000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(535867/1000000)), ((31/251),(558181/1000000)), ((22613/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(20681/40000)⟩, ⟨0,5,true,(19319/40000)⟩, ⟨1,11,false,(535867/1000000)⟩, ⟨2,4,true,(441819/1000000)⟩, ⟨2,12,false,(558181/1000000)⟩, ⟨2,13,true,(22613/40000)⟩, ⟨3,1,false,(528279/1000000)⟩, ⟨3,2,true,(471721/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(20681/40000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(814787/1000000)), ((717351/1000000),(220/251)), ((19319/40000),(220/251)), ((31/251),(220/251)), ((79157/500000),(77487/125000)), ((31/251),(220/251)), ((31/251),(220/251)), ((81533/125000),1), ((31/251),(535867/1000000)), ((31/251),(268223/500000)), ((661933/1000000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(543969/1000000)⟩, ⟨5,4,true,(717351/1000000)⟩, ⟨6,10,true,(81533/125000)⟩, ⟨7,3,false,(814787/1000000)⟩, ⟨8,13,true,(661933/1000000)⟩, ⟨9,7,true,(79157/500000)⟩, ⟨10,7,false,(77487/125000)⟩, ⟨10,12,false,(268223/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(20681/40000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(814787/1000000)), ((717351/1000000),(220/251)), ((19319/40000),(220/251)), ((31/251),(611577/1000000)), ((43301/200000),(573511/1000000)), ((85707/500000),(343481/500000)), ((133937/250000),(220/251)), ((81533/125000),1), ((31/251),(535867/1000000)), ((31/251),(268223/500000)), ((661933/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(153019/250000)⟩, ⟨12,6,false,(611577/1000000)⟩, ⟨13,9,true,(3204/15625)⟩, ⟨14,8,true,(85707/500000)⟩, ⟨15,8,false,(343481/500000)⟩, ⟨16,7,false,(573511/1000000)⟩, ⟨17,9,true,(133937/250000)⟩, ⟨18,7,true,(43301/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(20681/40000)), ((31/251),(528279/1000000)), ((717351/1000000),(216367/250000)), ((90507/200000),(814787/1000000)), ((717351/1000000),(216367/250000)), ((19319/40000),(874657/1000000)), ((31/251),(611577/1000000)), ((43301/200000),(573511/1000000)), ((27747/125000),(161721/250000)), ((133937/250000),(220/251)), ((81533/125000),1), ((31/251),(242879/500000)), ((31/251),(268223/500000)), ((661933/1000000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(27747/125000)⟩, ⟨20,8,false,(161721/250000)⟩, ⟨21,2,true,(717351/1000000)⟩, ⟨22,2,false,(216367/250000)⟩, ⟨22,3,true,(90507/200000)⟩, ⟨22,11,false,(242879/500000)⟩, ⟨23,4,false,(216367/250000)⟩, ⟨24,5,false,(874657/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(18531/40000)), ((123809/1000000),(528279/1000000)), ((717351/1000000),(216367/250000)), ((90507/200000),(814787/1000000)), ((717351/1000000),(216367/250000)), ((268231/500000),(874657/1000000)), ((31/251),(611577/1000000)), ((43301/200000),(573511/1000000)), ((309153/1000000),(161721/250000)), ((590797/1000000),(220/251)), ((75199/100000),1), ((31/251),(242879/500000)), ((123809/1000000),(268223/500000)), ((661933/1000000),1)]
def cutGroup4 : List Cut := [⟨25,12,true,(123809/1000000)⟩, ⟨26,1,true,(123809/1000000)⟩, ⟨27,5,true,(268231/500000)⟩, ⟨28,0,false,(18531/40000)⟩, ⟨29,8,true,(309153/1000000)⟩, ⟨30,9,true,(590797/1000000)⟩, ⟨31,10,true,(733591/1000000)⟩, ⟨32,10,true,(75199/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62697/500000),(18531/40000)), ((124121/1000000),(516521/1000000)), ((717351/1000000),(216367/250000)), ((464133/1000000),(814787/1000000)), ((717351/1000000),(216367/250000)), ((268231/500000),(874657/1000000)), ((31/251),(611577/1000000)), ((43301/200000),(573511/1000000)), ((309153/1000000),(161721/250000)), ((590797/1000000),(220/251)), ((75199/100000),1), ((125447/1000000),(474159/1000000)), ((124121/1000000),(266471/500000)), ((661933/1000000),1)]
def cutGroup5 : List Cut := [⟨33,0,true,(62697/500000)⟩, ⟨34,1,true,(124121/1000000)⟩, ⟨1,3,true,(464133/1000000)⟩, ⟨1,11,false,(474159/1000000)⟩, ⟨35,12,true,(124121/1000000)⟩, ⟨36,11,true,(125447/1000000)⟩, ⟨3,1,false,(516521/1000000)⟩, ⟨4,12,false,(266471/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62697/500000),(18531/40000)), ((124121/1000000),(516521/1000000)), ((717351/1000000),(865089/1000000)), ((464133/1000000),(792967/1000000)), ((719433/1000000),(216367/250000)), ((268231/500000),(874553/1000000)), ((31/251),(611577/1000000)), ((43301/200000),(573511/1000000)), ((309153/1000000),(161721/250000)), ((590797/1000000),(220/251)), ((13672/15625),1), ((125447/1000000),(474159/1000000)), ((124121/1000000),(125041/250000)), ((177599/250000),1)]
def cutGroup6 : List Cut := [⟨5,4,true,(719433/1000000)⟩, ⟨6,2,false,(865089/1000000)⟩, ⟨6,10,true,(13672/15625)⟩, ⟨37,3,false,(49607/62500)⟩, ⟨7,3,false,(792967/1000000)⟩, ⟨8,5,false,(874553/1000000)⟩, ⟨8,13,true,(177599/250000)⟩, ⟨10,12,false,(125041/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62697/500000),(18531/40000)), ((124121/1000000),(516521/1000000)), ((717351/1000000),(865089/1000000)), ((464133/1000000),(792967/1000000)), ((719433/1000000),(216367/250000)), ((268231/500000),(874553/1000000)), ((124139/1000000),(246599/500000)), ((273/1250),(532879/1000000)), ((309153/1000000),(161721/250000)), ((590797/1000000),(860861/1000000)), ((13672/15625),1), ((125447/1000000),(474159/1000000)), ((124121/1000000),(125041/250000)), ((177599/250000),1)]
def cutGroup7 : List Cut := [⟨38,6,true,(124139/1000000)⟩, ⟨11,6,false,(544587/1000000)⟩, ⟨39,9,false,(874553/1000000)⟩, ⟨40,9,false,(860861/1000000)⟩, ⟨16,7,false,(559371/1000000)⟩, ⟨41,6,false,(246599/500000)⟩, ⟨42,7,false,(532879/1000000)⟩, ⟨18,7,true,(273/1250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((125511/1000000),(18531/40000)), ((124121/1000000),(516521/1000000)), ((719433/1000000),(172133/200000)), ((464133/1000000),(792967/1000000)), ((719433/1000000),(865089/1000000)), ((268231/500000),(874553/1000000)), ((9677/62500),(246599/500000)), ((273/1250),(532879/1000000)), ((309153/1000000),(12429/20000)), ((590797/1000000),(860861/1000000)), ((13672/15625),1), ((125511/1000000),(57687/125000)), ((124121/1000000),(125041/250000)), ((177599/250000),1)]
def cutGroup8 : List Cut := [⟨43,6,true,(9677/62500)⟩, ⟨20,8,false,(12429/20000)⟩, ⟨21,2,true,(719433/1000000)⟩, ⟨21,4,false,(865089/1000000)⟩, ⟨44,0,true,(125511/1000000)⟩, ⟨45,11,true,(125511/1000000)⟩, ⟨22,2,false,(172133/200000)⟩, ⟨22,11,false,(57687/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25259/200000),(115019/250000)), ((62147/500000),(516521/1000000)), ((719433/1000000),(172133/200000)), ((464133/1000000),(792967/1000000)), ((719433/1000000),(172133/200000)), ((107963/200000),(174747/200000)), ((9677/62500),(246599/500000)), ((273/1250),(532879/1000000)), ((323077/1000000),(12429/20000)), ((590797/1000000),(860861/1000000)), ((13672/15625),1), ((125511/1000000),(57687/125000)), ((62147/500000),(125041/250000)), ((177599/250000),1)]
def cutGroup9 : List Cut := [⟨23,4,false,(172133/200000)⟩, ⟨24,5,false,(174747/200000)⟩, ⟨25,12,true,(62147/500000)⟩, ⟨26,1,true,(62147/500000)⟩, ⟨27,5,true,(107963/200000)⟩, ⟨28,0,false,(115019/250000)⟩, ⟨29,8,true,(323077/1000000)⟩, ⟨33,0,true,(25259/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((25259/200000),(115019/250000)), ((15553/125000),(10227/20000)), ((719433/1000000),(860497/1000000)), ((466139/1000000),(792967/1000000)), ((144079/200000),(172133/200000)), ((107963/200000),(174747/200000)), ((9677/62500),(246599/500000)), ((273/1250),(532879/1000000)), ((323077/1000000),(12429/20000)), ((590797/1000000),(860861/1000000)), ((13672/15625),1), ((126317/1000000),(452339/1000000)), ((15553/125000),(125041/250000)), ((177599/250000),1)]
def cutGroup10 : List Cut := [⟨34,1,true,(15553/125000)⟩, ⟨1,3,true,(466139/1000000)⟩, ⟨1,11,false,(452339/1000000)⟩, ⟨35,12,true,(15553/125000)⟩, ⟨36,11,true,(126317/1000000)⟩, ⟨3,1,false,(10227/20000)⟩, ⟨5,4,true,(144079/200000)⟩, ⟨6,2,false,(860497/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((25259/200000),(115019/250000)), ((15553/125000),(10227/20000)), ((719433/1000000),(860497/1000000)), ((466139/1000000),(791323/1000000)), ((144079/200000),(172133/200000)), ((107963/200000),(873683/1000000)), ((9677/62500),(117821/250000)), ((273/1250),(532879/1000000)), ((323077/1000000),(12429/20000)), ((590797/1000000),(214209/250000)), ((881407/1000000),1), ((126317/1000000),(452339/1000000)), ((15553/125000),(123619/250000)), ((357199/500000),1)]
def cutGroup11 : List Cut := [⟨6,10,true,(881407/1000000)⟩, ⟨37,3,false,(39583/50000)⟩, ⟨7,3,false,(791323/1000000)⟩, ⟨8,5,false,(873683/1000000)⟩, ⟨8,13,true,(357199/500000)⟩, ⟨10,12,false,(123619/250000)⟩, ⟨40,9,false,(214209/250000)⟩, ⟨41,6,false,(117821/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((63173/500000),(115019/250000)), ((15553/125000),(10227/20000)), ((144079/200000),(860497/1000000)), ((466139/1000000),(791323/1000000)), ((144079/200000),(860497/1000000)), ((107963/200000),(873683/1000000)), ((156361/1000000),(117821/250000)), ((109649/500000),(130797/250000)), ((323077/1000000),(122639/200000)), ((590797/1000000),(214209/250000)), ((881407/1000000),1), ((63173/500000),(452339/1000000)), ((15553/125000),(123619/250000)), ((357199/500000),1)]
def cutGroup12 : List Cut := [⟨42,7,false,(130797/250000)⟩, ⟨18,7,true,(109649/500000)⟩, ⟨43,6,true,(156361/1000000)⟩, ⟨20,8,false,(122639/200000)⟩, ⟨21,2,true,(144079/200000)⟩, ⟨21,4,false,(860497/1000000)⟩, ⟨44,0,true,(63173/500000)⟩, ⟨45,11,true,(63173/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨22,2,false,(430073/500000)⟩, ⟨23,4,false,(430073/500000)⟩, ⟨24,5,false,(436797/500000)⟩, ⟨25,12,true,(15557/125000)⟩, ⟨26,1,true,(15557/125000)⟩, ⟨27,5,true,(108057/200000)⟩, ⟨28,0,false,(229853/500000)⟩, ⟨29,8,true,(5102/15625)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hs hstate25


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-244544181713/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((14450977263/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-117950056813/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((20611981333/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-130518356871/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-70322327841/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4557004853/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-86280049987/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-249111/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((2230852933/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-14130349533/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42640166623/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5110023823/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((29608149173/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,8,1) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb16 := (Bracket.fact (5,6,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,6,9), false, (28717732719/50000000000)⟩, ⟨areaIndex (4,5,1), false, (130872846329/250000000000)⟩, ⟨areaIndex (3,1,8), false, (22804960171/40000000000)⟩, ⟨areaIndex (3,5,1), false, (430073/500000)⟩, ⟨areaIndex (3,4,1), false, (162865276591/200000000000)⟩, ⟨areaIndex (2,1,7), false, (266798919591/500000000000)⟩, ⟨areaIndex (2,5,1), false, (102007011603/125000000000)⟩, ⟨areaIndex (2,3,5), false, (73569/100000)⟩, ⟨areaIndex (0,1,8), false, (46703/62500)⟩, ⟨areaIndex (0,5,8), false, (436827/500000)⟩, ⟨areaIndex (0,5,1), false, (20085699319/31250000000)⟩, ⟨areaIndex (0,4,8), false, (664977/1000000)⟩, ⟨areaIndex (0,3,1), false, (20085699319/31250000000)⟩, ⟨areaIndex (0,3,5), false, (430073/500000)⟩, ⟨areaIndex (0,3,4), false, (372472518041/500000000000)⟩, ⟨areaIndex (0,2,7), false, (48496184617/100000000000)⟩, ⟨areaIndex (0,2,5), false, (83961701747/125000000000)⟩, ⟨areaIndex (0,2,4), false, (12585567059/20000000000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (42640166623/200000000000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (144079/200000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (197738815827/1000000000000)⟩, ⟨areaIndex (3,4,1), true, (119127153671/250000000000)⟩, ⟨areaIndex (3,4,5), true, (69927/500000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (41809/200000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (481526063623/1000000000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (127527481959/500000000000)⟩, ⟨areaIndex (0,3,8), true, (55681124411/500000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (144079/200000)⟩, ⟨areaIndex (0,3,4), true, (74226235647/200000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (28717732719/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((28717732719/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (130872846329/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((130872846329/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (22804960171/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((22804960171/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (430073/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((430073/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (162865276591/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((162865276591/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (266798919591/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((266798919591/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (102007011603/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((102007011603/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (73569/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((73569/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (46703/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((46703/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436827/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436827/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (20085699319/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((20085699319/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (664977/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((664977/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20085699319/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20085699319/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (430073/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((430073/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (372472518041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((372472518041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (48496184617/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((48496184617/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (83961701747/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((83961701747/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (12585567059/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((12585567059/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (42640166623/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42640166623/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (144079/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-144079/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (197738815827/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-197738815827/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (119127153671/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-119127153671/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (69927/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-69927/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (41809/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-41809/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (481526063623/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-481526063623/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (127527481959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-127527481959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (55681124411/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-55681124411/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (144079/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-144079/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (74226235647/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-74226235647/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨1,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 35, 22], ⟨areaIndex (2,5,7), false, (444057/1000000)⟩⟩, ⟨.polynomial 1, [56, 52, 55, 53, 15], ⟨areaIndex (0,5,6), true, (7611/62500)⟩⟩, ⟨.polynomial 2, [40, 36, 39, 38, 7], ⟨areaIndex (2,5,6), true, (27433/200000)⟩⟩, ⟨.polynomial 3, [58, 33, 56, 36, 17], ⟨areaIndex (3,5,8), true, (110841/1000000)⟩⟩, ⟨.polynomial 4, [45, 34, 43, 36, 6], ⟨areaIndex (2,3,4), true, (3081/25000)⟩⟩, ⟨.polynomial 5, [46, 1, 44, 34, 12], ⟨areaIndex (3,1,8), true, (133101/1000000)⟩⟩, ⟨.polynomial 6, [61, 28, 54, 35, 16], ⟨areaIndex (3,5,7), true, (208471/1000000)⟩⟩, ⟨.polynomial 7, [64, 29, 55, 42, 6], ⟨areaIndex (0,1,7), true, (116863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (116863/1000000)⟩, ⟨areaIndex (3,5,7), true, (208471/1000000)⟩, ⟨areaIndex (3,1,8), true, (133101/1000000)⟩, ⟨areaIndex (2,3,4), true, (3081/25000)⟩, ⟨areaIndex (3,5,8), true, (110841/1000000)⟩, ⟨areaIndex (2,5,6), true, (27433/200000)⟩, ⟨areaIndex (0,5,6), true, (7611/62500)⟩, ⟨areaIndex (2,5,7), false, (444057/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 56, 42, 57, 43, 6, 24], ⟨areaIndex (1,6,7), true, (102087/1000000)⟩⟩, ⟨.polynomial 9, [37, 56, 36, 58, 3, 7, 22], ⟨areaIndex (1,6,8), true, (6317/62500)⟩⟩, ⟨.polynomial 10, [43, 56, 36, 64, 39, 61, 14], ⟨areaIndex (0,5,6), true, (130107/1000000)⟩⟩, ⟨.polynomial 11, [44, 47, 37, 51, 43, 8, 14], ⟨areaIndex (2,4,6), true, (60637/500000)⟩⟩, ⟨.polynomial 12, [63, 6, 55, 44, 62, 40, 24], ⟨areaIndex (4,6,8), true, (5143/40000)⟩⟩, ⟨.polynomial 13, [71, 2, 10], ⟨areaIndex (0,2,5), true, (22517/62500)⟩⟩, ⟨.polynomial 14, [65, 57, 1], ⟨areaIndex (0,4,8), true, (12583/40000)⟩⟩, ⟨.polynomial 15, [63, 7, 37], ⟨areaIndex (0,5,1), true, (302863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (302863/1000000)⟩, ⟨areaIndex (0,4,8), true, (12583/40000)⟩, ⟨areaIndex (0,2,5), true, (22517/62500)⟩, ⟨areaIndex (4,6,8), true, (5143/40000)⟩, ⟨areaIndex (2,4,6), true, (60637/500000)⟩, ⟨areaIndex (0,5,6), true, (130107/1000000)⟩, ⟨areaIndex (1,6,8), true, (6317/62500)⟩, ⟨areaIndex (1,6,7), true, (102087/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [22, 13, 52], ⟨areaIndex (5,1,6), false, (146473/250000)⟩⟩, ⟨.polynomial 17, [53, 51, 8], ⟨areaIndex (2,1,7), true, (288087/1000000)⟩⟩, ⟨.polynomial 18, [44], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [36, 7, 70, 77, 11, 1, 42], ⟨areaIndex (1,6,7), true, (12643/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [35, 54, 64, 78, 76, 15, 51], ⟨areaIndex (3,4,6), true, (185063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [36, 55, 65, 79, 76, 63, 14], ⟨areaIndex (3,5,6), true, (306751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [36, 1, 73, 76, 70, 15, 47], ⟨areaIndex (5,6,7), true, (21483/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 1, 12, 77, 8, 53, 47], ⟨areaIndex (4,6,8), true, (172019/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,8), true, (172019/1000000)⟩, ⟨areaIndex (5,6,7), true, (21483/200000)⟩, ⟨areaIndex (3,5,6), true, (306751/1000000)⟩, ⟨areaIndex (3,4,6), true, (185063/1000000)⟩, ⟨areaIndex (1,6,7), true, (12643/100000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (2,1,7), true, (288087/1000000)⟩, ⟨areaIndex (5,1,6), false, (146473/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [35, 0, 67, 75, 37, 57, 20], ⟨areaIndex (3,5,6), false, (116899/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [35, 47, 17, 73, 11, 63], ⟨areaIndex (2,5,7), true, (30509/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 48, 18, 74, 82, 59, 58], ⟨areaIndex (3,4,7), true, (222029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [37, 49, 19, 75, 80, 23, 21], ⟨areaIndex (3,7,8), true, (114137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [37, 48, 71, 17, 83, 81], ⟨areaIndex (0,3,6), true, (9327/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 19, 72, 75, 89, 70, 68], ⟨areaIndex (2,3,6), true, (29037/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [35, 10, 64, 66, 68, 4], ⟨areaIndex (2,5,6), true, (147543/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [36, 11, 65, 67, 26, 63, 4], ⟨areaIndex (3,4,6), true, (50507/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,6), true, (50507/250000)⟩, ⟨areaIndex (2,5,6), true, (147543/1000000)⟩, ⟨areaIndex (2,3,6), true, (29037/250000)⟩, ⟨areaIndex (0,3,6), true, (9327/100000)⟩, ⟨areaIndex (3,7,8), true, (114137/1000000)⟩, ⟨areaIndex (3,4,7), true, (222029/1000000)⟩, ⟨areaIndex (2,5,7), true, (30509/200000)⟩, ⟨areaIndex (3,5,6), false, (116899/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 12, 66, 68, 71, 26, 4], ⟨areaIndex (3,6,8), true, (103673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 55, 56, 58, 84, 22, 79], ⟨areaIndex (0,6,7), true, (12449/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [17, 14, 11, 56, 37, 62], ⟨areaIndex (3,1,7), false, (137789/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [35, 53, 54, 12, 19, 81, 80], ⟨areaIndex (0,1,7), true, (126981/1000000)⟩⟩, ⟨.polynomial 19, [7, 87, 4], ⟨areaIndex (0,3,4), true, (194149/500000)⟩⟩, ⟨.polynomial 20, [88, 80, 13], ⟨areaIndex (0,4,8), true, (358019/1000000)⟩⟩, ⟨.polynomial 21, [86, 2, 60], ⟨areaIndex (0,5,1), true, (312981/1000000)⟩⟩, ⟨.polynomial 22, [9, 75, 67], ⟨areaIndex (2,3,1), true, (75537/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,1), true, (75537/250000)⟩, ⟨areaIndex (0,5,1), true, (312981/1000000)⟩, ⟨areaIndex (0,4,8), true, (358019/1000000)⟩, ⟨areaIndex (0,3,4), true, (194149/500000)⟩, ⟨areaIndex (0,1,7), true, (126981/1000000)⟩, ⟨areaIndex (3,1,7), false, (137789/250000)⟩, ⟨areaIndex (0,6,7), true, (12449/125000)⟩, ⟨areaIndex (3,6,8), true, (103673/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [46, 9, 76], ⟨areaIndex (5,1,6), false, (287757/500000)⟩⟩, ⟨.polynomial 24, [77, 75, 21], ⟨areaIndex (2,1,7), true, (31243/100000)⟩⟩, ⟨.polynomial 25, [19, 61, 60], ⟨areaIndex (5,6,9), true, (58683/200000)⟩⟩, ⟨.polynomial 4, [3, 73, 82, 75, 45], ⟨areaIndex (2,3,4), true, (15877/125000)⟩⟩, ⟨.polynomial 5, [4, 40, 83, 73, 51], ⟨areaIndex (3,1,8), true, (34147/250000)⟩⟩, ⟨.polynomial 26, [78, 0, 75, 74, 26], ⟨areaIndex (3,5,8), true, (14927/125000)⟩⟩, ⟨.polynomial 27, [75, 13, 0, 74, 21], ⟨areaIndex (3,1,8), true, (73389/500000)⟩⟩, ⟨.polynomial 28, [106, 69, 8, 5, 53], ⟨areaIndex (0,1,7), true, (16303/125000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,1,7), true, (16303/125000)⟩, ⟨areaIndex (3,1,8), true, (73389/500000)⟩, ⟨areaIndex (3,5,8), true, (14927/125000)⟩, ⟨areaIndex (3,1,8), true, (34147/250000)⟩, ⟨areaIndex (2,3,4), true, (15877/125000)⟩, ⟨areaIndex (5,6,9), true, (58683/200000)⟩, ⟨areaIndex (2,1,7), true, (31243/100000)⟩, ⟨areaIndex (5,1,6), false, (287757/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 9, [76, 95, 15, 9, 1, 37, 61], ⟨areaIndex (1,6,8), true, (27997/250000)⟩⟩, ⟨.polynomial 10, [82, 95, 75, 20, 78, 100, 30], ⟨areaIndex (0,5,6), true, (147053/1000000)⟩⟩, ⟨.polynomial 29, [82, 84, 73, 20, 23, 86, 15], ⟨areaIndex (2,4,6), true, (137467/1000000)⟩⟩, ⟨.polynomial 30, [84, 2, 77, 18, 80, 27, 32], ⟨areaIndex (5,6,8), true, (116857/500000)⟩⟩, ⟨.polynomial 13, [110, 2, 21], ⟨areaIndex (0,2,5), true, (96899/250000)⟩⟩, ⟨.polynomial 15, [101, 5, 75], ⟨areaIndex (0,5,1), true, (39553/125000)⟩⟩, ⟨.polynomial 31, [60, 12, 76], ⟨areaIndex (2,5,7), false, (410627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [72, 4, 106, 113, 7, 13, 78], ⟨areaIndex (1,6,7), true, (33401/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7), true, (33401/250000)⟩, ⟨areaIndex (2,5,7), false, (410627/1000000)⟩, ⟨areaIndex (0,5,1), true, (39553/125000)⟩, ⟨areaIndex (0,2,5), true, (96899/250000)⟩, ⟨areaIndex (5,6,8), true, (116857/500000)⟩, ⟨areaIndex (2,4,6), true, (137467/1000000)⟩, ⟨areaIndex (0,5,6), true, (147053/1000000)⟩, ⟨areaIndex (1,6,8), true, (27997/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [71, 90, 22, 114, 111, 98, 49], ⟨areaIndex (3,5,6), true, (306759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 0, 7, 28, 19, 87, 81], ⟨areaIndex (4,6,8), true, (37503/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [69, 0, 101, 109, 71, 91, 12], ⟨areaIndex (3,5,6), false, (9114/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [69, 81, 11, 107, 6, 97], ⟨areaIndex (2,5,7), true, (78249/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 82, 12, 108, 23, 93, 92], ⟨areaIndex (3,4,7), true, (224513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [71, 83, 13, 109, 114, 15, 14], ⟨areaIndex (3,7,8), true, (2953/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 10, 105, 12, 117, 115], ⟨areaIndex (0,3,6), true, (9543/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 14, 106, 109, 123, 23, 102], ⟨areaIndex (2,3,6), true, (119029/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), true, (119029/1000000)⟩, ⟨areaIndex (0,3,6), true, (9543/100000)⟩, ⟨areaIndex (3,7,8), true, (2953/25000)⟩, ⟨areaIndex (3,4,7), true, (224513/1000000)⟩, ⟨areaIndex (2,5,7), true, (78249/500000)⟩, ⟨areaIndex (3,5,6), false, (9114/15625)⟩, ⟨areaIndex (4,6,8), true, (37503/200000)⟩, ⟨areaIndex (3,5,6), true, (306759/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 0,1, true⟩, [70, 86, 22, 4, 123, 10], ⟨areaIndex (0,1,7), true, (65871/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [70, 9, 99, 101, 103, 5], ⟨areaIndex (2,5,6), true, (18529/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [71, 10, 100, 102, 22, 98, 5], ⟨areaIndex (3,4,6), true, (204921/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [72, 11, 101, 103, 106, 20, 5], ⟨areaIndex (3,6,8), true, (106751/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 90, 91, 93, 119, 18, 114], ⟨areaIndex (0,6,7), true, (51301/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [28, 13, 46, 91, 72, 97], ⟨areaIndex (3,1,7), false, (34099/62500)⟩⟩, ⟨.polynomial 32, [128, 1, 104], ⟨areaIndex (0,2,7), true, (144301/500000)⟩⟩, ⟨.polynomial 19, [8, 122, 4], ⟨areaIndex (0,3,4), true, (393351/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,4), true, (393351/1000000)⟩, ⟨areaIndex (0,2,7), true, (144301/500000)⟩, ⟨areaIndex (3,1,7), false, (34099/62500)⟩, ⟨areaIndex (0,6,7), true, (51301/500000)⟩, ⟨areaIndex (3,6,8), true, (106751/1000000)⟩, ⟨areaIndex (3,4,6), true, (204921/1000000)⟩, ⟨areaIndex (2,5,6), true, (18529/125000)⟩, ⟨areaIndex (0,1,7), true, (65871/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [123, 115, 14], ⟨areaIndex (0,4,8), true, (74703/200000)⟩⟩, ⟨.polynomial 21, [121, 8, 95], ⟨areaIndex (0,5,1), true, (158871/500000)⟩⟩, ⟨.polynomial 22, [10, 110, 102], ⟨areaIndex (2,3,1), true, (305029/1000000)⟩⟩, ⟨.polynomial 23, [81, 9, 111], ⟨areaIndex (5,1,6), false, (22993/40000)⟩⟩, ⟨.polynomial 24, [112, 110, 20], ⟨areaIndex (2,1,7), true, (79901/250000)⟩⟩, ⟨.polynomial 4, [2, 107, 116, 109, 79], ⟨areaIndex (2,3,4), true, (63743/500000)⟩⟩, ⟨.polynomial 26, [111, 31, 108, 107, 59], ⟨areaIndex (3,5,8), true, (7587/62500)⟩⟩, ⟨.polynomial 27, [108, 11, 0, 107, 20], ⟨areaIndex (3,1,8), true, (37799/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,8), true, (37799/250000)⟩, ⟨areaIndex (3,5,8), true, (7587/62500)⟩, ⟨areaIndex (2,3,4), true, (63743/500000)⟩, ⟨areaIndex (2,1,7), true, (79901/250000)⟩, ⟨areaIndex (5,1,6), false, (22993/40000)⟩, ⟨areaIndex (2,3,1), true, (305029/1000000)⟩, ⟨areaIndex (0,5,1), true, (158871/500000)⟩, ⟨areaIndex (0,4,8), true, (74703/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [9, 102, 128, 3, 25], ⟨areaIndex (0,1,7), true, (34437/250000)⟩⟩, ⟨.polynomial 9, [109, 128, 13, 7, 1, 31, 94], ⟨areaIndex (1,6,8), true, (58673/500000)⟩⟩, ⟨.polynomial 10, [115, 128, 108, 19, 111, 133, 63], ⟨areaIndex (0,5,6), true, (147889/1000000)⟩⟩, ⟨.polynomial 29, [115, 117, 106, 19, 22, 119, 13], ⟨areaIndex (2,4,6), true, (27957/200000)⟩⟩, ⟨.polynomial 30, [117, 2, 110, 16, 113, 26, 65], ⟨areaIndex (5,6,8), true, (62857/250000)⟩⟩, ⟨.polynomial 13, [143, 2, 19], ⟨areaIndex (0,2,5), true, (389121/1000000)⟩⟩, ⟨.polynomial 15, [134, 5, 108], ⟨areaIndex (0,5,1), true, (80937/250000)⟩⟩, ⟨.polynomial 33, [4, 130, 2], ⟨areaIndex (0,5,8), true, (492317/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,8), true, (492317/1000000)⟩, ⟨areaIndex (0,5,1), true, (80937/250000)⟩, ⟨areaIndex (0,2,5), true, (389121/1000000)⟩, ⟨areaIndex (5,6,8), true, (62857/250000)⟩, ⟨areaIndex (2,4,6), true, (27957/200000)⟩, ⟨areaIndex (0,5,6), true, (147889/1000000)⟩, ⟨areaIndex (1,6,8), true, (58673/500000)⟩, ⟨areaIndex (0,1,7), true, (34437/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [13, 94, 117], ⟨areaIndex (2,3,5), true, (209367/1000000)⟩⟩, ⟨.polynomial 31, [95, 12, 111], ⟨areaIndex (2,5,7), false, (403453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [107, 6, 141, 148, 9, 13, 113], ⟨areaIndex (1,6,7), true, (136429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [106, 125, 22, 149, 146, 2, 84], ⟨areaIndex (3,5,6), true, (306831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [105, 0, 9, 29, 19, 122, 116], ⟨areaIndex (4,6,8), true, (38613/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [104, 0, 136, 144, 106, 126, 14], ⟨areaIndex (3,5,6), false, (29151/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [104, 116, 13, 142, 8, 132], ⟨areaIndex (2,5,7), true, (156719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [105, 117, 14, 143, 23, 128, 127], ⟨areaIndex (3,4,7), true, (56311/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,7), true, (56311/250000)⟩, ⟨areaIndex (2,5,7), true, (156719/1000000)⟩, ⟨areaIndex (3,5,6), false, (29151/50000)⟩, ⟨areaIndex (4,6,8), true, (38613/200000)⟩, ⟨areaIndex (3,5,6), true, (306831/1000000)⟩, ⟨areaIndex (1,6,7), true, (136429/1000000)⟩, ⟨areaIndex (2,5,7), false, (403453/1000000)⟩, ⟨areaIndex (2,3,5), true, (209367/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [106, 118, 15, 144, 149, 17, 16], ⟨areaIndex (3,7,8), true, (4771/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [106, 12, 140, 14, 152, 150], ⟨areaIndex (0,3,6), true, (5971/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [106, 16, 141, 144, 158, 23, 137], ⟨areaIndex (2,3,6), true, (29847/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [104, 8, 133, 135, 137, 4], ⟨areaIndex (2,5,6), true, (14827/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [105, 9, 134, 136, 22, 132, 4], ⟨areaIndex (3,4,6), true, (102677/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [106, 10, 135, 137, 140, 21, 4], ⟨areaIndex (3,6,8), true, (53861/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [103, 124, 125, 127, 153, 19, 148], ⟨areaIndex (0,6,7), true, (102751/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [27, 12, 80, 125, 106, 131], ⟨areaIndex (3,1,7), false, (545207/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,1,7), false, (545207/1000000)⟩, ⟨areaIndex (0,6,7), true, (102751/1000000)⟩, ⟨areaIndex (3,6,8), true, (53861/500000)⟩, ⟨areaIndex (3,4,6), true, (102677/500000)⟩, ⟨areaIndex (2,5,6), true, (14827/100000)⟩, ⟨areaIndex (2,3,6), true, (29847/250000)⟩, ⟨areaIndex (0,3,6), true, (5971/62500)⟩, ⟨areaIndex (3,7,8), true, (4771/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [162, 1, 138], ⟨areaIndex (0,2,7), true, (288751/1000000)⟩⟩, ⟨.polynomial 19, [7, 156, 4], ⟨areaIndex (0,3,4), true, (39389/100000)⟩⟩, ⟨.polynomial 20, [157, 149, 13], ⟨areaIndex (0,4,8), true, (75813/200000)⟩⟩, ⟨.polynomial 22, [8, 143, 135], ⟨areaIndex (2,3,1), true, (76347/250000)⟩⟩, ⟨.polynomial 23, [114, 8, 144], ⟨areaIndex (5,1,6), false, (574787/1000000)⟩⟩, ⟨.polynomial 24, [145, 143, 18], ⟨areaIndex (2,1,7), true, (322429/1000000)⟩⟩, ⟨.polynomial 4, [2, 140, 149, 142, 112], ⟨areaIndex (2,3,4), true, (15943/125000)⟩⟩, ⟨.polynomial 26, [144, 31, 141, 140, 92], ⟨areaIndex (3,5,8), true, (122249/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,5,8), true, (122249/1000000)⟩, ⟨areaIndex (2,3,4), true, (15943/125000)⟩, ⟨areaIndex (2,1,7), true, (322429/1000000)⟩, ⟨areaIndex (5,1,6), false, (574787/1000000)⟩, ⟨areaIndex (2,3,1), true, (76347/250000)⟩, ⟨areaIndex (0,4,8), true, (75813/200000)⟩, ⟨areaIndex (0,3,4), true, (39389/100000)⟩, ⟨areaIndex (0,2,7), true, (288751/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [141, 10, 0, 140, 18], ⟨areaIndex (3,1,8), true, (38151/250000)⟩⟩, ⟨.polynomial 7, [8, 135, 161, 3, 23], ⟨areaIndex (0,1,7), true, (140883/1000000)⟩⟩, ⟨.polynomial 9, [142, 26, 12, 27, 1, 31, 127], ⟨areaIndex (1,6,8), true, (120013/1000000)⟩⟩, ⟨.polynomial 10, [148, 161, 141, 17, 144, 166, 96], ⟨areaIndex (0,5,6), true, (14793/100000)⟩⟩, ⟨.polynomial 29, [148, 150, 139, 17, 20, 152, 12], ⟨areaIndex (2,4,6), true, (35017/250000)⟩⟩, ⟨.polynomial 30, [150, 2, 143, 15, 146, 24, 98], ⟨areaIndex (5,6,8), true, (128933/500000)⟩⟩, ⟨.polynomial 13, [176, 2, 18], ⟨areaIndex (0,2,5), true, (973/2500)⟩⟩, ⟨.polynomial 15, [167, 5, 141], ⟨areaIndex (0,5,1), true, (326883/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,1), true, (326883/1000000)⟩, ⟨areaIndex (0,2,5), true, (973/2500)⟩, ⟨areaIndex (5,6,8), true, (128933/500000)⟩, ⟨areaIndex (2,4,6), true, (35017/250000)⟩, ⟨areaIndex (0,5,6), true, (14793/100000)⟩, ⟨areaIndex (1,6,8), true, (120013/1000000)⟩, ⟨areaIndex (0,1,7), true, (140883/1000000)⟩, ⟨areaIndex (3,1,8), true, (38151/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [4, 163, 2], ⟨areaIndex (0,5,8), true, (124699/250000)⟩⟩, ⟨.polynomial 34, [13, 127, 150], ⟨areaIndex (2,3,5), true, (104863/500000)⟩⟩, ⟨.polynomial 31, [128, 12, 144], ⟨areaIndex (2,5,7), false, (100157/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [140, 6, 174, 181, 9, 13, 146], ⟨areaIndex (1,6,7), true, (34391/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [139, 158, 21, 182, 179, 2, 117], ⟨areaIndex (3,5,6), true, (306907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [138, 0, 9, 27, 18, 155, 149], ⟨areaIndex (4,6,8), true, (19507/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [137, 0, 169, 177, 139, 159, 14], ⟨areaIndex (3,5,6), false, (5829/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [137, 149, 13, 175, 8, 165], ⟨areaIndex (2,5,7), true, (15673/100000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,7), true, (15673/100000)⟩, ⟨areaIndex (3,5,6), false, (5829/10000)⟩, ⟨areaIndex (4,6,8), true, (19507/100000)⟩, ⟨areaIndex (3,5,6), true, (306907/1000000)⟩, ⟨areaIndex (1,6,7), true, (34391/250000)⟩, ⟨areaIndex (2,5,7), false, (100157/250000)⟩, ⟨areaIndex (2,3,5), true, (104863/500000)⟩, ⟨areaIndex (0,5,8), true, (124699/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [138, 150, 14, 176, 22, 161, 160], ⟨areaIndex (3,4,7), true, (112661/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [139, 151, 15, 177, 182, 17, 16], ⟨areaIndex (3,7,8), true, (23943/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [139, 12, 173, 14, 185, 183], ⟨areaIndex (0,3,6), true, (95541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [139, 16, 174, 177, 191, 23, 170], ⟨areaIndex (2,3,6), true, (119433/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [137, 8, 166, 168, 170, 4], ⟨areaIndex (2,5,6), true, (9267/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [138, 9, 167, 169, 22, 165, 4], ⟨areaIndex (3,4,6), true, (102703/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [139, 10, 168, 170, 173, 21, 4], ⟨areaIndex (3,6,8), true, (27011/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [136, 157, 158, 160, 186, 19, 181], ⟨areaIndex (0,6,7), true, (51379/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,6,7), true, (51379/500000)⟩, ⟨areaIndex (3,6,8), true, (27011/250000)⟩, ⟨areaIndex (3,4,6), true, (102703/500000)⟩, ⟨areaIndex (2,5,6), true, (9267/62500)⟩, ⟨areaIndex (2,3,6), true, (119433/1000000)⟩, ⟨areaIndex (0,3,6), true, (95541/1000000)⟩, ⟨areaIndex (3,7,8), true, (23943/200000)⟩, ⟨areaIndex (3,4,7), true, (112661/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [27, 12, 113, 158, 139, 164], ⟨areaIndex (3,1,7), false, (272593/500000)⟩⟩, ⟨.polynomial 32, [195, 1, 171], ⟨areaIndex (0,2,7), true, (144379/500000)⟩⟩, ⟨.polynomial 19, [7, 189, 4], ⟨areaIndex (0,3,4), true, (393947/1000000)⟩⟩, ⟨.polynomial 20, [190, 182, 13], ⟨areaIndex (0,4,8), true, (38107/100000)⟩⟩, ⟨.polynomial 22, [8, 176, 168], ⟨areaIndex (2,3,1), true, (305433/1000000)⟩⟩, ⟨.polynomial 23, [147, 8, 177], ⟨areaIndex (5,1,6), false, (114957/200000)⟩⟩, ⟨.polynomial 24, [178, 176, 18], ⟨areaIndex (2,1,7), true, (80891/250000)⟩⟩, ⟨.polynomial 4, [2, 173, 182, 175, 145], ⟨areaIndex (2,3,4), true, (1993/15625)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,4), true, (1993/15625)⟩, ⟨areaIndex (2,1,7), true, (80891/250000)⟩, ⟨areaIndex (5,1,6), false, (114957/200000)⟩, ⟨areaIndex (2,3,1), true, (305433/1000000)⟩, ⟨areaIndex (0,4,8), true, (38107/100000)⟩, ⟨areaIndex (0,3,4), true, (393947/1000000)⟩, ⟨areaIndex (0,2,7), true, (144379/500000)⟩, ⟨areaIndex (3,1,7), false, (272593/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [177, 31, 174, 173, 125], ⟨areaIndex (3,5,8), true, (61261/500000)⟩⟩, ⟨.polynomial 27, [174, 10, 0, 173, 18], ⟨areaIndex (3,1,8), true, (153077/1000000)⟩⟩, ⟨.polynomial 7, [8, 168, 194, 3, 23], ⟨areaIndex (0,1,7), true, (142141/1000000)⟩⟩, ⟨.polynomial 9, [175, 26, 12, 27, 1, 31, 160], ⟨areaIndex (1,6,8), true, (121317/1000000)⟩⟩, ⟨.polynomial 10, [181, 194, 174, 17, 177, 199, 129], ⟨areaIndex (0,5,6), true, (36983/250000)⟩⟩, ⟨.polynomial 29, [181, 183, 172, 17, 20, 185, 12], ⟨areaIndex (2,4,6), true, (70047/500000)⟩⟩, ⟨.polynomial 30, [183, 2, 176, 15, 179, 24, 131], ⟨areaIndex (5,6,8), true, (260247/1000000)⟩⟩, ⟨.polynomial 15, [199, 4, 173], ⟨areaIndex (0,5,1), true, (328141/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,1), true, (328141/1000000)⟩, ⟨areaIndex (5,6,8), true, (260247/1000000)⟩, ⟨areaIndex (2,4,6), true, (70047/500000)⟩, ⟨areaIndex (0,5,6), true, (36983/250000)⟩, ⟨areaIndex (1,6,8), true, (121317/1000000)⟩, ⟨areaIndex (0,1,7), true, (142141/1000000)⟩, ⟨areaIndex (3,1,8), true, (153077/1000000)⟩, ⟨areaIndex (3,5,8), true, (61261/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [3, 195, 1], ⟨areaIndex (0,5,8), true, (501179/1000000)⟩⟩, ⟨.polynomial 34, [12, 159, 182], ⟨areaIndex (2,3,5), true, (209771/1000000)⟩⟩, ⟨.polynomial 31, [160, 11, 176], ⟨areaIndex (2,5,7), false, (399493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [172, 5, 206, 213, 8, 12, 178], ⟨areaIndex (1,6,7), true, (69007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [171, 190, 20, 214, 211, 2, 149], ⟨areaIndex (3,5,6), true, (76729/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [170, 0, 8, 26, 17, 187, 181], ⟨areaIndex (4,6,8), true, (48947/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [169, 0, 201, 209, 171, 191, 13], ⟨areaIndex (3,5,6), false, (291431/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [169, 181, 12, 207, 20, 192, 191], ⟨areaIndex (3,4,7), true, (22533/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,7), true, (22533/100000)⟩, ⟨areaIndex (3,5,6), false, (291431/500000)⟩, ⟨areaIndex (4,6,8), true, (48947/250000)⟩, ⟨areaIndex (3,5,6), true, (76729/250000)⟩, ⟨areaIndex (1,6,7), true, (69007/500000)⟩, ⟨areaIndex (2,5,7), false, (399493/1000000)⟩, ⟨areaIndex (2,3,5), true, (209771/1000000)⟩, ⟨areaIndex (0,5,8), true, (501179/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [170, 182, 13, 208, 213, 15, 14], ⟨areaIndex (3,7,8), true, (59933/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [170, 10, 204, 12, 216, 214], ⟨areaIndex (0,3,6), true, (47771/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [170, 14, 205, 208, 222, 21, 201], ⟨areaIndex (2,3,6), true, (59719/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [168, 7, 197, 199, 19, 195, 3], ⟨areaIndex (3,4,6), true, (51353/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [169, 8, 198, 200, 203, 18, 3], ⟨areaIndex (3,6,8), true, (108153/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [23, 9, 142, 187, 168, 193], ⟨areaIndex (3,1,7), false, (109037/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [24, 10, 143, 188, 21, 20, 1], ⟨areaIndex (3,7,8), true, (59999/500000)⟩⟩, ⟨.polynomial 19, [5, 218, 3], ⟨areaIndex (0,3,4), true, (196977/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,4), true, (196977/500000)⟩, ⟨areaIndex (3,7,8), true, (59999/500000)⟩, ⟨areaIndex (3,1,7), false, (109037/200000)⟩, ⟨areaIndex (3,6,8), true, (108153/1000000)⟩, ⟨areaIndex (3,4,6), true, (51353/250000)⟩, ⟨areaIndex (2,3,6), true, (59719/500000)⟩, ⟨areaIndex (0,3,6), true, (47771/500000)⟩, ⟨areaIndex (3,7,8), true, (59933/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [219, 211, 10], ⟨areaIndex (0,4,8), true, (95447/250000)⟩⟩, ⟨.polynomial 22, [6, 205, 197], ⟨areaIndex (2,3,1), true, (152719/500000)⟩⟩, ⟨.polynomial 24, [206, 204, 14], ⟨areaIndex (2,1,7), true, (162007/500000)⟩⟩, ⟨.polynomial 26, [204, 25, 201, 200, 152], ⟨areaIndex (3,5,8), true, (61307/500000)⟩⟩, ⟨.polynomial 27, [201, 7, 0, 200, 13], ⟨areaIndex (3,1,8), true, (38309/250000)⟩⟩, ⟨.polynomial 7, [35, 195, 221, 2, 18], ⟨areaIndex (0,1,7), true, (2853/20000)⟩⟩, ⟨.polynomial 9, [202, 21, 9, 22, 1, 25, 187], ⟨areaIndex (1,6,8), true, (60901/500000)⟩⟩, ⟨.polynomial 29, [207, 209, 198, 12, 15, 211, 9], ⟨areaIndex (2,4,6), true, (2189/15625)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,6), true, (2189/15625)⟩, ⟨areaIndex (1,6,8), true, (60901/500000)⟩, ⟨areaIndex (0,1,7), true, (2853/20000)⟩, ⟨areaIndex (3,1,8), true, (38309/250000)⟩, ⟨areaIndex (3,5,8), true, (61307/500000)⟩, ⟨areaIndex (2,1,7), true, (162007/500000)⟩, ⟨areaIndex (2,3,1), true, (152719/500000)⟩, ⟨areaIndex (0,4,8), true, (95447/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [209, 1, 202, 11, 205, 18, 157], ⟨areaIndex (5,6,8), true, (261101/1000000)⟩⟩, ⟨.polynomial 15, [225, 3, 199], ⟨areaIndex (0,5,1), true, (6573/20000)⟩⟩, ⟨.polynomial 33, [29, 221, 1], ⟨areaIndex (0,5,8), true, (502033/1000000)⟩⟩, ⟨.polynomial 34, [9, 185, 208], ⟨areaIndex (2,3,5), true, (13111/62500)⟩⟩, ⟨.polynomial 31, [186, 9, 202], ⟨areaIndex (2,5,7), false, (399043/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨areaIndex (0,3,1), true, (6573/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [199, 6, 233, 240, 8, 11, 205], ⟨areaIndex (1,6,7), true, (69097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [198, 217, 47, 241, 238, 3, 176], ⟨areaIndex (3,5,6), true, (306917/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,6), true, (306917/1000000)⟩, ⟨areaIndex (1,6,7), true, (69097/500000)⟩, ⟨areaIndex (0,3,1), true, (6573/20000)⟩, ⟨areaIndex (2,5,7), false, (399043/1000000)⟩, ⟨areaIndex (2,3,5), true, (13111/62500)⟩, ⟨areaIndex (0,5,8), true, (502033/1000000)⟩, ⟨areaIndex (0,5,1), true, (6573/20000)⟩, ⟨areaIndex (5,6,8), true, (261101/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [197, 0, 35, 22, 2, 6], ⟨areaIndex (0,1,6), true, (23257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [198, 1, 36, 23, 16, 215, 209], ⟨areaIndex (4,6,8), true, (39209/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [197, 0, 229, 237, 199, 219, 14], ⟨areaIndex (3,5,6), false, (582849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [197, 209, 13, 235, 19, 220, 219], ⟨areaIndex (3,4,7), true, (225331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [196, 13, 231, 3, 248, 18, 227], ⟨areaIndex (2,3,6), true, (119439/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [194, 6, 223, 225, 228, 16, 22], ⟨areaIndex (3,6,8), true, (108203/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [191, 212, 213, 215, 241, 41, 5], ⟨areaIndex (0,6,7), true, (102763/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [49, 8, 168, 213, 19, 18, 1], ⟨areaIndex (3,7,8), true, (120083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,7,8), true, (120083/1000000)⟩, ⟨areaIndex (0,6,7), true, (102763/1000000)⟩, ⟨areaIndex (3,6,8), true, (108203/1000000)⟩, ⟨areaIndex (2,3,6), true, (119439/1000000)⟩, ⟨areaIndex (3,4,7), true, (225331/1000000)⟩, ⟨areaIndex (3,5,6), false, (582849/1000000)⟩, ⟨areaIndex (4,6,8), true, (39209/200000)⟩, ⟨areaIndex (0,1,6), true, (23257/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [250, 1, 226], ⟨areaIndex (0,2,7), true, (288763/1000000)⟩⟩, ⟨.polynomial 20, [244, 236, 7], ⟨areaIndex (0,4,8), true, (76409/200000)⟩⟩, ⟨.polynomial 22, [5, 230, 222], ⟨areaIndex (2,3,1), true, (305439/1000000)⟩⟩, ⟨.polynomial 24, [231, 229, 12], ⟨areaIndex (2,1,7), true, (162097/500000)⟩⟩, ⟨.polynomial 26, [229, 23, 226, 225, 177], ⟨areaIndex (3,5,8), true, (24529/200000)⟩⟩, ⟨.polynomial 27, [226, 7, 0, 225, 10], ⟨areaIndex (3,1,8), true, (153307/1000000)⟩⟩, ⟨.polynomial 7, [5, 220, 246, 2, 17], ⟨areaIndex (0,1,7), true, (71427/500000)⟩⟩, ⟨.polynomial 9, [227, 20, 9, 21, 1, 50, 212], ⟨areaIndex (1,6,8), true, (121989/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,6,8), true, (121989/1000000)⟩, ⟨areaIndex (0,1,7), true, (71427/500000)⟩, ⟨areaIndex (3,1,8), true, (153307/1000000)⟩, ⟨areaIndex (3,5,8), true, (24529/200000)⟩, ⟨areaIndex (2,1,7), true, (162097/500000)⟩, ⟨areaIndex (2,3,1), true, (305439/1000000)⟩, ⟨areaIndex (0,4,8), true, (76409/200000)⟩, ⟨areaIndex (0,2,7), true, (288763/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 10, [233, 15, 226, 38, 229, 251, 181], ⟨areaIndex (0,5,6), true, (147937/1000000)⟩⟩, ⟨.polynomial 29, [233, 235, 224, 12, 13, 237, 35], ⟨areaIndex (2,4,6), true, (140097/1000000)⟩⟩, ⟨.polynomial 30, [235, 2, 228, 12, 231, 16, 183], ⟨areaIndex (5,6,8), true, (261413/1000000)⟩⟩, ⟨.polynomial 15, [251, 4, 225], ⟨areaIndex (0,5,1), true, (164427/500000)⟩⟩, ⟨.polynomial 33, [3, 247, 1], ⟨areaIndex (0,5,8), true, (10047/20000)⟩⟩, ⟨.polynomial 34, [10, 211, 234], ⟨areaIndex (2,3,5), true, (209777/1000000)⟩⟩, ⟨.polynomial 31, [212, 10, 228], ⟨areaIndex (2,5,7), false, (398863/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨areaIndex (0,3,1), true, (164427/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,1), true, (164427/500000)⟩, ⟨areaIndex (2,5,7), false, (398863/1000000)⟩, ⟨areaIndex (2,3,5), true, (209777/1000000)⟩, ⟨areaIndex (0,5,8), true, (10047/20000)⟩, ⟨areaIndex (0,5,1), true, (164427/500000)⟩, ⟨areaIndex (5,6,8), true, (261413/1000000)⟩, ⟨areaIndex (2,4,6), true, (140097/1000000)⟩, ⟨areaIndex (0,5,6), true, (147937/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [225, 6, 259, 266, 9, 12, 231], ⟨areaIndex (1,6,7), true, (69133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [224, 243, 18, 267, 264, 3, 202], ⟨areaIndex (3,5,6), true, (153459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [223, 0, 9, 48, 2, 6], ⟨areaIndex (0,1,6), true, (93087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [224, 1, 10, 49, 17, 241, 235], ⟨areaIndex (4,6,8), true, (196137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [223, 0, 255, 263, 225, 245, 15], ⟨areaIndex (3,5,6), false, (145711/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [218, 4, 247, 249, 252, 15, 21], ⟨areaIndex (3,6,8), true, (108231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [215, 236, 237, 239, 265, 13, 3], ⟨areaIndex (0,6,7), true, (4111/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [73, 6, 192, 237, 18, 17, 1], ⟨areaIndex (3,7,8), true, (60061/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,7,8), true, (60061/500000)⟩, ⟨areaIndex (0,6,7), true, (4111/40000)⟩, ⟨areaIndex (3,6,8), true, (108231/1000000)⟩, ⟨areaIndex (3,5,6), false, (145711/250000)⟩, ⟨areaIndex (4,6,8), true, (196137/1000000)⟩, ⟨areaIndex (0,1,6), true, (93087/1000000)⟩, ⟨areaIndex (3,5,6), true, (153459/500000)⟩, ⟨areaIndex (1,6,7), true, (69133/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [274, 1, 250], ⟨areaIndex (0,2,7), true, (11551/40000)⟩⟩, ⟨.polynomial 20, [268, 260, 5], ⟨areaIndex (0,4,8), true, (382137/1000000)⟩⟩, ⟨.polynomial 24, [254, 252, 9], ⟨areaIndex (2,1,7), true, (162133/500000)⟩⟩, ⟨.polynomial 26, [252, 21, 249, 248, 200], ⟨areaIndex (3,5,8), true, (122659/1000000)⟩⟩, ⟨.polynomial 27, [249, 6, 0, 248, 7], ⟨areaIndex (3,1,8), true, (30669/200000)⟩⟩, ⟨.polynomial 7, [4, 243, 269, 2, 14], ⟨areaIndex (0,1,7), true, (71469/500000)⟩⟩, ⟨.polynomial 9, [250, 17, 8, 18, 1, 21, 235], ⟨areaIndex (1,6,8), true, (122067/1000000)⟩⟩, ⟨.polynomial 10, [256, 12, 249, 61, 252, 274, 204], ⟨areaIndex (0,5,6), true, (147949/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,6), true, (147949/1000000)⟩, ⟨areaIndex (1,6,8), true, (122067/1000000)⟩, ⟨areaIndex (0,1,7), true, (71469/500000)⟩, ⟨areaIndex (3,1,8), true, (30669/200000)⟩, ⟨areaIndex (3,5,8), true, (122659/1000000)⟩, ⟨areaIndex (2,1,7), true, (162133/500000)⟩, ⟨areaIndex (0,4,8), true, (382137/1000000)⟩, ⟨areaIndex (0,2,7), true, (11551/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [257, 1, 250, 10, 253, 12, 205], ⟨areaIndex (5,6,8), true, (261531/1000000)⟩⟩, ⟨.polynomial 13, [283, 1, 92], ⟨areaIndex (0,2,5), true, (389221/1000000)⟩⟩, ⟨.polynomial 15, [274, 4, 248], ⟨areaIndex (0,5,1), true, (164469/500000)⟩⟩, ⟨.polynomial 33, [3, 270, 2], ⟨areaIndex (0,5,8), true, (6281/12500)⟩⟩, ⟨.polynomial 31, [234, 9, 250], ⟨areaIndex (2,5,7), false, (398791/1000000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (0,3,1), true, (164469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [247, 28, 281, 288, 8, 11, 253], ⟨areaIndex (1,6,7), true, (17287/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [244, 21, 7, 69, 1, 4], ⟨areaIndex (0,1,6), true, (23279/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,1,6), true, (23279/250000)⟩, ⟨areaIndex (1,6,7), true, (17287/125000)⟩, ⟨areaIndex (0,3,1), true, (164469/500000)⟩, ⟨areaIndex (2,5,7), false, (398791/1000000)⟩, ⟨areaIndex (0,5,8), true, (6281/12500)⟩, ⟨areaIndex (0,5,1), true, (164469/500000)⟩, ⟨areaIndex (0,2,5), true, (389221/1000000)⟩, ⟨areaIndex (5,6,8), true, (261531/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [245, 22, 8, 70, 14, 262, 256], ⟨areaIndex (4,6,8), true, (19617/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [244, 0, 276, 284, 246, 266, 13], ⟨areaIndex (3,5,6), false, (291421/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [244, 256, 12, 282, 8, 272], ⟨areaIndex (2,5,7), true, (156733/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [244, 10, 278, 11, 290, 288], ⟨areaIndex (0,3,6), true, (11943/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [241, 5, 270, 272, 274, 1], ⟨areaIndex (2,5,6), true, (148273/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [242, 6, 271, 273, 276, 16, 21], ⟨areaIndex (3,6,8), true, (27061/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [239, 260, 261, 263, 289, 14, 6], ⟨areaIndex (0,6,7), true, (51391/500000)⟩⟩, ⟨.polynomial 32, [297, 0, 273], ⟨areaIndex (0,2,7), true, (144391/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,7), true, (144391/500000)⟩, ⟨areaIndex (0,6,7), true, (51391/500000)⟩, ⟨areaIndex (3,6,8), true, (27061/250000)⟩, ⟨areaIndex (2,5,6), true, (148273/1000000)⟩, ⟨areaIndex (0,3,6), true, (11943/125000)⟩, ⟨areaIndex (2,5,7), true, (156733/1000000)⟩, ⟨areaIndex (3,5,6), false, (291421/500000)⟩, ⟨areaIndex (4,6,8), true, (19617/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [291, 283, 7], ⟨areaIndex (0,4,8), true, (38217/100000)⟩⟩, ⟨.polynomial 24, [277, 275, 10], ⟨areaIndex (2,1,7), true, (40537/125000)⟩⟩, ⟨.polynomial 26, [275, 21, 272, 271, 223], ⟨areaIndex (3,5,8), true, (61333/500000)⟩⟩, ⟨.polynomial 27, [272, 5, 0, 271, 9], ⟨areaIndex (3,1,8), true, (76681/500000)⟩⟩, ⟨.polynomial 7, [4, 266, 292, 2, 15], ⟨areaIndex (0,1,7), true, (35743/250000)⟩⟩, ⟨.polynomial 9, [273, 17, 7, 18, 1, 21, 258], ⟨areaIndex (1,6,8), true, (61051/500000)⟩⟩, ⟨.polynomial 10, [279, 14, 272, 10, 275, 297, 227], ⟨areaIndex (0,5,6), true, (29591/200000)⟩⟩, ⟨.polynomial 30, [280, 1, 273, 9, 276, 14, 228], ⟨areaIndex (5,6,8), true, (32697/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,8), true, (32697/125000)⟩, ⟨areaIndex (0,5,6), true, (29591/200000)⟩, ⟨areaIndex (1,6,8), true, (61051/500000)⟩, ⟨areaIndex (0,1,7), true, (35743/250000)⟩, ⟨areaIndex (3,1,8), true, (76681/500000)⟩, ⟨areaIndex (3,5,8), true, (61333/500000)⟩, ⟨areaIndex (2,1,7), true, (40537/125000)⟩, ⟨areaIndex (0,4,8), true, (38217/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [296, 3, 270], ⟨areaIndex (0,5,1), true, (82243/250000)⟩⟩, ⟨.polynomial 31, [255, 7, 271], ⟨areaIndex (2,5,7), false, (398761/1000000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (0,3,1), true, (82243/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [268, 49, 302, 309, 6, 9, 274], ⟨areaIndex (1,6,7), true, (34577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [265, 42, 5, 16, 1, 3], ⟨areaIndex (0,1,6), true, (11641/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [266, 43, 6, 17, 12, 283, 277], ⟨areaIndex (4,6,8), true, (196181/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [263, 6, 297, 7, 309, 307], ⟨areaIndex (0,3,6), true, (19109/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [256, 277, 278, 280, 306, 8, 2], ⟨areaIndex (0,6,7), true, (20557/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,6,7), true, (20557/200000)⟩, ⟨areaIndex (0,3,6), true, (19109/200000)⟩, ⟨areaIndex (4,6,8), true, (196181/1000000)⟩, ⟨areaIndex (0,1,6), true, (11641/125000)⟩, ⟨areaIndex (1,6,7), true, (34577/250000)⟩, ⟨areaIndex (0,3,1), true, (82243/250000)⟩, ⟨areaIndex (2,5,7), false, (398761/1000000)⟩, ⟨areaIndex (0,5,1), true, (82243/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [314, 0, 290], ⟨areaIndex (0,2,7), true, (57757/200000)⟩⟩, ⟨.polynomial 20, [308, 300, 3], ⟨areaIndex (0,4,8), true, (382181/1000000)⟩⟩, ⟨.polynomial 24, [294, 292, 6], ⟨areaIndex (2,1,7), true, (81077/250000)⟩⟩, ⟨.polynomial 36, [8, 12, 4, 10, 272], ⟨areaIndex (0,1,6), true, (93129/1000000)⟩⟩, ⟨.polynomial 7, [3, 282, 308, 1, 10], ⟨areaIndex (0,1,7), true, (142987/1000000)⟩⟩, ⟨.polynomial 10, [294, 1, 287, 6, 290, 312, 242], ⟨areaIndex (0,5,6), true, (73979/500000)⟩⟩, ⟨.polynomial 13, [320, 0, 25], ⟨areaIndex (0,2,5), true, (389231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [273, 285, 2, 311, 0, 301], ⟨areaIndex (2,5,7), true, (31347/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,7), true, (31347/200000)⟩, ⟨areaIndex (0,2,5), true, (389231/1000000)⟩, ⟨areaIndex (0,5,6), true, (73979/500000)⟩, ⟨areaIndex (0,1,7), true, (142987/1000000)⟩, ⟨areaIndex (0,1,6), true, (93129/1000000)⟩, ⟨areaIndex (2,1,7), true, (81077/250000)⟩, ⟨areaIndex (0,4,8), true, (382181/1000000)⟩, ⟨areaIndex (0,2,7), true, (57757/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,5, true⟩, [270, 286, 5, 0, 271, 267], ⟨areaIndex (3,5,7), false, (504133/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,7), false, (504133/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-382181/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305439/1000000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-58683/200000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation26
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (131583841/100000000)
end CoordinateRelation26
def factor26 : Polynomial := [((-81170541/100000000),[2]), ((81170541/100000000),[1]), ((131583841/100000000),[2, 9]), ((-131583841/100000000),[1, 9])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (382181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((382181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,1), true, (305439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (58683/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((58683/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (5373/10000) (3049/10000) (131583841/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (5373/10000) (57757/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (57757/200000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (504133/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((504133/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((15803/125000),(229831/500000)), ((124467/1000000),(12761/25000)), ((180141/250000),(430041/500000)), ((101721/200000),(791067/1000000)), ((180141/250000),(430041/500000)), ((33771/62500),(109197/125000)), ((78411/500000),(23149/50000)), ((6857/31250),(16253/31250)), ((327437/1000000),(122229/200000)), ((616873/1000000),(427643/500000)), ((27587/31250),1), ((15803/125000),(204443/500000)), ((124467/1000000),(484193/1000000)), ((142997/200000),1)]

def box0 : Box := [((126411/1000000),(229853/500000)), ((124467/1000000),(31907/62500)), ((144079/200000),(430073/500000)), ((508527/1000000),(791323/1000000)), ((14411/20000),(430073/500000)), ((108057/200000),(436797/500000)), ((156361/1000000),(117821/250000)), ((109649/500000),(130797/250000)), ((5102/15625),(122639/200000)), ((590797/1000000),(214209/250000)), ((881407/1000000),1), ((126413/1000000),(204571/500000)), ((124467/1000000),(123619/250000)), ((357199/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(126411/1000000)⟩, ⟨1,1,true,(124467/1000000)⟩, ⟨2,3,true,(508527/1000000)⟩, ⟨2,11,false,(204571/500000)⟩, ⟨3,12,true,(124467/1000000)⟩, ⟨4,11,true,(126413/1000000)⟩, ⟨5,1,false,(31907/62500)⟩, ⟨6,4,true,(14411/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126411/1000000),(229853/500000)), ((124467/1000000),(31907/62500)), ((144079/200000),(215033/250000)), ((508527/1000000),(791087/1000000)), ((14411/20000),(430073/500000)), ((108057/200000),(436797/500000)), ((156361/1000000),(92921/200000)), ((109649/500000),(130797/250000)), ((5102/15625),(122639/200000)), ((590797/1000000),(213897/250000)), ((441293/500000),1), ((126413/1000000),(204571/500000)), ((124467/1000000),(60539/125000)), ((714929/1000000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(215033/250000)⟩, ⟨7,10,true,(441293/500000)⟩, ⟨8,3,false,(791141/1000000)⟩, ⟨9,3,false,(791087/1000000)⟩, ⟨10,13,true,(714929/1000000)⟩, ⟨11,12,false,(60539/125000)⟩, ⟨12,9,false,(213897/250000)⟩, ⟨13,6,false,(92921/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126411/1000000),(229853/500000)), ((124467/1000000),(31907/62500)), ((14411/20000),(430041/500000)), ((508527/1000000),(791087/1000000)), ((14411/20000),(215033/250000)), ((108057/200000),(436797/500000)), ((7837/50000),(92921/200000)), ((219411/1000000),(130167/250000)), ((5102/15625),(611499/1000000)), ((613811/1000000),(213897/250000)), ((441293/500000),1), ((126413/1000000),(204571/500000)), ((124467/1000000),(60539/125000)), ((714929/1000000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(613811/1000000)⟩, ⟨15,7,false,(130167/250000)⟩, ⟨16,7,true,(219411/1000000)⟩, ⟨17,6,true,(7837/50000)⟩, ⟨18,8,false,(611499/1000000)⟩, ⟨19,2,true,(14411/20000)⟩, ⟨19,4,false,(215033/250000)⟩, ⟨20,2,false,(430041/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15803/125000),(229831/500000)), ((124467/1000000),(31907/62500)), ((14411/20000),(430041/500000)), ((254297/500000),(791087/1000000)), ((14411/20000),(430041/500000)), ((33771/62500),(109197/125000)), ((7837/50000),(92921/200000)), ((219411/1000000),(130167/250000)), ((163649/500000),(611499/1000000)), ((616873/1000000),(213897/250000)), ((441293/500000),1), ((126413/1000000),(204571/500000)), ((124467/1000000),(60539/125000)), ((714929/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(430041/500000)⟩, ⟨22,5,false,(109197/125000)⟩, ⟨23,5,true,(33771/62500)⟩, ⟨24,0,false,(229831/500000)⟩, ⟨25,8,true,(163649/500000)⟩, ⟨26,9,true,(616873/1000000)⟩, ⟨0,0,true,(15803/125000)⟩, ⟨2,3,true,(254297/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15803/125000),(229831/500000)), ((124467/1000000),(12761/25000)), ((14411/20000),(430041/500000)), ((254297/500000),(791067/1000000)), ((180141/250000),(430041/500000)), ((33771/62500),(109197/125000)), ((7837/50000),(92921/200000)), ((219411/1000000),(130167/250000)), ((163649/500000),(611499/1000000)), ((616873/1000000),(213897/250000)), ((55173/62500),1), ((15803/125000),(204453/500000)), ((124467/1000000),(484193/1000000)), ((142997/200000),1)]
def cutGroup4 : List Cut := [⟨2,11,false,(204453/500000)⟩, ⟨4,11,true,(15803/125000)⟩, ⟨5,1,false,(12761/25000)⟩, ⟨6,4,true,(180141/250000)⟩, ⟨7,10,true,(55173/62500)⟩, ⟨8,3,false,(791067/1000000)⟩, ⟨10,13,true,(142997/200000)⟩, ⟨11,12,false,(484193/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15803/125000),(229831/500000)), ((124467/1000000),(12761/25000)), ((180141/250000),(430041/500000)), ((254297/500000),(791067/1000000)), ((180141/250000),(430041/500000)), ((33771/62500),(109197/125000)), ((15681/100000),(463229/1000000)), ((6857/31250),(520179/1000000)), ((16371/50000),(61119/100000)), ((616873/1000000),(213833/250000)), ((55173/62500),1), ((15803/125000),(204453/500000)), ((124467/1000000),(484193/1000000)), ((142997/200000),1)]
def cutGroup5 : List Cut := [⟨12,9,false,(213833/250000)⟩, ⟨13,6,false,(463229/1000000)⟩, ⟨15,7,false,(520179/1000000)⟩, ⟨16,7,true,(6857/31250)⟩, ⟨17,6,true,(15681/100000)⟩, ⟨18,8,false,(61119/100000)⟩, ⟨19,2,true,(180141/250000)⟩, ⟨25,8,true,(16371/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15803/125000),(229831/500000)), ((124467/1000000),(12761/25000)), ((180141/250000),(430041/500000)), ((101721/200000),(791067/1000000)), ((180141/250000),(430041/500000)), ((33771/62500),(109197/125000)), ((78411/500000),(23149/50000)), ((6857/31250),(16253/31250)), ((16371/50000),(122229/200000)), ((616873/1000000),(427643/500000)), ((27587/31250),1), ((15803/125000),(204443/500000)), ((124467/1000000),(484193/1000000)), ((142997/200000),1)]
def cutGroup6 : List Cut := [⟨2,3,true,(101721/200000)⟩, ⟨2,11,false,(204443/500000)⟩, ⟨7,10,true,(27587/31250)⟩, ⟨12,9,false,(427643/500000)⟩, ⟨13,6,false,(23149/50000)⟩, ⟨15,7,false,(16253/31250)⟩, ⟨17,6,true,(78411/500000)⟩, ⟨18,8,false,(122229/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨25,8,true,(327437/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP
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
  exact coordinate_bounds p hbox hs hstate33


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.BoundsRmpmmm
