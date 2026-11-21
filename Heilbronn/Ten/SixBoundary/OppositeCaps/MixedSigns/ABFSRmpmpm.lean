module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmpm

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (1,6,8) true) :: tb0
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
  have hf4 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb5 := (Bracket.fact (6,9,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb6 := (Bracket.fact (6,9,4) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb7 := (Bracket.fact (3,6,5) false) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,2,4) true) :: tb8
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
  have hf10 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb12 := (Bracket.fact (5,6,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb13 := (Bracket.fact (6,4,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb14 := (Bracket.fact (6,8,2) false) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb16 := (Bracket.fact (7,8,2) false) :: tb15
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

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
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
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 37, 24], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 0, [8, 40, 25], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [63, 43, 59, 44, 18], ⟨areaIndex (2,5,8), true, (102571/1000000)⟩⟩, ⟨.polynomial 2, [63, 0, 60, 43, 18], ⟨areaIndex (2,1,8), true, (147221/500000)⟩⟩, ⟨.polynomial 3, [46, 0, 45, 44, 12], ⟨areaIndex (2,5,8), true, (12761/100000)⟩⟩, ⟨.polynomial 4, [45, 41, 44, 43, 3], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [61, 37, 59, 38, 18], ⟨areaIndex (3,1,8), true, (85997/500000)⟩⟩, ⟨.polynomial 6, [52, 38, 50, 39, 9], ⟨areaIndex (2,3,4), true, (11851/125000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,4), true, (11851/125000)⟩, ⟨areaIndex (3,1,8), true, (85997/500000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (2,5,8), true, (12761/100000)⟩, ⟨areaIndex (2,1,8), true, (147221/500000)⟩, ⟨areaIndex (2,5,8), true, (102571/1000000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [69, 32, 58, 48, 18], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩, ⟨.polynomial 8, [67, 33, 59, 46, 8], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 9, [50, 56, 33, 69, 5, 58, 15], ⟨areaIndex (0,5,6), true, (2439/20000)⟩⟩, ⟨.polynomial 10, [51, 42, 34, 3, 7, 44, 15], ⟨areaIndex (2,5,8), true, (18163/125000)⟩⟩, ⟨.polynomial 11, [52, 58, 63, 47, 72, 33, 27], ⟨areaIndex (1,6,8), true, (71839/500000)⟩⟩, ⟨.polynomial 12, [72, 2, 7], ⟨areaIndex (0,2,5), true, (326977/1000000)⟩⟩, ⟨.polynomial 13, [64, 4, 38], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 14, [53, 50, 2], ⟨areaIndex (2,1,8), true, (164839/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,8), true, (164839/500000)⟩, ⟨areaIndex (0,5,1), true, (297043/1000000)⟩, ⟨areaIndex (0,2,5), true, (326977/1000000)⟩, ⟨areaIndex (1,6,8), true, (71839/500000)⟩, ⟨areaIndex (2,5,8), true, (18163/125000)⟩, ⟨areaIndex (0,5,6), true, (2439/20000)⟩, ⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (2,5,7), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 16, [45], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [33, 12, 7, 77, 71, 61, 48], ⟨areaIndex (3,6,8), true, (61599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [32, 54, 65, 78, 4, 59, 42], ⟨areaIndex (5,1,6), true, (348969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [33, 55, 66, 79, 70, 11, 40], ⟨areaIndex (5,6,7), true, (50063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [34, 56, 67, 80, 11, 58, 39], ⟨areaIndex (1,6,7), true, (7873/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [32, 46, 12, 72, 37, 36], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [33, 47, 13, 73, 9, 63], ⟨areaIndex (2,5,7), true, (143867/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,7), true, (143867/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (1,6,7), true, (7873/62500)⟩, ⟨areaIndex (5,6,7), true, (50063/500000)⟩, ⟨areaIndex (5,1,6), true, (348969/1000000)⟩, ⟨areaIndex (3,6,8), true, (61599/500000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (297043/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [34, 48, 14, 74, 84, 31], ⟨areaIndex (2,1,7), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [35, 49, 15, 75, 78, 55, 18], ⟨areaIndex (3,7,8), true, (6517/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, true⟩, [33, 6, 64, 20, 32, 26], ⟨areaIndex (5,6,9), false, (6269/10000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [2, 5, 63, 65, 67, 3], ⟨areaIndex (2,5,6), true, (132141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 52, 53, 55, 80, 17, 76], ⟨areaIndex (0,6,7), true, (97677/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 46, 48, 8, 14, 77, 76], ⟨areaIndex (0,1,7), true, (123269/1000000)⟩⟩, ⟨.polynomial 17, [84, 76, 11], ⟨areaIndex (0,3,8), true, (154599/500000)⟩⟩, ⟨.polynomial 18, [81, 1, 55], ⟨areaIndex (0,5,1), true, (309269/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,1), true, (309269/1000000)⟩, ⟨areaIndex (0,3,8), true, (154599/500000)⟩, ⟨areaIndex (0,1,7), true, (123269/1000000)⟩, ⟨areaIndex (0,6,7), true, (97677/1000000)⟩, ⟨areaIndex (2,5,6), true, (132141/1000000)⟩, ⟨areaIndex (5,6,9), false, (6269/10000)⟩, ⟨areaIndex (3,7,8), true, (6517/50000)⟩, ⟨areaIndex (2,1,7), false, (589683/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [70, 68, 10], ⟨areaIndex (2,1,7), true, (9749/31250)⟩⟩, ⟨.polynomial 5, [16, 64, 2, 65, 45], ⟨areaIndex (3,1,8), true, (189263/1000000)⟩⟩, ⟨.polynomial 20, [94, 58, 2, 1, 41], ⟨areaIndex (0,1,7), true, (25051/200000)⟩⟩, ⟨.polynomial 9, [75, 81, 58, 94, 23, 83, 40], ⟨areaIndex (0,5,6), true, (123911/1000000)⟩⟩, ⟨.polynomial 10, [76, 67, 59, 28, 20, 69, 18], ⟨areaIndex (2,5,8), true, (182677/1000000)⟩⟩, ⟨.polynomial 12, [96, 1, 9], ⟨areaIndex (0,2,5), true, (87263/250000)⟩⟩, ⟨.polynomial 13, [88, 3, 62], ⟨areaIndex (0,5,1), true, (62251/200000)⟩⟩, ⟨.polynomial 21, [46, 6, 63], ⟨areaIndex (2,5,7), false, (217181/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,7), false, (217181/500000)⟩, ⟨areaIndex (0,5,1), true, (62251/200000)⟩, ⟨areaIndex (0,2,5), true, (87263/250000)⟩, ⟨areaIndex (2,5,8), true, (182677/1000000)⟩, ⟨areaIndex (0,5,6), true, (123911/1000000)⟩, ⟨areaIndex (0,1,7), true, (25051/200000)⟩, ⟨areaIndex (3,1,8), true, (189263/1000000)⟩, ⟨areaIndex (2,1,7), true, (9749/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (62251/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [18, 77, 12, 100, 10, 84, 15], ⟨areaIndex (3,6,8), true, (135361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [55, 77, 88, 101, 7, 9, 60], ⟨areaIndex (1,6,7), true, (133591/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [53, 67, 8, 93, 5, 83], ⟨areaIndex (2,5,7), true, (146977/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [54, 68, 9, 94, 13, 74, 10], ⟨areaIndex (3,7,8), true, (137029/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [20, 2, 81, 83, 85, 1], ⟨areaIndex (2,5,6), true, (16579/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 70, 71, 73, 98, 10, 94], ⟨areaIndex (0,6,7), true, (48997/500000)⟩⟩, ⟨.polynomial 22, [106, 0, 83], ⟨areaIndex (0,2,7), true, (141997/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,7), true, (141997/500000)⟩, ⟨areaIndex (0,6,7), true, (48997/500000)⟩, ⟨areaIndex (2,5,6), true, (16579/125000)⟩, ⟨areaIndex (3,7,8), true, (137029/1000000)⟩, ⟨areaIndex (2,5,7), true, (146977/1000000)⟩, ⟨areaIndex (1,6,7), true, (133591/1000000)⟩, ⟨areaIndex (3,6,8), true, (135361/1000000)⟩, ⟨areaIndex (0,3,1), true, (62251/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 17, [102, 94, 6], ⟨areaIndex (0,3,8), true, (321361/1000000)⟩⟩, ⟨.polynomial 19, [87, 85, 6], ⟨areaIndex (2,1,7), true, (319591/1000000)⟩⟩, ⟨.polynomial 23, [106, 81, 1, 83, 62], ⟨areaIndex (3,5,8), true, (47157/500000)⟩⟩, ⟨.polynomial 5, [10, 82, 2, 83, 63], ⟨areaIndex (3,1,8), true, (49247/250000)⟩⟩, ⟨.polynomial 8, [4, 76, 102, 2, 12], ⟨areaIndex (0,1,7), true, (129231/1000000)⟩⟩, ⟨.polynomial 24, [93, 4, 76, 115, 16, 12, 64], ⟨areaIndex (2,1,8), true, (87231/250000)⟩⟩, ⟨.polynomial 9, [94, 100, 77, 113, 17, 102, 59], ⟨areaIndex (0,5,6), true, (32013/250000)⟩⟩, ⟨.polynomial 10, [95, 86, 78, 47, 1, 88, 37], ⟨areaIndex (2,5,8), true, (92987/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,8), true, (92987/500000)⟩, ⟨areaIndex (0,5,6), true, (32013/250000)⟩, ⟨areaIndex (2,1,8), true, (87231/250000)⟩, ⟨areaIndex (0,1,7), true, (129231/1000000)⟩, ⟨areaIndex (3,1,8), true, (49247/250000)⟩, ⟨areaIndex (3,5,8), true, (47157/500000)⟩, ⟨areaIndex (2,1,7), true, (319591/1000000)⟩, ⟨areaIndex (0,3,8), true, (321361/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 12, [115, 1, 10], ⟨areaIndex (0,2,5), true, (88421/250000)⟩⟩, ⟨.polynomial 13, [107, 4, 81], ⟨areaIndex (0,5,1), true, (315231/1000000)⟩⟩, ⟨.polynomial 21, [65, 8, 82], ⟨areaIndex (2,5,7), false, (426739/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (315231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [37, 96, 13, 119, 11, 103, 15], ⟨areaIndex (3,6,8), true, (138511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 96, 107, 120, 8, 11, 79], ⟨areaIndex (1,6,7), true, (27093/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [72, 86, 9, 112, 5, 102], ⟨areaIndex (2,5,7), true, (14763/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [73, 87, 10, 113, 14, 12, 11], ⟨areaIndex (3,7,8), true, (5631/40000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,7,8), true, (5631/40000)⟩, ⟨areaIndex (2,5,7), true, (14763/100000)⟩, ⟨areaIndex (1,6,7), true, (27093/200000)⟩, ⟨areaIndex (3,6,8), true, (138511/1000000)⟩, ⟨areaIndex (0,3,1), true, (315231/1000000)⟩, ⟨areaIndex (2,5,7), false, (426739/1000000)⟩, ⟨areaIndex (0,5,1), true, (315231/1000000)⟩, ⟨areaIndex (0,2,5), true, (88421/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [39, 2, 100, 102, 104, 1], ⟨areaIndex (2,5,6), true, (26547/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [66, 89, 90, 92, 117, 10, 113], ⟨areaIndex (0,6,7), true, (98663/1000000)⟩⟩, ⟨.polynomial 22, [125, 0, 102], ⟨areaIndex (0,2,7), true, (284663/1000000)⟩⟩, ⟨.polynomial 17, [121, 113, 6], ⟨areaIndex (0,3,8), true, (324511/1000000)⟩⟩, ⟨.polynomial 19, [106, 104, 6], ⟨areaIndex (2,1,7), true, (64293/200000)⟩⟩, ⟨.polynomial 23, [125, 100, 1, 102, 81], ⟨areaIndex (3,5,8), true, (94777/1000000)⟩⟩, ⟨.polynomial 5, [10, 101, 2, 102, 82], ⟨areaIndex (3,1,8), true, (199021/1000000)⟩⟩, ⟨.polynomial 8, [4, 95, 121, 2, 12], ⟨areaIndex (0,1,7), true, (66047/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,7), true, (66047/500000)⟩, ⟨areaIndex (3,1,8), true, (199021/1000000)⟩, ⟨areaIndex (3,5,8), true, (94777/1000000)⟩, ⟨areaIndex (2,1,7), true, (64293/200000)⟩, ⟨areaIndex (0,3,8), true, (324511/1000000)⟩, ⟨areaIndex (0,2,7), true, (284663/1000000)⟩, ⟨areaIndex (0,6,7), true, (98663/1000000)⟩, ⟨areaIndex (2,5,6), true, (26547/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [112, 4, 95, 134, 16, 12, 83], ⟨areaIndex (2,1,8), true, (353433/1000000)⟩⟩, ⟨.polynomial 9, [113, 119, 96, 132, 17, 121, 78], ⟨areaIndex (0,5,6), true, (128417/1000000)⟩⟩, ⟨.polynomial 10, [114, 105, 97, 66, 1, 107, 56], ⟨areaIndex (2,5,8), true, (93373/500000)⟩⟩, ⟨.polynomial 12, [134, 1, 10], ⟨areaIndex (0,2,5), true, (44269/125000)⟩⟩, ⟨.polynomial 13, [126, 4, 100], ⟨areaIndex (0,5,1), true, (159047/500000)⟩⟩, ⟨.polynomial 21, [84, 8, 101], ⟨areaIndex (2,5,7), false, (84973/200000)⟩⟩, ⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (159047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [56, 115, 13, 138, 11, 122, 15], ⟨areaIndex (3,6,8), true, (139663/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,8), true, (139663/1000000)⟩, ⟨areaIndex (0,3,1), true, (159047/500000)⟩, ⟨areaIndex (2,5,7), false, (84973/200000)⟩, ⟨areaIndex (0,5,1), true, (159047/500000)⟩, ⟨areaIndex (0,2,5), true, (44269/125000)⟩, ⟨areaIndex (2,5,8), true, (93373/500000)⟩, ⟨areaIndex (0,5,6), true, (128417/1000000)⟩, ⟨areaIndex (2,1,8), true, (353433/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [93, 115, 126, 139, 8, 11, 98], ⟨areaIndex (1,6,7), true, (136231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [91, 105, 9, 131, 5, 121], ⟨areaIndex (2,5,7), true, (9231/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [92, 106, 10, 132, 14, 12, 11], ⟨areaIndex (3,7,8), true, (70919/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [58, 2, 119, 121, 123, 1], ⟨areaIndex (2,5,6), true, (26549/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [85, 108, 109, 111, 136, 10, 132], ⟨areaIndex (0,6,7), true, (49361/500000)⟩⟩, ⟨.polynomial 22, [144, 0, 121], ⟨areaIndex (0,2,7), true, (142361/500000)⟩⟩, ⟨.polynomial 17, [140, 132, 6], ⟨areaIndex (0,3,8), true, (325663/1000000)⟩⟩, ⟨.polynomial 19, [125, 123, 6], ⟨areaIndex (2,1,7), true, (322231/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,7), true, (322231/1000000)⟩, ⟨areaIndex (0,3,8), true, (325663/1000000)⟩, ⟨areaIndex (0,2,7), true, (142361/500000)⟩, ⟨areaIndex (0,6,7), true, (49361/500000)⟩, ⟨areaIndex (2,5,6), true, (26549/200000)⟩, ⟨areaIndex (3,7,8), true, (70919/500000)⟩, ⟨areaIndex (2,5,7), true, (9231/62500)⟩, ⟨areaIndex (1,6,7), true, (136231/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [144, 119, 1, 121, 100], ⟨areaIndex (3,5,8), true, (94947/1000000)⟩⟩, ⟨.polynomial 5, [10, 120, 2, 121, 101], ⟨areaIndex (3,1,8), true, (199921/1000000)⟩⟩, ⟨.polynomial 8, [4, 114, 140, 2, 12], ⟨areaIndex (0,1,7), true, (132857/1000000)⟩⟩, ⟨.polynomial 24, [131, 4, 114, 153, 16, 12, 102], ⟨areaIndex (2,1,8), true, (355233/1000000)⟩⟩, ⟨.polynomial 9, [132, 138, 115, 151, 17, 140, 97], ⟨areaIndex (0,5,6), true, (128503/1000000)⟩⟩, ⟨.polynomial 10, [133, 124, 116, 85, 1, 126, 75], ⟨areaIndex (2,5,8), true, (37411/200000)⟩⟩, ⟨.polynomial 12, [153, 1, 10], ⟨areaIndex (0,2,5), true, (44281/125000)⟩⟩, ⟨.polynomial 13, [145, 4, 119], ⟨areaIndex (0,5,1), true, (318857/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,1), true, (318857/1000000)⟩, ⟨areaIndex (0,2,5), true, (44281/125000)⟩, ⟨areaIndex (2,5,8), true, (37411/200000)⟩, ⟨areaIndex (0,5,6), true, (128503/1000000)⟩, ⟨areaIndex (2,1,8), true, (355233/1000000)⟩, ⟨areaIndex (0,1,7), true, (132857/1000000)⟩, ⟨areaIndex (3,1,8), true, (199921/1000000)⟩, ⟨areaIndex (3,5,8), true, (94947/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [103, 8, 120], ⟨areaIndex (2,5,7), false, (424099/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (318857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [75, 134, 13, 157, 11, 141, 15], ⟨areaIndex (3,6,8), true, (140033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [112, 134, 145, 158, 8, 11, 117], ⟨areaIndex (1,6,7), true, (68239/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [110, 124, 9, 150, 5, 140], ⟨areaIndex (2,5,7), true, (14771/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [111, 125, 10, 151, 14, 12, 11], ⟨areaIndex (3,7,8), true, (142249/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [77, 2, 138, 140, 142, 1], ⟨areaIndex (2,5,6), true, (132747/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [104, 127, 128, 130, 155, 10, 151], ⟨areaIndex (0,6,7), true, (6171/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,7), true, (6171/62500)⟩, ⟨areaIndex (2,5,6), true, (132747/1000000)⟩, ⟨areaIndex (3,7,8), true, (142249/1000000)⟩, ⟨areaIndex (2,5,7), true, (14771/100000)⟩, ⟨areaIndex (1,6,7), true, (68239/500000)⟩, ⟨areaIndex (3,6,8), true, (140033/1000000)⟩, ⟨areaIndex (0,3,1), true, (318857/1000000)⟩, ⟨areaIndex (2,5,7), false, (424099/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [163, 0, 140], ⟨areaIndex (0,2,7), true, (4449/15625)⟩⟩, ⟨.polynomial 17, [159, 151, 6], ⟨areaIndex (0,3,8), true, (326033/1000000)⟩⟩, ⟨.polynomial 19, [144, 142, 6], ⟨areaIndex (2,1,7), true, (161239/500000)⟩⟩, ⟨.polynomial 23, [163, 138, 1, 140, 119], ⟨areaIndex (3,5,8), true, (95001/1000000)⟩⟩, ⟨.polynomial 5, [10, 139, 2, 140, 120], ⟨areaIndex (3,1,8), true, (200193/1000000)⟩⟩, ⟨.polynomial 8, [4, 133, 159, 2, 12], ⟨areaIndex (0,1,7), true, (66577/500000)⟩⟩, ⟨.polynomial 24, [150, 4, 133, 172, 16, 12, 121], ⟨areaIndex (2,1,8), true, (355801/1000000)⟩⟩, ⟨.polynomial 9, [151, 157, 134, 170, 17, 159, 116], ⟨areaIndex (0,5,6), true, (128537/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,6), true, (128537/1000000)⟩, ⟨areaIndex (2,1,8), true, (355801/1000000)⟩, ⟨areaIndex (0,1,7), true, (66577/500000)⟩, ⟨areaIndex (3,1,8), true, (200193/1000000)⟩, ⟨areaIndex (3,5,8), true, (95001/1000000)⟩, ⟨areaIndex (2,1,7), true, (161239/500000)⟩, ⟨areaIndex (0,3,8), true, (326033/1000000)⟩, ⟨areaIndex (0,2,7), true, (4449/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [152, 143, 135, 104, 1, 145, 94], ⟨areaIndex (2,5,8), true, (11697/62500)⟩⟩, ⟨.polynomial 12, [172, 1, 10], ⟨areaIndex (0,2,5), true, (88571/250000)⟩⟩, ⟨.polynomial 13, [164, 4, 138], ⟨areaIndex (0,5,1), true, (159577/500000)⟩⟩, ⟨.polynomial 21, [122, 8, 139], ⟨areaIndex (2,5,7), false, (105963/250000)⟩⟩, ⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (159577/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [94, 153, 13, 176, 11, 160, 15], ⟨areaIndex (3,6,8), true, (35041/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [131, 153, 164, 177, 8, 11, 136], ⟨areaIndex (1,6,7), true, (27313/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [129, 143, 9, 169, 5, 159], ⟨areaIndex (2,5,7), true, (29543/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,7), true, (29543/200000)⟩, ⟨areaIndex (1,6,7), true, (27313/200000)⟩, ⟨areaIndex (3,6,8), true, (35041/250000)⟩, ⟨areaIndex (0,3,1), true, (159577/500000)⟩, ⟨areaIndex (2,5,7), false, (105963/250000)⟩, ⟨areaIndex (0,5,1), true, (159577/500000)⟩, ⟨areaIndex (0,2,5), true, (88571/250000)⟩, ⟨areaIndex (2,5,8), true, (11697/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [130, 144, 10, 170, 14, 12, 11], ⟨areaIndex (3,7,8), true, (71189/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [96, 2, 157, 159, 161, 1], ⟨areaIndex (2,5,6), true, (33187/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [123, 146, 147, 149, 174, 10, 170], ⟨areaIndex (0,6,7), true, (98741/1000000)⟩⟩, ⟨.polynomial 22, [182, 0, 159], ⟨areaIndex (0,2,7), true, (284741/1000000)⟩⟩, ⟨.polynomial 17, [178, 170, 6], ⟨areaIndex (0,3,8), true, (81541/250000)⟩⟩, ⟨.polynomial 25, [132, 3, 163], ⟨areaIndex (5,1,6), false, (306791/500000)⟩⟩, ⟨.polynomial 19, [164, 162, 7], ⟨areaIndex (2,1,7), true, (64513/200000)⟩⟩, ⟨.polynomial 23, [183, 158, 2, 160, 139], ⟨areaIndex (3,5,8), true, (95021/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,8), true, (95021/1000000)⟩, ⟨areaIndex (2,1,7), true, (64513/200000)⟩, ⟨areaIndex (5,1,6), false, (306791/500000)⟩, ⟨areaIndex (0,3,8), true, (81541/250000)⟩, ⟨areaIndex (0,2,7), true, (284741/1000000)⟩, ⟨areaIndex (0,6,7), true, (98741/1000000)⟩, ⟨areaIndex (2,5,6), true, (33187/250000)⟩, ⟨areaIndex (3,7,8), true, (71189/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [11, 159, 3, 160, 140], ⟨areaIndex (3,1,8), true, (50073/250000)⟩⟩, ⟨.polynomial 8, [5, 153, 179, 2, 13], ⟨areaIndex (0,1,7), true, (33313/250000)⟩⟩, ⟨.polynomial 24, [170, 5, 153, 192, 17, 13, 141], ⟨areaIndex (2,1,8), true, (356003/1000000)⟩⟩, ⟨.polynomial 9, [171, 177, 154, 190, 18, 179, 136], ⟨areaIndex (0,5,6), true, (128547/1000000)⟩⟩, ⟨.polynomial 10, [172, 163, 155, 124, 1, 165, 114], ⟨areaIndex (2,5,8), true, (187187/1000000)⟩⟩, ⟨.polynomial 13, [183, 3, 157], ⟨areaIndex (0,5,1), true, (79813/250000)⟩⟩, ⟨.polynomial 21, [141, 7, 158], ⟨areaIndex (2,5,7), false, (84753/200000)⟩⟩, ⟨.polynomial 15, [1], ⟨areaIndex (0,3,1), true, (79813/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,1), true, (79813/250000)⟩, ⟨areaIndex (2,5,7), false, (84753/200000)⟩, ⟨areaIndex (0,5,1), true, (79813/250000)⟩, ⟨areaIndex (2,5,8), true, (187187/1000000)⟩, ⟨areaIndex (0,5,6), true, (128547/1000000)⟩, ⟨areaIndex (2,1,8), true, (356003/1000000)⟩, ⟨areaIndex (0,1,7), true, (33313/250000)⟩, ⟨areaIndex (3,1,8), true, (50073/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [113, 172, 13, 195, 11, 179, 15], ⟨areaIndex (3,6,8), true, (140207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [150, 172, 183, 196, 187, 17, 157], ⟨areaIndex (5,6,7), true, (1273/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [151, 173, 184, 197, 8, 11, 156], ⟨areaIndex (1,6,7), true, (27319/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [149, 163, 9, 189, 14, 11, 10], ⟨areaIndex (3,7,8), true, (5697/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [141, 164, 165, 167, 192, 8, 188], ⟨areaIndex (0,6,7), true, (98743/1000000)⟩⟩, ⟨.polynomial 22, [200, 0, 177], ⟨areaIndex (0,2,7), true, (284743/1000000)⟩⟩, ⟨.polynomial 17, [196, 188, 5], ⟨areaIndex (0,3,8), true, (326207/1000000)⟩⟩, ⟨.polynomial 19, [181, 179, 4], ⟨areaIndex (2,1,7), true, (64519/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,1,7), true, (64519/200000)⟩, ⟨areaIndex (0,3,8), true, (326207/1000000)⟩, ⟨areaIndex (0,2,7), true, (284743/1000000)⟩, ⟨areaIndex (0,6,7), true, (98743/1000000)⟩, ⟨areaIndex (3,7,8), true, (5697/40000)⟩, ⟨areaIndex (1,6,7), true, (27319/200000)⟩, ⟨areaIndex (5,6,7), true, (1273/12500)⟩, ⟨areaIndex (3,6,8), true, (140207/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [6, 163, 161], ⟨areaIndex (5,6,9), true, (1799/6250)⟩⟩, ⟨.polynomial 23, [201, 176, 2, 178, 157], ⟨areaIndex (3,5,8), true, (95027/1000000)⟩⟩, ⟨.polynomial 5, [10, 177, 3, 178, 158], ⟨areaIndex (3,1,8), true, (50081/250000)⟩⟩, ⟨.polynomial 8, [5, 171, 197, 3, 12], ⟨areaIndex (0,1,7), true, (133287/1000000)⟩⟩, ⟨.polynomial 24, [188, 5, 171, 210, 15, 12, 159], ⟨areaIndex (2,1,8), true, (356071/1000000)⟩⟩, ⟨.polynomial 9, [189, 195, 172, 208, 16, 197, 154], ⟨areaIndex (0,5,6), true, (128551/1000000)⟩⟩, ⟨.polynomial 10, [190, 181, 173, 142, 1, 183, 132], ⟨areaIndex (2,5,8), true, (93599/500000)⟩⟩, ⟨.polynomial 12, [210, 1, 29], ⟨areaIndex (0,2,5), true, (354299/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,2,5), true, (354299/1000000)⟩, ⟨areaIndex (2,5,8), true, (93599/500000)⟩, ⟨areaIndex (0,5,6), true, (128551/1000000)⟩, ⟨areaIndex (2,1,8), true, (356071/1000000)⟩, ⟨areaIndex (0,1,7), true, (133287/1000000)⟩, ⟨areaIndex (3,1,8), true, (50081/250000)⟩, ⟨areaIndex (3,5,8), true, (95027/1000000)⟩, ⟨areaIndex (5,6,9), true, (1799/6250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [159, 8, 176], ⟨areaIndex (2,5,7), false, (84747/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [130, 189, 12, 212, 10, 196, 13], ⟨areaIndex (3,6,8), true, (70111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [167, 189, 200, 213, 6, 10, 172], ⟨areaIndex (1,6,7), true, (68303/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [165, 179, 7, 205, 3, 195], ⟨areaIndex (2,5,7), true, (147717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [166, 180, 8, 206, 13, 10, 9], ⟨areaIndex (3,7,8), true, (3561/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [158, 181, 182, 184, 209, 7, 205], ⟨areaIndex (0,6,7), true, (12343/125000)⟩⟩, ⟨.polynomial 22, [217, 0, 194], ⟨areaIndex (0,2,7), true, (35593/125000)⟩⟩, ⟨.polynomial 17, [213, 205, 5], ⟨areaIndex (0,3,8), true, (163111/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,8), true, (163111/500000)⟩, ⟨areaIndex (0,2,7), true, (35593/125000)⟩, ⟨areaIndex (0,6,7), true, (12343/125000)⟩, ⟨areaIndex (3,7,8), true, (3561/25000)⟩, ⟨areaIndex (2,5,7), true, (147717/1000000)⟩, ⟨areaIndex (1,6,7), true, (68303/500000)⟩, ⟨areaIndex (3,6,8), true, (70111/500000)⟩, ⟨areaIndex (2,5,7), false, (84747/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [4, 194, 179], ⟨areaIndex (2,5,9), true, (333717/1000000)⟩⟩, ⟨.polynomial 19, [199, 197, 6], ⟨areaIndex (2,1,7), true, (161303/500000)⟩⟩, ⟨.polynomial 28, [207, 11, 205, 202, 167], ⟨areaIndex (2,3,5), true, (139123/1000000)⟩⟩, ⟨.polynomial 8, [4, 187, 213, 1, 10], ⟨areaIndex (0,1,7), true, (133299/1000000)⟩⟩, ⟨.polynomial 13, [214, 0, 188], ⟨areaIndex (0,5,1), true, (319299/1000000)⟩⟩, ⟨.polynomial 21, [172, 3, 189], ⟨areaIndex (2,5,7), false, (105931/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [143, 202, 8, 225, 6, 209, 9], ⟨areaIndex (3,6,8), true, (140227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [180, 202, 213, 226, 2, 207, 190], ⟨areaIndex (5,1,6), true, (70513/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,1,6), true, (70513/200000)⟩, ⟨areaIndex (3,6,8), true, (140227/1000000)⟩, ⟨areaIndex (2,5,7), false, (105931/250000)⟩, ⟨areaIndex (0,5,1), true, (319299/1000000)⟩, ⟨areaIndex (0,1,7), true, (133299/1000000)⟩, ⟨areaIndex (2,3,5), true, (139123/1000000)⟩, ⟨areaIndex (2,1,7), true, (161303/500000)⟩, ⟨areaIndex (2,5,9), true, (333717/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [181, 203, 214, 227, 4, 6, 186], ⟨areaIndex (1,6,7), true, (13661/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [43, 0, 31, 193, 6, 214, 213], ⟨areaIndex (2,3,7), true, (6707/50000)⟩⟩, ⟨.polynomial 17, [224, 216, 3], ⟨areaIndex (0,3,8), true, (326227/1000000)⟩⟩, ⟨.polynomial 19, [209, 207, 2], ⟨areaIndex (2,1,7), true, (32261/100000)⟩⟩, ⟨.polynomial 29, [228, 200, 7, 205, 175], ⟨areaIndex (0,4,5), true, (18009/100000)⟩⟩, ⟨.polynomial 8, [14, 197, 223, 1, 7], ⟨areaIndex (0,1,7), true, (133303/1000000)⟩⟩, ⟨.polynomial 13, [224, 0, 198], ⟨areaIndex (0,5,1), true, (319303/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨areaIndex (0,3,1), true, (319303/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,1), true, (319303/1000000)⟩, ⟨areaIndex (0,5,1), true, (319303/1000000)⟩, ⟨areaIndex (0,1,7), true, (133303/1000000)⟩, ⟨areaIndex (0,4,5), true, (18009/100000)⟩, ⟨areaIndex (2,1,7), true, (32261/100000)⟩, ⟨areaIndex (0,3,8), true, (326227/1000000)⟩, ⟨areaIndex (2,3,7), true, (6707/50000)⟩, ⟨areaIndex (1,6,7), true, (13661/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,5, true⟩, [183, 200, 4, 20, 185, 179], ⟨areaIndex (3,5,7), false, (105183/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,7), false, (105183/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-319303/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-333717/1000000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-1799/6250),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-33187/250000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-6707/50000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-133303/1000000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-147717/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-70513/200000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-32261/100000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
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
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (32684089/25000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-9768107/12500000),[2]), ((9768107/12500000),[1]), ((32684089/25000000),[2, 9]), ((-32684089/25000000),[1, 9])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (106936281/100000000)
end CoordinateRelation31
def factor31 : Polynomial := [((220/251),[2, 11]), ((4841006531/25100000000),[0, 2]), ((-4841006531/25100000000),[0, 10]), ((-106936281/100000000),[4, 11]), ((106936281/100000000),[10]), ((-106936281/100000000),[2])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (323761/250000)
end CoordinateRelation32
def factor32 : Polynomial := [((220/251),[2, 11]), ((-26264011/62750000),[5, 10]), ((26264011/62750000),[2, 5]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-326227/1000000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor38 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor39 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[5]),(-1,[3])]
def factor45 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation46
def factor46 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation47
def factor47 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (319303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((319303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (333717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((333717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (1799/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((1799/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (33187/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((33187/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (6707/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((6707/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (133303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((133303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (147717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((147717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (70513/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((70513/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨areaIndex (2,1,7), true, (32261/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((32261/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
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
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (667/1250) (3049/10000) (32684089/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (667/1250) (35593/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (35593/125000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (105183/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((105183/200000):ℚ):ℝ) at hU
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
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (4243/10000) (106936281/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (4243/10000) (18009/100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,0), true, (18009/100000)⟩) (by decide +kernel))) (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,3,8), true, (326227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((326227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation47.terms (by simpa [CoordinateRelation47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation47.terms) hs (by decide +kernel) hr
    unfold factor47
    norm_num [CoordinateRelation47.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((6733/50000),(84427/200000)), ((3989/31250),(49947/100000)), ((90567/125000),(807211/1000000)), ((621221/1000000),(383/500)), ((90567/125000),(807211/1000000)), ((621221/1000000),(167159/200000)), ((182547/1000000),(55013/125000)), ((175451/1000000),(17769/50000)), ((4491/12500),(57433/100000)), ((349177/500000),(851881/1000000)), ((934199/1000000),1), ((283609/1000000),(107097/250000)), ((3989/31250),(119553/250000)), ((194313/250000),1)]

def box0 : Box := [((31/251),(512199/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((487801/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(271389/500000)), ((22613/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(512199/1000000)⟩, ⟨0,5,true,(487801/1000000)⟩, ⟨1,4,true,(441819/1000000)⟩, ⟨1,12,false,(558181/1000000)⟩, ⟨1,13,true,(22613/40000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,12,false,(271389/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(512199/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(407403/500000)), ((356569/500000),(220/251)), ((487801/1000000),(220/251)), ((31/251),(622067/1000000)), ((31/251),(617737/1000000)), ((31/251),(220/251)), ((178143/1000000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(271389/500000)), ((666079/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(356569/500000)⟩, ⟨5,10,true,(39161/62500)⟩, ⟨6,3,false,(407403/500000)⟩, ⟨7,13,true,(666079/1000000)⟩, ⟨8,7,false,(617737/1000000)⟩, ⟨9,6,false,(161721/250000)⟩, ⟨10,6,false,(622067/1000000)⟩, ⟨11,9,true,(178143/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(512199/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(407403/500000)), ((356569/500000),(220/251)), ((487801/1000000),(220/251)), ((32997/200000),(622067/1000000)), ((31/251),(114657/250000)), ((108291/500000),(161721/250000)), ((5371/10000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(271389/500000)), ((666079/1000000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(22129/125000)⟩, ⟨13,8,false,(86183/125000)⟩, ⟨14,7,false,(112381/200000)⟩, ⟨15,9,true,(5371/10000)⟩, ⟨16,7,false,(114657/250000)⟩, ⟨17,6,true,(32997/200000)⟩, ⟨18,8,true,(108291/500000)⟩, ⟨19,8,false,(161721/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(512199/1000000)), ((123809/1000000),(558181/1000000)), ((356569/500000),(865471/1000000)), ((447703/1000000),(407403/500000)), ((356569/500000),(865471/1000000)), ((487801/1000000),(437329/500000)), ((32997/200000),(622067/1000000)), ((31/251),(114657/250000)), ((108291/500000),(161721/250000)), ((5371/10000),(220/251)), ((39161/62500),1), ((31/251),(490609/1000000)), ((123809/1000000),(271389/500000)), ((666079/1000000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(356569/500000)⟩, ⟨21,2,false,(865471/1000000)⟩, ⟨21,3,true,(447703/1000000)⟩, ⟨21,11,false,(490609/1000000)⟩, ⟨22,4,false,(865471/1000000)⟩, ⟨23,5,false,(437329/500000)⟩, ⟨24,12,true,(123809/1000000)⟩, ⟨25,1,true,(123809/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62697/500000),(463277/1000000)), ((123809/1000000),(10869/20000)), ((356569/500000),(865471/1000000)), ((447703/1000000),(407403/500000)), ((356569/500000),(865471/1000000)), ((26823/50000),(437329/500000)), ((32997/200000),(622067/1000000)), ((31/251),(114657/250000)), ((306307/1000000),(161721/250000)), ((18679/31250),(220/251)), ((373787/500000),1), ((31/251),(490609/1000000)), ((123809/1000000),(271389/500000)), ((666079/1000000),1)]
def cutGroup4 : List Cut := [⟨26,1,false,(10869/20000)⟩, ⟨27,5,true,(26823/50000)⟩, ⟨28,0,false,(463277/1000000)⟩, ⟨29,8,true,(306307/1000000)⟩, ⟨30,9,true,(18679/31250)⟩, ⟨31,10,true,(145877/200000)⟩, ⟨32,10,true,(373787/500000)⟩, ⟨33,0,true,(62697/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62697/500000),(463277/1000000)), ((124121/1000000),(10869/20000)), ((356569/500000),(828953/1000000)), ((119059/200000),(407403/500000)), ((357787/500000),(865471/1000000)), ((26823/50000),(437329/500000)), ((32997/200000),(622067/1000000)), ((31/251),(114657/250000)), ((306307/1000000),(161721/250000)), ((18679/31250),(220/251)), ((461359/500000),1), ((135549/500000),(490609/1000000)), ((124121/1000000),(265877/500000)), ((666079/1000000),1)]
def cutGroup5 : List Cut := [⟨34,1,true,(124121/1000000)⟩, ⟨35,11,true,(135549/500000)⟩, ⟨36,12,true,(124121/1000000)⟩, ⟨3,12,false,(265877/500000)⟩, ⟨4,4,true,(357787/500000)⟩, ⟨5,2,false,(828953/1000000)⟩, ⟨5,3,true,(119059/200000)⟩, ⟨5,10,true,(461359/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62697/500000),(463277/1000000)), ((124121/1000000),(10869/20000)), ((356569/500000),(828953/1000000)), ((119059/200000),(794351/1000000)), ((357787/500000),(852757/1000000)), ((26823/50000),(174473/200000)), ((32997/200000),(596967/1000000)), ((65973/500000),(114657/250000)), ((306307/1000000),(161721/250000)), ((18679/31250),(220/251)), ((461359/500000),1), ((135549/500000),(490609/1000000)), ((124121/1000000),(104233/200000)), ((712987/1000000),1)]
def cutGroup6 : List Cut := [⟨37,3,false,(24851/31250)⟩, ⟨38,4,false,(852757/1000000)⟩, ⟨6,3,false,(794351/1000000)⟩, ⟨7,5,false,(174473/200000)⟩, ⟨7,13,true,(712987/1000000)⟩, ⟨39,7,true,(65973/500000)⟩, ⟨8,12,false,(104233/200000)⟩, ⟨9,6,false,(596967/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62697/500000),(463277/1000000)), ((124121/1000000),(10869/20000)), ((356569/500000),(828953/1000000)), ((119059/200000),(794351/1000000)), ((357787/500000),(852757/1000000)), ((26823/50000),(174473/200000)), ((22017/125000),(490479/1000000)), ((163389/1000000),(383683/1000000)), ((306307/1000000),(161721/250000)), ((647481/1000000),(860129/1000000)), ((461359/500000),1), ((135549/500000),(490609/1000000)), ((124121/1000000),(104233/200000)), ((712987/1000000),1)]
def cutGroup7 : List Cut := [⟨10,6,false,(552559/1000000)⟩, ⟨40,9,false,(174473/200000)⟩, ⟨41,9,false,(860129/1000000)⟩, ⟨42,6,false,(490479/1000000)⟩, ⟨15,9,true,(647481/1000000)⟩, ⟨43,7,true,(163389/1000000)⟩, ⟨16,7,false,(383683/1000000)⟩, ⟨17,6,true,(22017/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((65973/500000),(463277/1000000)), ((124121/1000000),(10869/20000)), ((357787/500000),(411133/500000)), ((74759/125000),(794351/1000000)), ((357787/500000),(828953/1000000)), ((119059/200000),(174473/200000)), ((22017/125000),(490479/1000000)), ((163389/1000000),(383683/1000000)), ((306307/1000000),(610047/1000000)), ((647481/1000000),(860129/1000000)), ((461359/500000),1), ((135549/500000),(467377/1000000)), ((124121/1000000),(104233/200000)), ((712987/1000000),1)]
def cutGroup8 : List Cut := [⟨19,8,false,(610047/1000000)⟩, ⟨44,5,true,(119059/200000)⟩, ⟨20,2,true,(357787/500000)⟩, ⟨20,4,false,(828953/1000000)⟩, ⟨45,0,true,(65973/500000)⟩, ⟨21,2,false,(411133/500000)⟩, ⟨21,3,true,(74759/125000)⟩, ⟨21,11,false,(467377/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((65973/500000),(216723/500000)), ((126557/1000000),(265847/500000)), ((357787/500000),(411133/500000)), ((74759/125000),(794351/1000000)), ((357787/500000),(411133/500000)), ((119059/200000),(864321/1000000)), ((22017/125000),(490479/1000000)), ((163389/1000000),(383683/1000000)), ((68341/200000),(610047/1000000)), ((647481/1000000),(860129/1000000)), ((461359/500000),1), ((135549/500000),(467377/1000000)), ((126557/1000000),(104233/200000)), ((712987/1000000),1)]
def cutGroup9 : List Cut := [⟨22,4,false,(411133/500000)⟩, ⟨23,5,false,(86679/100000)⟩, ⟨24,12,true,(126557/1000000)⟩, ⟨25,1,true,(126557/1000000)⟩, ⟨26,1,false,(265847/500000)⟩, ⟨28,0,false,(216723/500000)⟩, ⟨29,8,true,(68341/200000)⟩, ⟨46,5,false,(864321/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((33419/250000),(216723/500000)), ((31821/250000),(49947/100000)), ((357787/500000),(411133/500000)), ((74759/125000),(794351/1000000)), ((357787/500000),(411133/500000)), ((74759/125000),(864321/1000000)), ((22017/125000),(490479/1000000)), ((163389/1000000),(383683/1000000)), ((68341/200000),(610047/1000000)), ((647481/1000000),(860129/1000000)), ((461359/500000),1), ((283609/1000000),(467377/1000000)), ((31821/250000),(62527/125000)), ((71423/100000),1)]
def cutGroup10 : List Cut := [⟨46,13,true,(71423/100000)⟩, ⟨47,5,true,(74759/125000)⟩, ⟨33,0,true,(33419/250000)⟩, ⟨34,1,true,(31821/250000)⟩, ⟨35,11,true,(283609/1000000)⟩, ⟨1,12,false,(62527/125000)⟩, ⟨36,12,true,(31821/250000)⟩, ⟨2,1,false,(49947/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((33419/250000),(216723/500000)), ((31821/250000),(49947/100000)), ((357787/500000),(102239/125000)), ((610583/1000000),(383/500)), ((90567/125000),(411133/500000)), ((7533/12500),(864321/1000000)), ((22017/125000),(490479/1000000)), ((163389/1000000),(383683/1000000)), ((68341/200000),(610047/1000000)), ((647481/1000000),(860129/1000000)), ((934199/1000000),1), ((283609/1000000),(467377/1000000)), ((31821/250000),(488549/1000000)), ((71423/100000),1)]
def cutGroup11 : List Cut := [⟨3,12,false,(488549/1000000)⟩, ⟨4,4,true,(90567/125000)⟩, ⟨4,5,true,(7533/12500)⟩, ⟨5,2,false,(102239/125000)⟩, ⟨5,3,true,(610583/1000000)⟩, ⟨5,10,true,(934199/1000000)⟩, ⟨37,3,false,(384023/500000)⟩, ⟨6,3,false,(383/500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((33419/250000),(216723/500000)), ((31821/250000),(49947/100000)), ((357787/500000),(102239/125000)), ((610583/1000000),(383/500)), ((90567/125000),(411133/500000)), ((7533/12500),(864321/1000000)), ((182547/1000000),(55013/125000)), ((175451/1000000),(17769/50000)), ((68341/200000),(610047/1000000)), ((349177/500000),(851881/1000000)), ((934199/1000000),1), ((283609/1000000),(467377/1000000)), ((31821/250000),(119553/250000)), ((194313/250000),1)]
def cutGroup12 : List Cut := [⟨7,13,true,(194313/250000)⟩, ⟨8,12,false,(119553/250000)⟩, ⟨41,9,false,(851881/1000000)⟩, ⟨42,6,false,(55013/125000)⟩, ⟨15,9,true,(349177/500000)⟩, ⟨43,7,true,(175451/1000000)⟩, ⟨16,7,false,(17769/50000)⟩, ⟨17,6,true,(182547/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((6733/50000),(216723/500000)), ((31821/250000),(49947/100000)), ((90567/125000),(807211/1000000)), ((621221/1000000),(383/500)), ((90567/125000),(102239/125000)), ((610583/1000000),(864321/1000000)), ((182547/1000000),(55013/125000)), ((175451/1000000),(17769/50000)), ((68341/200000),(57433/100000)), ((349177/500000),(851881/1000000)), ((934199/1000000),1), ((283609/1000000),(107097/250000)), ((31821/250000),(119553/250000)), ((194313/250000),1)]
def cutGroup13 : List Cut := [⟨19,8,false,(57433/100000)⟩, ⟨44,5,true,(610583/1000000)⟩, ⟨20,2,true,(90567/125000)⟩, ⟨20,4,false,(102239/125000)⟩, ⟨45,0,true,(6733/50000)⟩, ⟨21,2,false,(807211/1000000)⟩, ⟨21,3,true,(621221/1000000)⟩, ⟨21,11,false,(107097/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨22,4,false,(807211/1000000)⟩, ⟨23,5,false,(863221/1000000)⟩, ⟨24,12,true,(3989/31250)⟩, ⟨25,1,true,(3989/31250)⟩, ⟨28,0,false,(84427/200000)⟩, ⟨29,8,true,(4491/12500)⟩, ⟨46,5,false,(167159/200000)⟩, ⟨47,5,true,(621221/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  exact coordinate_bounds p hs hstate22

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,6) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43974409023/125000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1574540291/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((1010119547/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-254452228091/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((2696445789/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-8345378019/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-23163677133/100000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-7657778573/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-135762805193/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-17777/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-279790107/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-265841/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13784783647/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-72925442761/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-116914625969/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-99764004711/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-111652337/12500000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-23252445783/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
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
  have hf20 : SFact.Holds W (Bracket.fact (9,2,6) false) := by
    have hp : InTriangle (W 7) (W 9) (W 2) (W 5) := ⟨Bracket.read_sound (b := (9,2,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,9,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 9) (W 2) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 6) (j := 1) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 9 2 5 true
            [(1,[1]), (-1,[1, 13]), (-1,[12]), (1,[4, 13])] ((679563/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 9) (W 2) (W 5) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (9,2,6) false
    exact h
  let tb21 := (Bracket.fact (9,2,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (378779/1000000)⟩, ⟨areaIndex (3,5,7), false, (447931/1000000)⟩, ⟨areaIndex (3,5,1), false, (807211/1000000)⟩, ⟨areaIndex (3,4,5), false, (34433/125000)⟩, ⟨areaIndex (2,1,9), false, (243132041991/500000000000)⟩, ⟨areaIndex (2,5,1), false, (151335677819/200000000000)⟩, ⟨areaIndex (0,5,1), false, (113192776897/200000000000)⟩, ⟨areaIndex (0,3,8), false, (427182490383/1000000000000)⟩, ⟨areaIndex (0,3,4), false, (139941322103/200000000000)⟩, ⟨areaIndex (0,2,7), false, (45709002917/100000000000)⟩, ⟨areaIndex (0,2,5), false, (125875649407/200000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,1,8), true, (448581184947/1000000000000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (117453058101/1000000000000)⟩, ⟨areaIndex (3,5,1), true, (90567/125000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (621221/1000000)⟩, ⟨areaIndex (3,4,5), true, (192789/1000000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (75724112123/250000000000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (112533/500000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (16712294211/31250000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (90567/125000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (378779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((378779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (447931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((447931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (807211/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((807211/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (34433/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((34433/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (243132041991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((243132041991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (151335677819/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((151335677819/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (113192776897/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((113192776897/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (427182490383/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((427182490383/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (139941322103/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((139941322103/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (45709002917/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((45709002917/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (125875649407/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((125875649407/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (448581184947/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-448581184947/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,8) false (117453058101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-117453058101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (90567/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-90567/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (621221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-621221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (192789/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-192789/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (75724112123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-75724112123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (112533/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-112533/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (16712294211/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-16712294211/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (90567/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-90567/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C19

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [35, 31, 18], ⟨areaIndex (0,3,8), true, (303453/1000000)⟩⟩, ⟨.polynomial 1, [5, 26, 25], ⟨areaIndex (1,6,9), false, (60053/200000)⟩⟩, ⟨.polynomial 2, [39, 33, 37, 34, 9], ⟨areaIndex (0,5,6), true, (274163/1000000)⟩⟩, ⟨.polynomial 3, [31, 27, 29, 28, 7], ⟨areaIndex (2,5,6), true, (18609/100000)⟩⟩, ⟨.polynomial 4, [41, 24, 3, 26, 12], ⟨areaIndex (3,5,8), true, (17991/100000)⟩⟩, ⟨.polynomial 5, [39, 1, 2, 33, 15], ⟨areaIndex (5,1,6), true, (76961/200000)⟩⟩, ⟨.polynomial 6, [43, 20, 39, 25, 7], ⟨areaIndex (0,5,1), true, (150429/500000)⟩⟩, ⟨.polynomial 7, [40, 20, 39, 21, 13], ⟨areaIndex (5,7,8), true, (161589/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,7,8), true, (161589/1000000)⟩, ⟨areaIndex (0,5,1), true, (150429/500000)⟩, ⟨areaIndex (5,1,6), true, (76961/200000)⟩, ⟨areaIndex (3,5,8), true, (17991/100000)⟩, ⟨areaIndex (2,5,6), true, (18609/100000)⟩, ⟨areaIndex (0,5,6), true, (274163/1000000)⟩, ⟨areaIndex (1,6,9), false, (60053/200000)⟩, ⟨areaIndex (0,3,8), true, (303453/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 25, 1, 29, 10], ⟨areaIndex (0,4,1), true, (327969/1000000)⟩⟩, ⟨.polynomial 9, [0, 23, 2, 24, 9], ⟨areaIndex (0,1,7), true, (154393/1000000)⟩⟩, ⟨.polynomial 10, [31, 24, 29, 25, 10], ⟨areaIndex (3,1,7), true, (165209/500000)⟩⟩, ⟨.polynomial 11, [36, 23, 35, 5, 9], ⟨areaIndex (2,5,6), true, (205597/1000000)⟩⟩, ⟨.polynomial 12, [47, 39, 43, 42, 11, 0, 22], ⟨areaIndex (3,6,8), true, (88571/500000)⟩⟩, ⟨.polynomial 13, [29, 2, 8, 28, 33, 27, 16], ⟨areaIndex (1,7,8), true, (20369/100000)⟩⟩, ⟨.polynomial 14, [52, 11, 2], ⟨areaIndex (0,2,5), true, (14319/25000)⟩⟩, ⟨.polynomial 15, [0, 24, 48], ⟨areaIndex (2,5,7), true, (208669/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,7), true, (208669/1000000)⟩, ⟨areaIndex (0,2,5), true, (14319/25000)⟩, ⟨areaIndex (1,7,8), true, (20369/100000)⟩, ⟨areaIndex (3,6,8), true, (88571/500000)⟩, ⟨areaIndex (2,5,6), true, (205597/1000000)⟩, ⟨areaIndex (3,1,7), true, (165209/500000)⟩, ⟨areaIndex (0,1,7), true, (154393/1000000)⟩, ⟨areaIndex (0,4,1), true, (327969/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 47, 3], ⟨areaIndex (0,3,8), true, (181571/500000)⟩⟩, ⟨.polynomial 17, [50, 7, 31], ⟨areaIndex (0,5,1), true, (340393/1000000)⟩⟩, ⟨.polynomial 18, [2, 41, 29], ⟨areaIndex (2,5,9), true, (394669/1000000)⟩⟩, ⟨.polynomial 19, [33, 11, 5], ⟨areaIndex (5,1,8), true, (458279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [30, 8, 17, 58, 3, 49, 15], ⟨areaIndex (3,6,8), true, (24261/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [28, 0, 52, 56, 3, 40, 1], ⟨areaIndex (5,1,6), true, (449687/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,9, true⟩, [27, 0, 47, 10, 3, 26], ⟨areaIndex (2,6,9), false, (89011/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,6,9), false, (89011/1000000)⟩, ⟨areaIndex (5,1,6), true, (449687/1000000)⟩, ⟨areaIndex (3,6,8), true, (24261/125000)⟩, ⟨areaIndex (5,1,8), true, (458279/1000000)⟩, ⟨areaIndex (2,5,9), true, (394669/1000000)⟩, ⟨areaIndex (0,5,1), true, (340393/1000000)⟩, ⟨areaIndex (0,3,8), true, (181571/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  exact false_of_endpoints (index := areaIndex (2,6,9))
    (l := 47) (u := 0) (low := (93/1000)) (high := (89011/1000000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmpm
