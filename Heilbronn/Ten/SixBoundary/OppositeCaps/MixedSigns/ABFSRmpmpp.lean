module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmpp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf17 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb18 := (Bracket.fact (6,9,2) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb19 := (Bracket.fact (6,9,3) false) :: tb18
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

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 50, 43], ⟨areaIndex (2,4,6), false, (63/125)⟩⟩, ⟨.polynomial 1, [53, 31, 51, 33, 12], ⟨areaIndex (2,4,6), true, (75469/500000)⟩⟩, ⟨.polynomial 2, [53, 33, 51, 34, 15], ⟨areaIndex (2,1,8), true, (3269/15625)⟩⟩, ⟨.polynomial 3, [53, 0, 52, 33, 14], ⟨areaIndex (2,6,8), true, (104761/1000000)⟩⟩, ⟨.polynomial 4, [40, 34, 38, 36, 3], ⟨areaIndex (2,3,1), true, (3819/40000)⟩⟩, ⟨.polynomial 5, [51, 31, 49, 32, 15], ⟨areaIndex (3,1,8), true, (85997/500000)⟩⟩, ⟨.polynomial 6, [33, 27, 32, 29, 9], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [2, 48, 37, 54, 41, 49, 19], ⟨areaIndex (3,1,6), true, (26919/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,1,6), true, (26919/250000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩, ⟨areaIndex (3,1,8), true, (85997/500000)⟩, ⟨areaIndex (2,3,1), true, (3819/40000)⟩, ⟨areaIndex (2,6,8), true, (104761/1000000)⟩, ⟨areaIndex (2,1,8), true, (3269/15625)⟩, ⟨areaIndex (2,4,6), true, (75469/500000)⟩, ⟨areaIndex (2,4,6), false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [33, 45, 26, 53, 32, 47, 9], ⟨areaIndex (0,5,6), true, (107343/1000000)⟩⟩, ⟨.polynomial 9, [57, 39, 52, 4, 54, 41, 20], ⟨areaIndex (3,4,6), true, (6857/40000)⟩⟩, ⟨.polynomial 10, [55, 7, 47, 5, 54, 40, 21], ⟨areaIndex (3,6,8), true, (125247/1000000)⟩⟩, ⟨.polynomial 11, [63, 30, 43, 51, 62, 33, 18], ⟨areaIndex (2,5,7), true, (15167/125000)⟩⟩, ⟨.polynomial 12, [62, 55, 10], ⟨areaIndex (0,2,4), true, (168469/500000)⟩⟩, ⟨.polynomial 13, [63, 50, 9], ⟨areaIndex (0,2,8), true, (290761/1000000)⟩⟩, ⟨.polynomial 14, [59, 57, 4], ⟨areaIndex (0,3,4), true, (14297/40000)⟩⟩, ⟨.polynomial 15, [60, 54, 7], ⟨areaIndex (0,3,1), true, (73419/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,1), true, (73419/250000)⟩, ⟨areaIndex (0,3,4), true, (14297/40000)⟩, ⟨areaIndex (0,2,8), true, (290761/1000000)⟩, ⟨areaIndex (0,2,4), true, (168469/500000)⟩, ⟨areaIndex (2,5,7), true, (15167/125000)⟩, ⟨areaIndex (3,6,8), true, (125247/1000000)⟩, ⟨areaIndex (3,4,6), true, (6857/40000)⟩, ⟨areaIndex (0,5,6), true, (107343/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 53, 5], ⟨areaIndex (0,3,8), true, (311247/1000000)⟩⟩, ⟨.polynomial 17, [64, 25], ⟨areaIndex (0,5,8), true, (185623/1000000)⟩⟩, ⟨.polynomial 18, [41], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 19, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [31, 50, 59, 70, 32, 62], ⟨areaIndex (0,5,6), false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [32, 51, 60, 71, 8, 53], ⟨areaIndex (2,4,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [33, 52, 61, 72, 8, 19], ⟨areaIndex (2,6,8), true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [34, 53, 62, 73, 8, 59, 50], ⟨areaIndex (3,4,6), true, (44171/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,6), true, (44171/200000)⟩, ⟨areaIndex (2,6,8), true, (26821/250000)⟩, ⟨areaIndex (2,4,6), true, (163371/1000000)⟩, ⟨areaIndex (0,5,6), false, (334013/1000000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,5,8), true, (185623/1000000)⟩, ⟨areaIndex (0,3,8), true, (311247/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [35, 54, 63, 74, 71, 59, 49], ⟨areaIndex (3,5,6), true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [36, 55, 64, 75, 8, 58, 19], ⟨areaIndex (3,6,8), true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, true⟩, [37, 56, 65, 76, 32, 31], ⟨areaIndex (5,1,6), false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [35, 1, 64, 72, 40, 63, 58], ⟨areaIndex (2,4,6), false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [32, 43, 57, 16, 79, 70, 66], ⟨areaIndex (0,1,7), true, (2171/15625)⟩⟩, ⟨.polynomial 0, [79, 72, 7], ⟨areaIndex (0,2,4), true, (349371/1000000)⟩⟩, ⟨.polynomial 20, [80, 67, 7], ⟨areaIndex (0,2,8), true, (73321/250000)⟩⟩, ⟨.polynomial 21, [76, 74, 7], ⟨areaIndex (0,3,4), true, (81371/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (81371/200000)⟩, ⟨areaIndex (0,2,8), true, (73321/250000)⟩, ⟨areaIndex (0,2,4), true, (349371/1000000)⟩, ⟨areaIndex (0,1,7), true, (2171/15625)⟩, ⟨areaIndex (2,4,6), false, (436973/1000000)⟩, ⟨areaIndex (5,1,6), false, (124149/200000)⟩, ⟨areaIndex (3,6,8), true, (156781/1000000)⟩, ⟨areaIndex (3,5,6), true, (23523/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 22, [77, 23, 7], ⟨areaIndex (0,3,5), true, (435573/1000000)⟩⟩, ⟨.polynomial 23, [78, 70, 7], ⟨areaIndex (0,3,8), true, (342781/1000000)⟩⟩, ⟨.polynomial 24, [74, 5, 53], ⟨areaIndex (0,5,1), true, (20309/62500)⟩⟩, ⟨.polynomial 25, [86, 17, 4, 0, 47], ⟨areaIndex (0,1,8), true, (213173/1000000)⟩⟩, ⟨.polynomial 1, [6, 66, 86, 68, 47], ⟨areaIndex (2,4,6), true, (166039/1000000)⟩⟩, ⟨.polynomial 4, [73, 67, 71, 69, 9], ⟨areaIndex (2,3,1), true, (2753/25000)⟩⟩, ⟨.polynomial 26, [5, 64, 4, 66, 48], ⟨areaIndex (3,5,8), true, (49351/500000)⟩⟩, ⟨.polynomial 27, [90, 62, 4, 71, 44], ⟨areaIndex (0,4,1), true, (128527/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,1), true, (128527/500000)⟩, ⟨areaIndex (3,5,8), true, (49351/500000)⟩, ⟨areaIndex (2,3,1), true, (2753/25000)⟩, ⟨areaIndex (2,4,6), true, (166039/1000000)⟩, ⟨areaIndex (0,1,8), true, (213173/1000000)⟩, ⟨areaIndex (0,5,1), true, (20309/62500)⟩, ⟨areaIndex (0,3,8), true, (342781/1000000)⟩, ⟨areaIndex (0,3,5), true, (435573/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [72, 6, 33, 93, 71, 24, 50], ⟨areaIndex (2,1,8), true, (43693/200000)⟩⟩, ⟨.polynomial 8, [66, 78, 59, 86, 2, 80, 20], ⟨areaIndex (3,1,8), true, (27917/125000)⟩⟩, ⟨.polynomial 8, [67, 79, 60, 87, 3, 81, 43], ⟨areaIndex (0,5,6), true, (108111/1000000)⟩⟩, ⟨.polynomial 29, [1, 93, 7, 77, 9, 73, 52], ⟨areaIndex (2,6,8), true, (10981/100000)⟩⟩, ⟨.polynomial 30, [11, 37, 5, 4, 10, 67, 25], ⟨areaIndex (0,5,8), true, (118247/500000)⟩⟩, ⟨.polynomial 11, [15, 64, 77, 85, 96, 67, 52], ⟨areaIndex (2,5,7), true, (130027/1000000)⟩⟩, ⟨.polynomial 12, [96, 89, 9], ⟨areaIndex (0,2,4), true, (352039/1000000)⟩⟩, ⟨.polynomial 13, [97, 84, 3], ⟨areaIndex (0,2,8), true, (29581/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,8), true, (29581/100000)⟩, ⟨areaIndex (0,2,4), true, (352039/1000000)⟩, ⟨areaIndex (2,5,7), true, (130027/1000000)⟩, ⟨areaIndex (0,5,8), true, (118247/500000)⟩, ⟨areaIndex (2,6,8), true, (10981/100000)⟩, ⟨areaIndex (0,5,6), true, (108111/1000000)⟩, ⟨areaIndex (3,1,8), true, (27917/125000)⟩, ⟨areaIndex (2,1,8), true, (43693/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [93, 5, 23], ⟨areaIndex (0,3,5), true, (436341/1000000)⟩⟩, ⟨.polynomial 32, [29], ⟨areaIndex (4,1,9), true, (1/5)⟩⟩, ⟨.polynomial 33, [15], ⟨areaIndex (0,3,1), true, (20309/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [62, 81, 90, 101, 63, 16], ⟨areaIndex (0,5,6), false, (64831/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [63, 82, 91, 102, 5, 84], ⟨areaIndex (2,4,6), true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [64, 83, 92, 103, 5, 12], ⟨areaIndex (2,6,8), true, (6897/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [65, 84, 93, 104, 22, 90, 81], ⟨areaIndex (3,4,6), true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 85, 94, 105, 6, 90, 80], ⟨areaIndex (3,5,6), true, (237789/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,5,6), true, (237789/1000000)⟩, ⟨areaIndex (3,4,6), true, (115731/500000)⟩, ⟨areaIndex (2,6,8), true, (6897/62500)⟩, ⟨areaIndex (2,4,6), true, (166611/1000000)⟩, ⟨areaIndex (0,5,6), false, (64831/200000)⟩, ⟨areaIndex (0,3,1), true, (20309/62500)⟩, ⟨areaIndex (4,1,9), true, (1/5)⟩, ⟨areaIndex (0,3,5), true, (436341/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [67, 86, 95, 106, 22, 89, 14], ⟨areaIndex (3,6,8), true, (34913/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [65, 0, 94, 102, 8, 12], ⟨areaIndex (0,5,6), true, (108713/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [62, 73, 87, 12, 109, 23, 96], ⟨areaIndex (0,1,7), true, (144619/1000000)⟩⟩, ⟨.polynomial 0, [109, 102, 6], ⟨areaIndex (0,2,4), true, (352611/1000000)⟩⟩, ⟨.polynomial 20, [110, 97, 6], ⟨areaIndex (0,2,8), true, (9261/31250)⟩⟩, ⟨.polynomial 21, [106, 104, 6], ⟨areaIndex (0,3,4), true, (208731/500000)⟩⟩, ⟨.polynomial 22, [107, 4, 6], ⟨areaIndex (0,3,5), true, (219751/500000)⟩⟩, ⟨.polynomial 23, [108, 100, 6], ⟨areaIndex (0,3,8), true, (72113/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,8), true, (72113/200000)⟩, ⟨areaIndex (0,3,5), true, (219751/500000)⟩, ⟨areaIndex (0,3,4), true, (208731/500000)⟩, ⟨areaIndex (0,2,8), true, (9261/31250)⟩, ⟨areaIndex (0,2,4), true, (352611/1000000)⟩, ⟨areaIndex (0,1,7), true, (144619/1000000)⟩, ⟨areaIndex (0,5,6), true, (108713/1000000)⟩, ⟨areaIndex (3,6,8), true, (34913/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [104, 5, 83], ⟨areaIndex (0,5,1), true, (330619/1000000)⟩⟩, ⟨.polynomial 25, [116, 20, 4, 0, 77], ⟨areaIndex (0,1,8), true, (1901/8000)⟩⟩, ⟨.polynomial 34, [3, 103, 111, 21, 74], ⟨areaIndex (0,5,6), true, (13653/125000)⟩⟩, ⟨.polynomial 1, [7, 97, 117, 99, 78], ⟨areaIndex (2,4,6), true, (83367/500000)⟩⟩, ⟨.polynomial 26, [5, 94, 4, 96, 78], ⟨areaIndex (3,5,8), true, (50877/500000)⟩⟩, ⟨.polynomial 35, [18, 92, 4, 96, 71], ⟨areaIndex (0,4,1), true, (263527/1000000)⟩⟩, ⟨.polynomial 8, [95, 107, 88, 115, 1, 109, 18], ⟨areaIndex (3,1,8), true, (231003/1000000)⟩⟩, ⟨.polynomial 29, [0, 121, 5, 105, 7, 101, 80], ⟨areaIndex (2,6,8), true, (58421/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,6,8), true, (58421/500000)⟩, ⟨areaIndex (3,1,8), true, (231003/1000000)⟩, ⟨areaIndex (0,4,1), true, (263527/1000000)⟩, ⟨areaIndex (3,5,8), true, (50877/500000)⟩, ⟨areaIndex (2,4,6), true, (83367/500000)⟩, ⟨areaIndex (0,5,6), true, (13653/125000)⟩, ⟨areaIndex (0,1,8), true, (1901/8000)⟩, ⟨areaIndex (0,5,1), true, (330619/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 30, [9, 65, 3, 2, 8, 95, 53], ⟨areaIndex (0,5,8), true, (245997/1000000)⟩⟩, ⟨.polynomial 11, [13, 92, 105, 113, 124, 95, 80], ⟨areaIndex (2,5,7), true, (130427/1000000)⟩⟩, ⟨.polynomial 12, [124, 117, 6], ⟨areaIndex (0,2,4), true, (176367/500000)⟩⟩, ⟨.polynomial 13, [125, 112, 3], ⟨areaIndex (0,2,8), true, (151421/500000)⟩⟩, ⟨.polynomial 31, [121, 9, 20], ⟨areaIndex (0,3,5), true, (440013/1000000)⟩⟩, ⟨.polynomial 33, [12], ⟨areaIndex (0,3,1), true, (330619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [89, 108, 117, 128, 90, 13], ⟨areaIndex (0,5,6), false, (322937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [90, 109, 118, 129, 4, 111], ⟨areaIndex (2,4,6), true, (4169/25000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,6), true, (4169/25000)⟩, ⟨areaIndex (0,5,6), false, (322937/1000000)⟩, ⟨areaIndex (0,3,1), true, (330619/1000000)⟩, ⟨areaIndex (0,3,5), true, (440013/1000000)⟩, ⟨areaIndex (0,2,8), true, (151421/500000)⟩, ⟨areaIndex (0,2,4), true, (176367/500000)⟩, ⟨areaIndex (2,5,7), true, (130427/1000000)⟩, ⟨areaIndex (0,5,8), true, (245997/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [91, 110, 119, 130, 18, 116, 107], ⟨areaIndex (3,4,6), true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [92, 111, 120, 131, 4, 116, 106], ⟨areaIndex (3,5,6), true, (238577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [93, 112, 121, 132, 18, 115, 11], ⟨areaIndex (3,6,8), true, (90013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [91, 0, 120, 128, 6, 10], ⟨areaIndex (0,5,6), true, (55421/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [88, 99, 113, 10, 135, 19, 122], ⟨areaIndex (0,1,7), true, (3633/25000)⟩⟩, ⟨.polynomial 0, [135, 128, 5], ⟨areaIndex (0,2,4), true, (8819/25000)⟩⟩, ⟨.polynomial 21, [131, 129, 5], ⟨areaIndex (0,3,4), true, (209869/500000)⟩⟩, ⟨.polynomial 22, [132, 3, 5], ⟨areaIndex (0,3,5), true, (442419/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,5), true, (442419/1000000)⟩, ⟨areaIndex (0,3,4), true, (209869/500000)⟩, ⟨areaIndex (0,2,4), true, (8819/25000)⟩, ⟨areaIndex (0,1,7), true, (3633/25000)⟩, ⟨areaIndex (0,5,6), true, (55421/500000)⟩, ⟨areaIndex (3,6,8), true, (90013/500000)⟩, ⟨areaIndex (3,5,6), true, (238577/1000000)⟩, ⟨areaIndex (3,4,6), true, (116869/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [133, 125, 5], ⟨areaIndex (0,3,8), true, (183013/500000)⟩⟩, ⟨.polynomial 24, [129, 4, 108], ⟨areaIndex (0,5,1), true, (8283/25000)⟩⟩, ⟨.polynomial 25, [141, 17, 14, 0, 102], ⟨areaIndex (0,1,8), true, (48977/200000)⟩⟩, ⟨.polynomial 34, [3, 128, 136, 18, 99], ⟨areaIndex (0,5,6), true, (111231/1000000)⟩⟩, ⟨.polynomial 1, [6, 122, 142, 124, 103], ⟨areaIndex (2,4,6), true, (83383/500000)⟩⟩, ⟨.polynomial 26, [5, 119, 4, 121, 103], ⟨areaIndex (3,5,8), true, (102881/1000000)⟩⟩, ⟨.polynomial 35, [16, 117, 4, 121, 96], ⟨areaIndex (0,4,1), true, (265673/1000000)⟩⟩, ⟨.polynomial 8, [120, 132, 113, 140, 1, 134, 16], ⟨areaIndex (3,1,8), true, (232199/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,1,8), true, (232199/1000000)⟩, ⟨areaIndex (0,4,1), true, (265673/1000000)⟩, ⟨areaIndex (3,5,8), true, (102881/1000000)⟩, ⟨areaIndex (2,4,6), true, (83383/500000)⟩, ⟨areaIndex (0,5,6), true, (111231/1000000)⟩, ⟨areaIndex (0,1,8), true, (48977/200000)⟩, ⟨areaIndex (0,5,1), true, (8283/25000)⟩, ⟨areaIndex (0,3,8), true, (183013/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [0, 146, 5, 130, 7, 126, 105], ⟨areaIndex (2,6,8), true, (118803/1000000)⟩⟩, ⟨.polynomial 30, [9, 90, 3, 2, 8, 120, 78], ⟨areaIndex (0,5,8), true, (31161/125000)⟩⟩, ⟨.polynomial 11, [12, 117, 130, 138, 149, 120, 105], ⟨areaIndex (2,5,7), true, (65223/500000)⟩⟩, ⟨.polynomial 12, [149, 142, 6], ⟨areaIndex (0,2,4), true, (176383/500000)⟩⟩, ⟨.polynomial 13, [150, 137, 3], ⟨areaIndex (0,2,8), true, (304803/1000000)⟩⟩, ⟨.polynomial 31, [146, 9, 19], ⟨areaIndex (0,3,5), true, (55351/125000)⟩⟩, ⟨.polynomial 33, [12], ⟨areaIndex (0,3,1), true, (8283/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [114, 133, 142, 153, 115, 13], ⟨areaIndex (0,5,6), false, (322787/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6), false, (322787/1000000)⟩, ⟨areaIndex (0,3,1), true, (8283/25000)⟩, ⟨areaIndex (0,3,5), true, (55351/125000)⟩, ⟨areaIndex (0,2,8), true, (304803/1000000)⟩, ⟨areaIndex (0,2,4), true, (176383/500000)⟩, ⟨areaIndex (2,5,7), true, (65223/500000)⟩, ⟨areaIndex (0,5,8), true, (31161/125000)⟩, ⟨areaIndex (2,6,8), true, (118803/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [115, 134, 143, 154, 4, 136], ⟨areaIndex (2,4,6), true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [116, 135, 144, 155, 18, 141, 132], ⟨areaIndex (3,4,6), true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [117, 136, 145, 156, 4, 141, 131], ⟨areaIndex (3,5,6), true, (239177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [118, 137, 146, 157, 18, 140, 11], ⟨areaIndex (3,6,8), true, (90727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [116, 0, 145, 153, 6, 10], ⟨areaIndex (0,5,6), true, (4473/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [117, 1, 146, 154, 6, 18], ⟨areaIndex (0,1,6), true, (931/10000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [114, 125, 139, 11, 161, 20, 148], ⟨areaIndex (0,1,7), true, (72703/500000)⟩⟩, ⟨.polynomial 0, [161, 154, 6], ⟨areaIndex (0,2,4), true, (352767/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,4), true, (352767/1000000)⟩, ⟨areaIndex (0,1,7), true, (72703/500000)⟩, ⟨areaIndex (0,1,6), true, (931/10000)⟩, ⟨areaIndex (0,5,6), true, (4473/40000)⟩, ⟨areaIndex (3,6,8), true, (90727/500000)⟩, ⟨areaIndex (3,5,6), true, (239177/1000000)⟩, ⟨areaIndex (3,4,6), true, (117113/500000)⟩, ⟨areaIndex (2,4,6), true, (166767/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [162, 2, 142], ⟨areaIndex (0,2,1), true, (2791/10000)⟩⟩, ⟨.polynomial 21, [158, 156, 7], ⟨areaIndex (0,3,4), true, (210113/500000)⟩⟩, ⟨.polynomial 22, [159, 5, 7], ⟨areaIndex (0,3,5), true, (222001/500000)⟩⟩, ⟨.polynomial 23, [160, 152, 7], ⟨areaIndex (0,3,8), true, (183727/500000)⟩⟩, ⟨.polynomial 24, [156, 5, 135], ⟨areaIndex (0,5,1), true, (165703/500000)⟩⟩, ⟨.polynomial 25, [4, 19, 16, 0, 129], ⟨areaIndex (0,1,8), true, (247231/1000000)⟩⟩, ⟨.polynomial 34, [3, 155, 163, 20, 126], ⟨areaIndex (0,5,6), true, (56009/500000)⟩⟩, ⟨.polynomial 37, [16, 156, 164, 1, 127], ⟨areaIndex (0,1,6), true, (93479/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,1,6), true, (93479/1000000)⟩, ⟨areaIndex (0,5,6), true, (56009/500000)⟩, ⟨areaIndex (0,1,8), true, (247231/1000000)⟩, ⟨areaIndex (0,5,1), true, (165703/500000)⟩, ⟨areaIndex (0,3,8), true, (183727/500000)⟩, ⟨areaIndex (0,3,5), true, (222001/500000)⟩, ⟨areaIndex (0,3,4), true, (210113/500000)⟩, ⟨areaIndex (0,2,1), true, (2791/10000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [5, 146, 4, 148, 130], ⟨areaIndex (3,5,8), true, (51633/500000)⟩⟩, ⟨.polynomial 35, [18, 144, 4, 148, 123], ⟨areaIndex (0,4,1), true, (265937/1000000)⟩⟩, ⟨.polynomial 8, [147, 159, 140, 167, 1, 2, 18], ⟨areaIndex (3,1,8), true, (232571/1000000)⟩⟩, ⟨.polynomial 29, [0, 173, 5, 157, 7, 153, 132], ⟨areaIndex (2,6,8), true, (119387/1000000)⟩⟩, ⟨.polynomial 30, [9, 117, 3, 2, 8, 147, 105], ⟨areaIndex (0,5,8), true, (25027/100000)⟩⟩, ⟨.polynomial 11, [13, 144, 157, 165, 12, 147, 132], ⟨areaIndex (2,5,7), true, (130459/1000000)⟩⟩, ⟨.polynomial 38, [176, 6, 156], ⟨areaIndex (0,2,1), true, (279479/1000000)⟩⟩, ⟨.polynomial 13, [177, 164, 3], ⟨areaIndex (0,2,8), true, (305387/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,8), true, (305387/1000000)⟩, ⟨areaIndex (0,2,1), true, (279479/1000000)⟩, ⟨areaIndex (2,5,7), true, (130459/1000000)⟩, ⟨areaIndex (0,5,8), true, (25027/100000)⟩, ⟨areaIndex (2,6,8), true, (119387/1000000)⟩, ⟨areaIndex (3,1,8), true, (232571/1000000)⟩, ⟨areaIndex (0,4,1), true, (265937/1000000)⟩, ⟨areaIndex (3,5,8), true, (51633/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [173, 9, 21], ⟨areaIndex (0,3,5), true, (88839/200000)⟩⟩, ⟨.polynomial 33, [12], ⟨areaIndex (0,3,1), true, (165703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [141, 160, 10, 180, 142, 13], ⟨areaIndex (0,5,6), false, (20173/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [142, 161, 11, 181, 17, 167, 158], ⟨areaIndex (3,4,6), true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [143, 162, 12, 182, 3, 167, 157], ⟨areaIndex (3,5,6), true, (119737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [144, 163, 13, 183, 17, 166, 10], ⟨areaIndex (3,6,8), true, (181841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [142, 0, 171, 179, 5, 9], ⟨areaIndex (0,5,6), true, (7013/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [143, 1, 172, 180, 5, 17], ⟨areaIndex (0,1,6), true, (93493/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,6), true, (93493/1000000)⟩, ⟨areaIndex (0,5,6), true, (7013/62500)⟩, ⟨areaIndex (3,6,8), true, (181841/1000000)⟩, ⟨areaIndex (3,5,6), true, (119737/500000)⟩, ⟨areaIndex (3,4,6), true, (234331/1000000)⟩, ⟨areaIndex (0,5,6), false, (20173/62500)⟩, ⟨areaIndex (0,3,1), true, (165703/500000)⟩, ⟨areaIndex (0,3,5), true, (88839/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [140, 151, 165, 10, 9, 19, 174], ⟨areaIndex (0,1,7), true, (36369/250000)⟩⟩, ⟨.polynomial 36, [187, 1, 167], ⟨areaIndex (0,2,1), true, (279493/1000000)⟩⟩, ⟨.polynomial 21, [183, 181, 6], ⟨areaIndex (0,3,4), true, (420331/1000000)⟩⟩, ⟨.polynomial 22, [184, 4, 6], ⟨areaIndex (0,3,5), true, (222341/500000)⟩⟩, ⟨.polynomial 23, [185, 177, 6], ⟨areaIndex (0,3,8), true, (367841/1000000)⟩⟩, ⟨.polynomial 24, [181, 4, 160], ⟨areaIndex (0,5,1), true, (82869/250000)⟩⟩, ⟨.polynomial 25, [4, 17, 14, 0, 154], ⟨areaIndex (0,1,8), true, (124041/500000)⟩⟩, ⟨.polynomial 34, [3, 180, 188, 18, 151], ⟨areaIndex (0,5,6), true, (112287/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,6), true, (112287/1000000)⟩, ⟨areaIndex (0,1,8), true, (124041/500000)⟩, ⟨areaIndex (0,5,1), true, (82869/250000)⟩, ⟨areaIndex (0,3,8), true, (367841/1000000)⟩, ⟨areaIndex (0,3,5), true, (222341/500000)⟩, ⟨areaIndex (0,3,4), true, (420331/1000000)⟩, ⟨areaIndex (0,2,1), true, (279493/1000000)⟩, ⟨areaIndex (0,1,7), true, (36369/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [14, 181, 189, 1, 152], ⟨areaIndex (0,1,6), true, (93631/1000000)⟩⟩, ⟨.polynomial 26, [5, 171, 4, 173, 155], ⟨areaIndex (3,5,8), true, (103399/1000000)⟩⟩, ⟨.polynomial 39, [7, 169, 24, 174, 127], ⟨areaIndex (0,4,5), true, (104103/500000)⟩⟩, ⟨.polynomial 40, [8, 168, 0, 173, 150], ⟨areaIndex (0,4,8), true, (25389/250000)⟩⟩, ⟨.polynomial 41, [10, 98, 186, 180, 155], ⟨areaIndex (2,1,9), true, (63327/500000)⟩⟩, ⟨.polynomial 35, [19, 172, 7, 176, 151], ⟨areaIndex (0,4,1), true, (265999/1000000)⟩⟩, ⟨.polynomial 8, [175, 187, 168, 195, 4, 5, 19], ⟨areaIndex (3,1,8), true, (7271/31250)⟩⟩, ⟨.polynomial 29, [0, 201, 8, 185, 10, 181, 160], ⟨areaIndex (2,6,8), true, (14947/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,6,8), true, (14947/125000)⟩, ⟨areaIndex (3,1,8), true, (7271/31250)⟩, ⟨areaIndex (0,4,1), true, (265999/1000000)⟩, ⟨areaIndex (2,1,9), true, (63327/500000)⟩, ⟨areaIndex (0,4,8), true, (25389/250000)⟩, ⟨areaIndex (0,4,5), true, (104103/500000)⟩, ⟨areaIndex (3,5,8), true, (103399/1000000)⟩, ⟨areaIndex (0,1,6), true, (93631/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [12, 145, 6, 2, 11, 175, 133], ⟨areaIndex (0,5,8), true, (50117/200000)⟩⟩, ⟨.polynomial 11, [41, 172, 185, 193, 15, 175, 160], ⟨areaIndex (2,5,7), true, (32627/250000)⟩⟩, ⟨.polynomial 42, [15, 173, 181, 194, 24, 176, 161], ⟨areaIndex (3,5,7), true, (9079/62500)⟩⟩, ⟨.polynomial 38, [205, 10, 185], ⟨areaIndex (0,2,1), true, (279631/1000000)⟩⟩, ⟨.polynomial 13, [206, 193, 4], ⟨areaIndex (0,2,8), true, (38197/125000)⟩⟩, ⟨.polynomial 31, [202, 13, 24], ⟨areaIndex (0,3,5), true, (444761/1000000)⟩⟩, ⟨.polynomial 33, [16], ⟨areaIndex (0,3,1), true, (82869/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [172, 54, 202, 209, 197, 10, 109], ⟨areaIndex (1,6,9), true, (111957/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,9), true, (111957/1000000)⟩, ⟨areaIndex (0,3,1), true, (82869/250000)⟩, ⟨areaIndex (0,3,5), true, (444761/1000000)⟩, ⟨areaIndex (0,2,8), true, (38197/125000)⟩, ⟨areaIndex (0,2,1), true, (279631/1000000)⟩, ⟨areaIndex (3,5,7), true, (9079/62500)⟩, ⟨areaIndex (2,5,7), true, (32627/250000)⟩, ⟨areaIndex (0,5,8), true, (50117/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [171, 190, 15, 210, 172, 18], ⟨areaIndex (0,5,6), false, (322753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [172, 191, 16, 211, 22, 197, 188], ⟨areaIndex (3,4,6), true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [173, 192, 17, 212, 4, 197, 187], ⟨areaIndex (3,5,6), true, (59899/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [174, 193, 18, 213, 22, 196, 12], ⟨areaIndex (3,6,8), true, (36389/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [175, 194, 19, 214, 16, 195, 157], ⟨areaIndex (4,6,8), true, (24817/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [173, 1, 202, 210, 7, 12], ⟨areaIndex (0,5,6), true, (2247/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [174, 2, 203, 211, 7, 23], ⟨areaIndex (0,1,6), true, (46821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [175, 3, 204, 212, 25, 192, 185], ⟨areaIndex (5,1,6), true, (79771/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,1,6), true, (79771/250000)⟩, ⟨areaIndex (0,1,6), true, (46821/500000)⟩, ⟨areaIndex (0,5,6), true, (2247/20000)⟩, ⟨areaIndex (4,6,8), true, (24817/250000)⟩, ⟨areaIndex (3,6,8), true, (36389/200000)⟩, ⟨areaIndex (3,5,6), true, (59899/250000)⟩, ⟨areaIndex (3,4,6), true, (234353/1000000)⟩, ⟨areaIndex (0,5,6), false, (322753/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [176, 4, 205, 213, 208, 13, 184], ⟨areaIndex (5,6,7), true, (25361/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [173, 184, 198, 15, 13, 27, 207], ⟨areaIndex (0,1,7), true, (4547/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [174, 185, 199, 16, 200, 2, 10], ⟨areaIndex (1,6,7), true, (7763/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [144, 0, 2, 190, 192, 164, 6], ⟨areaIndex (4,7,8), true, (48657/500000)⟩⟩, ⟨.polynomial 36, [222, 5, 202], ⟨areaIndex (0,2,1), true, (139821/500000)⟩⟩, ⟨.polynomial 21, [218, 216, 11], ⟨areaIndex (0,3,4), true, (420353/1000000)⟩⟩, ⟨.polynomial 22, [219, 8, 11], ⟨areaIndex (0,3,5), true, (222473/500000)⟩⟩, ⟨.polynomial 23, [220, 212, 11], ⟨areaIndex (0,3,8), true, (73589/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,8), true, (73589/200000)⟩, ⟨areaIndex (0,3,5), true, (222473/500000)⟩, ⟨areaIndex (0,3,4), true, (420353/1000000)⟩, ⟨areaIndex (0,2,1), true, (139821/500000)⟩, ⟨areaIndex (4,7,8), true, (48657/500000)⟩, ⟨areaIndex (1,6,7), true, (7763/62500)⟩, ⟨areaIndex (0,1,7), true, (4547/31250)⟩, ⟨areaIndex (5,6,7), true, (25361/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [216, 6, 195], ⟨areaIndex (0,5,1), true, (20719/62500)⟩⟩, ⟨.polynomial 25, [4, 24, 20, 0, 189], ⟨areaIndex (0,1,8), true, (248367/1000000)⟩⟩, ⟨.polynomial 34, [3, 215, 223, 25, 186], ⟨areaIndex (0,5,6), true, (5619/50000)⟩⟩, ⟨.polynomial 37, [20, 216, 224, 1, 187], ⟨areaIndex (0,1,6), true, (11711/125000)⟩⟩, ⟨.polynomial 26, [5, 206, 4, 208, 190], ⟨areaIndex (3,5,8), true, (103443/1000000)⟩⟩, ⟨.polynomial 35, [22, 204, 4, 208, 183], ⟨areaIndex (0,4,1), true, (53207/200000)⟩⟩, ⟨.polynomial 8, [207, 219, 200, 227, 1, 2, 21], ⟨areaIndex (3,1,8), true, (116357/500000)⟩⟩, ⟨.polynomial 29, [0, 233, 5, 217, 7, 213, 192], ⟨areaIndex (2,6,8), true, (119637/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,6,8), true, (119637/1000000)⟩, ⟨areaIndex (3,1,8), true, (116357/500000)⟩, ⟨areaIndex (0,4,1), true, (53207/200000)⟩, ⟨areaIndex (3,5,8), true, (103443/1000000)⟩, ⟨areaIndex (0,1,6), true, (11711/125000)⟩, ⟨areaIndex (0,5,6), true, (5619/50000)⟩, ⟨areaIndex (0,1,8), true, (248367/1000000)⟩, ⟨areaIndex (0,5,1), true, (20719/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [9, 177, 3, 2, 8, 207, 165], ⟨areaIndex (0,5,8), true, (3917/15625)⟩⟩, ⟨.polynomial 11, [73, 204, 217, 225, 12, 207, 192], ⟨areaIndex (2,5,7), true, (65263/500000)⟩⟩, ⟨.polynomial 38, [236, 6, 216], ⟨areaIndex (0,2,1), true, (34961/125000)⟩⟩, ⟨.polynomial 13, [237, 224, 3], ⟨areaIndex (0,2,8), true, (305637/1000000)⟩⟩, ⟨.polynomial 31, [233, 9, 25], ⟨areaIndex (0,3,5), true, (27811/62500)⟩⟩, ⟨.polynomial 33, [12], ⟨areaIndex (0,3,1), true, (20719/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [201, 220, 10, 240, 202, 13], ⟨areaIndex (0,5,6), false, (322747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [202, 221, 11, 241, 17, 227, 218], ⟨areaIndex (3,4,6), true, (117179/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,6), true, (117179/500000)⟩, ⟨areaIndex (0,5,6), false, (322747/1000000)⟩, ⟨areaIndex (0,3,1), true, (20719/62500)⟩, ⟨areaIndex (0,3,5), true, (27811/62500)⟩, ⟨areaIndex (0,2,8), true, (305637/1000000)⟩, ⟨areaIndex (0,2,1), true, (34961/125000)⟩, ⟨areaIndex (2,5,7), true, (65263/500000)⟩, ⟨areaIndex (0,5,8), true, (3917/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [203, 222, 12, 242, 3, 227, 217], ⟨areaIndex (3,5,6), true, (119821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [204, 223, 13, 243, 17, 226, 10], ⟨areaIndex (3,6,8), true, (181977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [202, 0, 231, 239, 5, 9], ⟨areaIndex (0,5,6), true, (56201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [203, 1, 232, 240, 5, 17], ⟨areaIndex (0,1,6), true, (93693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [200, 211, 225, 10, 9, 19, 234], ⟨areaIndex (0,1,7), true, (72757/500000)⟩⟩, ⟨.polynomial 36, [247, 1, 227], ⟨areaIndex (0,2,1), true, (279693/1000000)⟩⟩, ⟨.polynomial 21, [243, 241, 6], ⟨areaIndex (0,3,4), true, (210179/500000)⟩⟩, ⟨.polynomial 22, [244, 4, 6], ⟨areaIndex (0,3,5), true, (111261/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,5), true, (111261/250000)⟩, ⟨areaIndex (0,3,4), true, (210179/500000)⟩, ⟨areaIndex (0,2,1), true, (279693/1000000)⟩, ⟨areaIndex (0,1,7), true, (72757/500000)⟩, ⟨areaIndex (0,1,6), true, (93693/1000000)⟩, ⟨areaIndex (0,5,6), true, (56201/500000)⟩, ⟨areaIndex (3,6,8), true, (181977/1000000)⟩, ⟨areaIndex (3,5,6), true, (119821/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [245, 237, 6], ⟨areaIndex (0,3,8), true, (367977/1000000)⟩⟩, ⟨.polynomial 24, [241, 4, 220], ⟨areaIndex (0,5,1), true, (165757/500000)⟩⟩, ⟨.polynomial 25, [4, 17, 14, 0, 214], ⟨areaIndex (0,1,8), true, (248461/1000000)⟩⟩, ⟨.polynomial 34, [3, 240, 248, 18, 211], ⟨areaIndex (0,5,6), true, (112413/1000000)⟩⟩, ⟨.polynomial 37, [14, 241, 249, 1, 212], ⟨areaIndex (0,1,6), true, (23427/250000)⟩⟩, ⟨.polynomial 26, [5, 231, 4, 233, 215], ⟨areaIndex (3,5,8), true, (103459/1000000)⟩⟩, ⟨.polynomial 39, [7, 229, 24, 234, 187], ⟨areaIndex (0,4,5), true, (104117/500000)⟩⟩, ⟨.polynomial 40, [8, 228, 0, 233, 210], ⟨areaIndex (0,4,8), true, (20313/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,8), true, (20313/200000)⟩, ⟨areaIndex (0,4,5), true, (104117/500000)⟩, ⟨areaIndex (3,5,8), true, (103459/1000000)⟩, ⟨areaIndex (0,1,6), true, (23427/250000)⟩, ⟨areaIndex (0,5,6), true, (112413/1000000)⟩, ⟨areaIndex (0,1,8), true, (248461/1000000)⟩, ⟨areaIndex (0,5,1), true, (165757/500000)⟩, ⟨areaIndex (0,3,8), true, (367977/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [18, 231, 6, 235, 210], ⟨areaIndex (0,4,1), true, (4157/15625)⟩⟩, ⟨.polynomial 8, [234, 246, 227, 254, 3, 4, 18], ⟨areaIndex (3,1,8), true, (232729/1000000)⟩⟩, ⟨.polynomial 43, [10, 240, 235, 260, 8, 244, 219], ⟨areaIndex (2,5,6), true, (169231/1000000)⟩⟩, ⟨.polynomial 29, [1, 261, 8, 245, 10, 241, 220], ⟨areaIndex (2,6,8), true, (119657/1000000)⟩⟩, ⟨.polynomial 30, [12, 205, 6, 3, 11, 235, 193], ⟨areaIndex (0,5,8), true, (62681/250000)⟩⟩, ⟨.polynomial 11, [101, 232, 245, 253, 15, 235, 220], ⟨areaIndex (2,5,7), true, (32633/250000)⟩⟩, ⟨.polynomial 42, [15, 233, 241, 254, 24, 236, 221], ⟨areaIndex (3,5,7), true, (145279/1000000)⟩⟩, ⟨.polynomial 38, [265, 10, 245], ⟨areaIndex (0,2,1), true, (69927/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,1), true, (69927/250000)⟩, ⟨areaIndex (3,5,7), true, (145279/1000000)⟩, ⟨areaIndex (2,5,7), true, (32633/250000)⟩, ⟨areaIndex (0,5,8), true, (62681/250000)⟩, ⟨areaIndex (2,6,8), true, (119657/1000000)⟩, ⟨areaIndex (2,5,6), true, (169231/1000000)⟩, ⟨areaIndex (3,1,8), true, (232729/1000000)⟩, ⟨areaIndex (0,4,1), true, (4157/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [266, 253, 4], ⟨areaIndex (0,2,8), true, (305657/1000000)⟩⟩, ⟨.polynomial 31, [262, 13, 24], ⟨areaIndex (0,3,5), true, (89011/200000)⟩⟩, ⟨.polynomial 33, [16], ⟨areaIndex (0,3,1), true, (165757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [230, 249, 14, 269, 231, 17], ⟨areaIndex (0,5,6), false, (64549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [231, 250, 15, 270, 21, 256, 247], ⟨areaIndex (3,4,6), true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [232, 251, 16, 271, 3, 256, 246], ⟨areaIndex (3,5,6), true, (239659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [233, 252, 17, 272, 21, 255, 12], ⟨areaIndex (3,6,8), true, (181987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [234, 253, 18, 273, 15, 254, 216], ⟨areaIndex (4,6,8), true, (9927/100000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,6,8), true, (9927/100000)⟩, ⟨areaIndex (3,6,8), true, (181987/1000000)⟩, ⟨areaIndex (3,5,6), true, (239659/1000000)⟩, ⟨areaIndex (3,4,6), true, (234359/1000000)⟩, ⟨areaIndex (0,5,6), false, (64549/200000)⟩, ⟨areaIndex (0,3,1), true, (165757/500000)⟩, ⟨areaIndex (0,3,5), true, (89011/200000)⟩, ⟨areaIndex (0,2,8), true, (305657/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [232, 1, 261, 269, 6, 11], ⟨areaIndex (0,5,6), true, (5621/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [233, 2, 262, 270, 6, 22], ⟨areaIndex (0,1,6), true, (93709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [234, 3, 263, 271, 266, 11, 242], ⟨areaIndex (5,6,7), true, (101447/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [231, 242, 256, 13, 11, 25, 265], ⟨areaIndex (0,1,7), true, (72759/500000)⟩⟩, ⟨.polynomial 44, [278, 3, 17], ⟨areaIndex (0,2,5), true, (374651/1000000)⟩⟩, ⟨.polynomial 36, [279, 3, 259], ⟨areaIndex (0,2,1), true, (279709/1000000)⟩⟩, ⟨.polynomial 21, [275, 273, 9], ⟨areaIndex (0,3,4), true, (420359/1000000)⟩⟩, ⟨.polynomial 22, [276, 6, 9], ⟨areaIndex (0,3,5), true, (445079/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,5), true, (445079/1000000)⟩, ⟨areaIndex (0,3,4), true, (420359/1000000)⟩, ⟨areaIndex (0,2,1), true, (279709/1000000)⟩, ⟨areaIndex (0,2,5), true, (374651/1000000)⟩, ⟨areaIndex (0,1,7), true, (72759/500000)⟩, ⟨areaIndex (5,6,7), true, (101447/1000000)⟩, ⟨areaIndex (0,1,6), true, (93709/1000000)⟩, ⟨areaIndex (0,5,6), true, (5621/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [277, 269, 9], ⟨areaIndex (0,3,8), true, (367987/1000000)⟩⟩, ⟨.polynomial 24, [273, 5, 252], ⟨areaIndex (0,5,1), true, (165759/500000)⟩⟩, ⟨.polynomial 25, [4, 21, 17, 0, 246], ⟨areaIndex (0,1,8), true, (248493/1000000)⟩⟩, ⟨.polynomial 34, [3, 272, 280, 22, 243], ⟨areaIndex (0,5,6), true, (14053/125000)⟩⟩, ⟨.polynomial 37, [17, 273, 281, 1, 244], ⟨areaIndex (0,1,6), true, (18743/200000)⟩⟩, ⟨.polynomial 26, [5, 263, 4, 265, 247], ⟨areaIndex (3,5,8), true, (12933/125000)⟩⟩, ⟨.polynomial 35, [19, 261, 4, 265, 240], ⟨areaIndex (0,4,1), true, (266053/1000000)⟩⟩, ⟨.polynomial 8, [264, 276, 257, 284, 1, 2, 19], ⟨areaIndex (3,1,8), true, (116367/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,1,8), true, (116367/500000)⟩, ⟨areaIndex (0,4,1), true, (266053/1000000)⟩, ⟨areaIndex (3,5,8), true, (12933/125000)⟩, ⟨areaIndex (0,1,6), true, (18743/200000)⟩, ⟨areaIndex (0,5,6), true, (14053/125000)⟩, ⟨areaIndex (0,1,8), true, (248493/1000000)⟩, ⟨areaIndex (0,5,1), true, (165759/500000)⟩, ⟨areaIndex (0,3,8), true, (367987/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [8, 270, 265, 290, 6, 274, 249], ⟨areaIndex (2,5,6), true, (42309/250000)⟩⟩, ⟨.polynomial 29, [1, 291, 6, 275, 8, 271, 250], ⟨areaIndex (2,6,8), true, (119663/1000000)⟩⟩, ⟨.polynomial 30, [10, 235, 4, 3, 9, 265, 223], ⟨areaIndex (0,5,8), true, (15671/62500)⟩⟩, ⟨.polynomial 11, [131, 262, 275, 283, 13, 265, 250], ⟨areaIndex (2,5,7), true, (65267/500000)⟩⟩, ⟨.polynomial 45, [15, 258, 10, 273, 14, 259, 249], ⟨areaIndex (0,7,9), true, (109237/1000000)⟩⟩, ⟨.polynomial 38, [295, 8, 275], ⟨areaIndex (0,2,1), true, (55943/200000)⟩⟩, ⟨.polynomial 13, [296, 283, 4], ⟨areaIndex (0,2,8), true, (305663/1000000)⟩⟩, ⟨.polynomial 31, [292, 11, 25], ⟨areaIndex (0,3,5), true, (445083/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,5), true, (445083/1000000)⟩, ⟨areaIndex (0,2,8), true, (305663/1000000)⟩, ⟨areaIndex (0,2,1), true, (55943/200000)⟩, ⟨areaIndex (0,7,9), true, (109237/1000000)⟩, ⟨areaIndex (2,5,7), true, (65267/500000)⟩, ⟨areaIndex (0,5,8), true, (15671/62500)⟩, ⟨areaIndex (2,6,8), true, (119663/1000000)⟩, ⟨areaIndex (2,5,6), true, (42309/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [14], ⟨areaIndex (0,3,1), true, (165759/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [260, 279, 12, 299, 1, 284, 274], ⟨areaIndex (3,5,6), true, (47933/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [261, 280, 13, 300, 17, 283, 10], ⟨areaIndex (3,6,8), true, (18199/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [262, 281, 14, 301, 6, 280, 265], ⟨areaIndex (6,7,9), true, (24121/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [260, 1, 289, 297, 4, 9], ⟨areaIndex (0,5,6), true, (112427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [261, 2, 290, 298, 19, 278, 271], ⟨areaIndex (5,1,6), true, (319101/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [258, 269, 283, 10, 8, 20, 292], ⟨areaIndex (0,1,7), true, (145519/1000000)⟩⟩, ⟨.polynomial 44, [305, 2, 14], ⟨areaIndex (0,2,5), true, (374663/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,5), true, (374663/1000000)⟩, ⟨areaIndex (0,1,7), true, (145519/1000000)⟩, ⟨areaIndex (5,1,6), true, (319101/1000000)⟩, ⟨areaIndex (0,5,6), true, (112427/1000000)⟩, ⟨areaIndex (6,7,9), true, (24121/250000)⟩, ⟨areaIndex (3,6,8), true, (18199/100000)⟩, ⟨areaIndex (3,5,6), true, (47933/200000)⟩, ⟨areaIndex (0,3,1), true, (165759/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [301, 3, 6], ⟨areaIndex (0,3,5), true, (111273/250000)⟩⟩, ⟨.polynomial 23, [302, 294, 6], ⟨areaIndex (0,3,8), true, (36799/100000)⟩⟩, ⟨.polynomial 24, [298, 3, 277], ⟨areaIndex (0,5,1), true, (331519/1000000)⟩⟩, ⟨.polynomial 46, [32, 274, 7], ⟨areaIndex (5,6,9), true, (290931/1000000)⟩⟩, ⟨.polynomial 25, [14, 17, 13, 1, 272], ⟨areaIndex (0,1,8), true, (248503/1000000)⟩⟩, ⟨.polynomial 34, [4, 298, 306, 18, 269], ⟨areaIndex (0,5,6), true, (28107/250000)⟩⟩, ⟨.polynomial 37, [13, 299, 307, 1, 270], ⟨areaIndex (0,1,6), true, (93717/1000000)⟩⟩, ⟨.polynomial 7, [225, 1, 293, 6, 297, 4, 275], ⟨areaIndex (3,1,6), true, (15327/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,6), true, (15327/125000)⟩, ⟨areaIndex (0,1,6), true, (93717/1000000)⟩, ⟨areaIndex (0,5,6), true, (28107/250000)⟩, ⟨areaIndex (0,1,8), true, (248503/1000000)⟩, ⟨areaIndex (5,6,9), true, (290931/1000000)⟩, ⟨areaIndex (0,5,1), true, (331519/1000000)⟩, ⟨areaIndex (0,3,8), true, (36799/100000)⟩, ⟨areaIndex (0,3,5), true, (111273/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [7, 294, 289, 314, 5, 298, 273], ⟨areaIndex (2,5,6), true, (84619/500000)⟩⟩, ⟨.polynomial 11, [153, 284, 297, 305, 19, 287, 272], ⟨areaIndex (2,5,7), true, (26107/200000)⟩⟩, ⟨.polynomial 45, [10, 280, 7, 295, 20, 281, 271], ⟨areaIndex (0,7,9), true, (2731/25000)⟩⟩, ⟨.polynomial 47, [317, 5, 2], ⟨areaIndex (0,2,5), true, (187333/500000)⟩⟩, ⟨.polynomial 38, [318, 5, 298], ⟨areaIndex (0,2,1), true, (279717/1000000)⟩⟩, ⟨.polynomial 48, [309, 2, 284], ⟨areaIndex (0,5,9), true, (7381/25000)⟩⟩, ⟨.polynomial 33, [11], ⟨areaIndex (0,3,1), true, (331519/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [275, 286, 300, 5, 2, 12, 309], ⟨areaIndex (0,1,7), true, (1819/12500)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,1,7), true, (1819/12500)⟩, ⟨areaIndex (0,3,1), true, (331519/1000000)⟩, ⟨areaIndex (0,5,9), true, (7381/25000)⟩, ⟨areaIndex (0,2,1), true, (279717/1000000)⟩, ⟨areaIndex (0,2,5), true, (187333/500000)⟩, ⟨areaIndex (0,7,9), true, (2731/25000)⟩, ⟨areaIndex (2,5,7), true, (26107/200000)⟩, ⟨areaIndex (2,5,6), true, (84619/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [272, 291, 292, 294, 160, 4, 3], ⟨areaIndex (0,2,7), true, (306861/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,2,7), true, (306861/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279717/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-36799/100000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-331519/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-20313/200000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-7381/25000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-9927/100000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-290931/1000000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93717/1000000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-15327/125000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-306861/1000000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-48657/500000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-1819/12500),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-26107/200000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-319101/1000000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-101447/1000000),[])]
def factor23 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
def factor35 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor39 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor42 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-24121/250000),[])]
def factor45 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation46
def factor46 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,1), true, (279717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,8), true, (36799/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((36799/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (331519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((331519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (20313/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((20313/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (7381/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((7381/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (9927/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((9927/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (290931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((290931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (15327/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((15327/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (306861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((306861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (48657/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((48657/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (1819/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((1819/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (26107/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((26107/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (319101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((319101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (101447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((101447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (24121/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((24121/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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

def terminalBox : Box := [((35073/125000),(5299/15625)), ((86469/200000),(96349/200000)), ((704613/1000000),(22469/31250)), ((701663/1000000),(22431/31250)), ((701663/1000000),(22469/31250)), ((78307/100000),(167667/200000)), ((145069/1000000),(2123/8000)), ((263757/1000000),(64131/200000)), ((137523/500000),(6623/12500)), ((151229/200000),(859667/1000000)), ((453011/500000),1), ((193411/500000),(402951/1000000)), ((161857/1000000),(371073/1000000)), ((117681/125000),1)]

def box0 : Box := [((31/251),(195261/500000)), ((92869/250000),(31657/55000)), ((440271/1000000),(220/251)), ((438997/1000000),(220/251)), ((460347/1000000),(220/251)), ((304739/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((42179/125000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(195261/500000)⟩, ⟨0,1,true,(92869/250000)⟩, ⟨0,5,true,(304739/500000)⟩, ⟨1,11,true,(42179/125000)⟩, ⟨2,3,true,(424563/1000000)⟩, ⟨3,2,true,(440271/1000000)⟩, ⟨4,3,true,(438997/1000000)⟩, ⟨5,4,true,(460347/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(195261/500000)), ((92869/250000),(31657/55000)), ((533051/1000000),(827479/1000000)), ((536597/1000000),(220/251)), ((460347/1000000),(220/251)), ((304739/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((818921/1000000),1), ((42179/125000),(31657/55000)), ((31/251),(539653/1000000)), ((583853/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(539653/1000000)⟩, ⟨5,13,true,(583853/1000000)⟩, ⟨6,2,true,(533051/1000000)⟩, ⟨7,3,true,(485397/1000000)⟩, ⟨7,10,true,(719549/1000000)⟩, ⟨8,2,false,(827479/1000000)⟩, ⟨8,3,true,(536597/1000000)⟩, ⟨8,10,true,(818921/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(195261/500000)), ((92869/250000),(31657/55000)), ((533051/1000000),(827479/1000000)), ((536597/1000000),(818693/1000000)), ((460347/1000000),(220/251)), ((304739/500000),(220/251)), ((6223/50000),(407739/500000)), ((101973/500000),(9588/15625)), ((31/251),(220/251)), ((31/251),(220/251)), ((818921/1000000),1), ((42179/125000),(31657/55000)), ((31/251),(127757/250000)), ((77061/100000),1)]
def cutGroup2 : List Cut := [⟨9,3,false,(818693/1000000)⟩, ⟨10,13,true,(770147/1000000)⟩, ⟨11,13,true,(77061/100000)⟩, ⟨12,7,true,(101973/500000)⟩, ⟨13,6,false,(407739/500000)⟩, ⟨14,7,false,(9588/15625)⟩, ⟨14,12,false,(127757/250000)⟩, ⟨15,6,true,(6223/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(195261/500000)), ((92869/250000),(31657/55000)), ((533051/1000000),(827479/1000000)), ((536597/1000000),(818693/1000000)), ((460347/1000000),(220/251)), ((304739/500000),(220/251)), ((6223/50000),(99009/200000)), ((101973/500000),(291093/500000)), ((24157/125000),(172469/250000)), ((295147/1000000),(220/251)), ((818921/1000000),1), ((42179/125000),(31657/55000)), ((31/251),(127757/250000)), ((77061/100000),1)]
def cutGroup3 : List Cut := [⟨16,6,false,(99009/200000)⟩, ⟨16,7,false,(298241/500000)⟩, ⟨17,9,true,(295147/1000000)⟩, ⟨18,8,false,(410211/500000)⟩, ⟨19,8,true,(24157/125000)⟩, ⟨20,8,false,(141759/200000)⟩, ⟨21,7,false,(291093/500000)⟩, ⟨22,8,false,(172469/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((101973/500000),(195261/500000)), ((92869/250000),(31657/55000)), ((304809/500000),(827479/1000000)), ((536597/1000000),(818693/1000000)), ((460347/1000000),(827479/1000000)), ((304739/500000),(220/251)), ((6223/50000),(335549/1000000)), ((101973/500000),(77827/200000)), ((24157/125000),(161721/250000)), ((652199/1000000),(220/251)), ((818921/1000000),1), ((42179/125000),(31657/55000)), ((31/251),(127757/250000)), ((77061/100000),1)]
def cutGroup4 : List Cut := [⟨23,9,true,(652199/1000000)⟩, ⟨24,7,false,(254743/500000)⟩, ⟨25,7,false,(77827/200000)⟩, ⟨26,6,false,(335549/1000000)⟩, ⟨27,8,false,(161721/250000)⟩, ⟨28,4,false,(827479/1000000)⟩, ⟨29,0,true,(101973/500000)⟩, ⟨29,2,true,(304809/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((101973/500000),(195261/500000)), ((92869/250000),(33681/62500)), ((304809/500000),(403379/500000)), ((28783/50000),(403379/500000)), ((28783/50000),(403379/500000)), ((304739/500000),(863887/1000000)), ((6223/50000),(335549/1000000)), ((101973/500000),(77827/200000)), ((24157/125000),(161721/250000)), ((652199/1000000),(220/251)), ((818921/1000000),1), ((42179/125000),(31657/55000)), ((140921/1000000),(127757/250000)), ((77061/100000),1)]
def cutGroup5 : List Cut := [⟨30,2,false,(403379/500000)⟩, ⟨30,3,true,(28783/50000)⟩, ⟨31,4,false,(403379/500000)⟩, ⟨32,5,false,(863887/1000000)⟩, ⟨33,12,true,(140921/1000000)⟩, ⟨34,3,false,(403379/500000)⟩, ⟨34,4,true,(28783/50000)⟩, ⟨35,1,false,(33681/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((106827/500000),(170787/500000)), ((86469/200000),(33681/62500)), ((304809/500000),(403379/500000)), ((295931/500000),(403379/500000)), ((588127/1000000),(403379/500000)), ((81307/125000),(860629/1000000)), ((6223/50000),(335549/1000000)), ((101973/500000),(77827/200000)), ((24157/125000),(161721/250000)), ((652199/1000000),(220/251)), ((818921/1000000),1), ((42179/125000),(31657/55000)), ((140921/1000000),(127757/250000)), ((78427/100000),1)]
def cutGroup6 : List Cut := [⟨35,3,true,(295931/500000)⟩, ⟨36,5,true,(81307/125000)⟩, ⟨37,4,true,(588127/1000000)⟩, ⟨37,13,true,(78427/100000)⟩, ⟨38,5,false,(860629/1000000)⟩, ⟨39,0,true,(106827/500000)⟩, ⟨0,0,false,(170787/500000)⟩, ⟨0,1,true,(86469/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((106827/500000),(170787/500000)), ((86469/200000),(33681/62500)), ((304809/500000),(392471/500000)), ((122509/200000),(403379/500000)), ((588127/1000000),(403379/500000)), ((732709/1000000),(860629/1000000)), ((6223/50000),(335549/1000000)), ((101973/500000),(77827/200000)), ((24157/125000),(161721/250000)), ((652199/1000000),(220/251)), ((453011/500000),1), ((374317/1000000),(56853/100000)), ((28749/200000),(4313/10000)), ((78427/100000),1)]
def cutGroup7 : List Cut := [⟨0,5,true,(732709/1000000)⟩, ⟨1,11,true,(374317/1000000)⟩, ⟨5,12,false,(4313/10000)⟩, ⟨40,12,true,(28749/200000)⟩, ⟨8,2,false,(392471/500000)⟩, ⟨8,3,true,(122509/200000)⟩, ⟨8,10,true,(453011/500000)⟩, ⟨8,11,false,(56853/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((106827/500000),(170787/500000)), ((86469/200000),(33681/62500)), ((83917/125000),(392471/500000)), ((122509/200000),(22431/31250)), ((588127/1000000),(806453/1000000)), ((732709/1000000),(859667/1000000)), ((6223/50000),(335549/1000000)), ((50639/200000),(77827/200000)), ((24157/125000),(161721/250000)), ((652199/1000000),(220/251)), ((453011/500000),1), ((374317/1000000),(556387/1000000)), ((28749/200000),(4313/10000)), ((895671/1000000),1)]
def cutGroup8 : List Cut := [⟨9,3,false,(22431/31250)⟩, ⟨41,4,false,(806453/1000000)⟩, ⟨41,11,false,(556387/1000000)⟩, ⟨10,13,true,(440441/500000)⟩, ⟨11,5,false,(859667/1000000)⟩, ⟨11,13,true,(895671/1000000)⟩, ⟨42,7,true,(50639/200000)⟩, ⟨12,2,true,(83917/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((106827/500000),(170787/500000)), ((86469/200000),(33681/62500)), ((83917/125000),(392471/500000)), ((122509/200000),(22431/31250)), ((588127/1000000),(806453/1000000)), ((732709/1000000),(859667/1000000)), ((145069/1000000),(335549/1000000)), ((263757/1000000),(77827/200000)), ((137523/500000),(289453/500000)), ((652199/1000000),(859667/1000000)), ((453011/500000),1), ((374317/1000000),(556387/1000000)), ((28749/200000),(411297/1000000)), ((895671/1000000),1)]
def cutGroup9 : List Cut := [⟨12,7,true,(263757/1000000)⟩, ⟨14,12,false,(411297/1000000)⟩, ⟨15,6,true,(145069/1000000)⟩, ⟨43,9,false,(859667/1000000)⟩, ⟨19,8,true,(112629/500000)⟩, ⟨20,8,false,(638371/1000000)⟩, ⟨22,8,false,(289453/500000)⟩, ⟨44,8,true,(137523/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3979/15625),(170787/500000)), ((86469/200000),(33681/62500)), ((83917/125000),(392471/500000)), ((122509/200000),(22431/31250)), ((588127/1000000),(392471/500000)), ((732709/1000000),(859667/1000000)), ((145069/1000000),(2123/8000)), ((263757/1000000),(64131/200000)), ((137523/500000),(6623/12500)), ((151229/200000),(859667/1000000)), ((453011/500000),1), ((193411/500000),(556387/1000000)), ((28749/200000),(411297/1000000)), ((895671/1000000),1)]
def cutGroup10 : List Cut := [⟨23,9,true,(151229/200000)⟩, ⟨24,7,false,(187407/500000)⟩, ⟨25,0,true,(3979/15625)⟩, ⟨25,7,false,(64131/200000)⟩, ⟨25,11,true,(193411/500000)⟩, ⟨26,6,false,(2123/8000)⟩, ⟨27,8,false,(6623/12500)⟩, ⟨28,4,false,(392471/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((263757/1000000),(170787/500000)), ((86469/200000),(256337/500000)), ((704613/1000000),(22469/31250)), ((701663/1000000),(22431/31250)), ((588127/1000000),(22469/31250)), ((732709/1000000),(859667/1000000)), ((145069/1000000),(2123/8000)), ((263757/1000000),(64131/200000)), ((137523/500000),(6623/12500)), ((151229/200000),(859667/1000000)), ((453011/500000),1), ((193411/500000),(402951/1000000)), ((28749/200000),(5091/12500)), ((895671/1000000),1)]
def cutGroup11 : List Cut := [⟨29,0,true,(263757/1000000)⟩, ⟨29,1,false,(256337/500000)⟩, ⟨29,2,true,(704613/1000000)⟩, ⟨30,2,false,(22469/31250)⟩, ⟨30,3,true,(701663/1000000)⟩, ⟨30,11,false,(402951/1000000)⟩, ⟨31,4,false,(22469/31250)⟩, ⟨45,12,false,(5091/12500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((35073/125000),(5299/15625)), ((86469/200000),(96349/200000)), ((704613/1000000),(22469/31250)), ((701663/1000000),(22431/31250)), ((701663/1000000),(22469/31250)), ((78307/100000),(167667/200000)), ((145069/1000000),(2123/8000)), ((263757/1000000),(64131/200000)), ((137523/500000),(6623/12500)), ((151229/200000),(859667/1000000)), ((453011/500000),1), ((193411/500000),(402951/1000000)), ((161857/1000000),(371073/1000000)), ((895671/1000000),1)]
def cutGroup12 : List Cut := [⟨32,5,false,(167667/200000)⟩, ⟨32,12,false,(371073/1000000)⟩, ⟨33,12,true,(161857/1000000)⟩, ⟨34,4,true,(701663/1000000)⟩, ⟨35,1,false,(96349/200000)⟩, ⟨36,5,true,(78307/100000)⟩, ⟨46,0,true,(35073/125000)⟩, ⟨37,0,false,(5299/15625)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨37,13,true,(117681/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  exact coordinate_false p hs hstate34

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmpp
