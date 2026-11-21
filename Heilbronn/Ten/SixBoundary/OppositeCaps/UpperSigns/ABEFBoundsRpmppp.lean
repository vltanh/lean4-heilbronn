module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/EF route BoundsRpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmppp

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

open UpperSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb1 := (Bracket.fact (6,0,9) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (5,6,8) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (6,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (1,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,0,3) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,4) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb7 := (Bracket.fact (7,0,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb8 := (Bracket.fact (6,9,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb9 := (Bracket.fact (3,6,5) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb10 := (Bracket.fact (6,2,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb11 := (Bracket.fact (7,2,1) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb12 := (Bracket.fact (4,6,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb13 := (Bracket.fact (6,8,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (8,4,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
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
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C6

namespace C7
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    signed_clause hs C6.terms (by
      have h := p.upper_area.1
      norm_num [C6.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.2
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [44, 19, 43, 22, 1], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 1, [33, 22, 31, 25, 6], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 2, [57, 29, 25, 60, 55, 31, 6], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 3, [47, 30, 26, 49, 45, 35, 6], ⟨areaIndex (2,4,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 4, [63, 57, 0], ⟨areaIndex (0,2,4), true, (290239/1000000)⟩⟩, ⟨.polynomial 5, [4, 46, 27], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 6, [30], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [18, 3, 60, 66, 63, 52, 37], ⟨areaIndex (3,6,8), true, (121099/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,8), true, (121099/1000000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,2,4), true, (290239/1000000)⟩, ⟨areaIndex (2,4,6), true, (104239/1000000)⟩, ⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [17, 44, 56, 67, 62, 51, 6], ⟨areaIndex (4,1,6), true, (74943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [18, 45, 57, 68, 61, 8, 27], ⟨areaIndex (4,6,7), true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [19, 46, 58, 69, 59, 48, 22], ⟨areaIndex (1,6,7), true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [19, 33, 62, 63, 22, 21], ⟨areaIndex (0,2,7), false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,1, false⟩, [20, 34, 63, 64, 72, 19, 18], ⟨areaIndex (2,1,7), false, (370407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [20, 4, 52, 9, 53, 33, 29], ⟨areaIndex (5,6,9), true, (124807/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [1, 3, 51, 53, 61, 46, 45], ⟨areaIndex (3,4,6), true, (26921/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 6, 42, 0, 76, 10, 75], ⟨areaIndex (0,2,6), true, (118441/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,6), true, (118441/1000000)⟩, ⟨areaIndex (3,4,6), true, (26921/200000)⟩, ⟨areaIndex (5,6,9), true, (124807/1000000)⟩, ⟨areaIndex (2,1,7), false, (370407/500000)⟩, ⟨areaIndex (0,2,7), false, (597/1000)⟩, ⟨areaIndex (1,6,7), true, (123053/1000000)⟩, ⟨areaIndex (4,6,7), true, (96337/1000000)⟩, ⟨areaIndex (4,1,6), true, (74943/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [9, 7, 43, 1, 49, 19], ⟨areaIndex (3,5,6), false, (35331/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 34, 36, 39, 70, 14, 67], ⟨areaIndex (0,6,7), true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [19, 35, 37, 40, 12, 61], ⟨areaIndex (2,4,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [20, 36, 38, 41, 26, 25], ⟨areaIndex (2,1,7), false, (72887/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [21, 37, 39, 42, 50, 48, 46], ⟨areaIndex (3,7,8), true, (123053/1000000)⟩⟩, ⟨.polynomial 7, [78, 69, 13], ⟨areaIndex (0,3,8), true, (307099/1000000)⟩⟩, ⟨.polynomial 8, [3, 63, 44], ⟨areaIndex (2,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 9, [65, 58, 9], ⟨areaIndex (2,5,9), true, (310807/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,9), true, (310807/1000000)⟩, ⟨areaIndex (2,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,3,8), true, (307099/1000000)⟩, ⟨areaIndex (3,7,8), true, (123053/1000000)⟩, ⟨areaIndex (2,1,7), false, (72887/100000)⟩, ⟨areaIndex (2,4,7), true, (1828/15625)⟩, ⟨areaIndex (0,6,7), true, (18963/200000)⟩, ⟨areaIndex (3,5,6), false, (35331/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 10, [63, 61, 13], ⟨areaIndex (2,1,7), true, (309053/1000000)⟩⟩, ⟨.polynomial 11, [52, 50, 14], ⟨areaIndex (3,1,7), true, (309053/1000000)⟩⟩, ⟨.polynomial 12, [53, 18, 39], ⟨areaIndex (3,1,8), true, (307099/1000000)⟩⟩, ⟨.polynomial 13, [49, 17, 42], ⟨areaIndex (4,5,6), true, (282337/1000000)⟩⟩, ⟨.polynomial 14, [61, 1, 58, 57, 21], ⟨areaIndex (3,5,8), true, (2147/20000)⟩⟩, ⟨.polynomial 0, [6, 48, 72, 51, 30], ⟨areaIndex (2,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 2, [85, 57, 2, 88, 83, 59, 23], ⟨areaIndex (0,5,6), true, (2543/20000)⟩⟩, ⟨.polynomial 3, [8, 58, 3, 77, 73, 63, 34], ⟨areaIndex (2,4,6), true, (53569/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,4,6), true, (53569/500000)⟩, ⟨areaIndex (0,5,6), true, (2543/20000)⟩, ⟨areaIndex (2,4,7), true, (117531/1000000)⟩, ⟨areaIndex (3,5,8), true, (2147/20000)⟩, ⟨areaIndex (4,5,6), true, (282337/1000000)⟩, ⟨areaIndex (3,1,8), true, (307099/1000000)⟩, ⟨areaIndex (3,1,7), true, (309053/1000000)⟩, ⟨areaIndex (2,1,7), true, (309053/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 4, [16, 85, 0], ⟨areaIndex (0,2,4), true, (318579/1000000)⟩⟩, ⟨.polynomial 5, [3, 74, 55], ⟨areaIndex (2,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 15, [68, 22], ⟨areaIndex (0,7,9), true, (116181/1000000)⟩⟩, ⟨.polynomial 16, [7, 18], ⟨areaIndex (3,4,5), true, (126321/1000000)⟩⟩, ⟨.polynomial 17, [10, 38], ⟨areaIndex (1,7,8), true, (503/5000)⟩⟩, ⟨.polynomial 18, [1], ⟨areaIndex (3,5,1), false, (873679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [26, 75, 20, 22, 16, 83, 17], ⟨areaIndex (3,6,8), true, (66157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [48, 75, 87, 23, 93, 82, 37], ⟨areaIndex (4,1,6), true, (150799/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), true, (150799/1000000)⟩, ⟨areaIndex (3,6,8), true, (66157/500000)⟩, ⟨areaIndex (3,5,1), false, (873679/1000000)⟩, ⟨areaIndex (1,7,8), true, (503/5000)⟩, ⟨areaIndex (3,4,5), true, (126321/1000000)⟩, ⟨areaIndex (0,7,9), true, (116181/1000000)⟩, ⟨areaIndex (2,4,5), true, (303531/1000000)⟩, ⟨areaIndex (0,2,4), true, (318579/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 76, 88, 24, 92, 10, 58], ⟨areaIndex (4,6,7), true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [50, 77, 89, 25, 90, 16, 4], ⟨areaIndex (1,6,7), true, (2023/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [22, 0, 79, 81, 89, 74, 73], ⟨areaIndex (3,4,6), true, (135287/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [23, 1, 80, 82, 19, 59, 57], ⟨areaIndex (5,6,9), true, (131689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [37, 4, 71, 1, 105, 11, 104], ⟨areaIndex (0,2,6), true, (7631/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [38, 5, 72, 2, 9, 7], ⟨areaIndex (3,5,6), false, (14049/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 63, 65, 68, 99, 15, 96], ⟨areaIndex (0,6,7), true, (98517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [48, 64, 66, 69, 13, 90], ⟨areaIndex (2,4,7), true, (58809/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,7), true, (58809/500000)⟩, ⟨areaIndex (0,6,7), true, (98517/1000000)⟩, ⟨areaIndex (3,5,6), false, (14049/25000)⟩, ⟨areaIndex (0,2,6), true, (7631/62500)⟩, ⟨areaIndex (5,6,9), true, (131689/1000000)⟩, ⟨areaIndex (3,4,6), true, (135287/1000000)⟩, ⟨areaIndex (1,6,7), true, (2023/15625)⟩, ⟨areaIndex (4,6,7), true, (96963/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [49, 65, 67, 70, 78, 19, 21], ⟨areaIndex (3,7,8), true, (129911/1000000)⟩⟩, ⟨.polynomial 7, [106, 97, 10], ⟨areaIndex (0,3,8), true, (159157/500000)⟩⟩, ⟨.polynomial 8, [2, 91, 72], ⟨areaIndex (2,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 9, [93, 86, 7], ⟨areaIndex (2,5,9), true, (317689/1000000)⟩⟩, ⟨.polynomial 10, [91, 89, 10], ⟨areaIndex (2,1,7), true, (19717/62500)⟩⟩, ⟨.polynomial 11, [80, 78, 11], ⟨areaIndex (3,1,7), true, (19717/62500)⟩⟩, ⟨.polynomial 12, [81, 15, 67], ⟨areaIndex (3,1,8), true, (159157/500000)⟩⟩, ⟨.polynomial 13, [77, 14, 70], ⟨areaIndex (4,5,6), true, (282963/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,6), true, (282963/1000000)⟩, ⟨areaIndex (3,1,8), true, (159157/500000)⟩, ⟨areaIndex (3,1,7), true, (19717/62500)⟩, ⟨areaIndex (2,1,7), true, (19717/62500)⟩, ⟨areaIndex (2,5,9), true, (317689/1000000)⟩, ⟨areaIndex (2,4,5), true, (151809/500000)⟩, ⟨areaIndex (0,3,8), true, (159157/500000)⟩, ⟨areaIndex (3,7,8), true, (129911/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [20, 1, 86, 85, 49], ⟨areaIndex (3,5,8), true, (55257/500000)⟩⟩, ⟨.polynomial 0, [6, 76, 100, 79, 58], ⟨areaIndex (2,4,7), true, (1838/15625)⟩⟩, ⟨.polynomial 2, [113, 85, 2, 116, 111, 87, 51], ⟨areaIndex (0,5,6), true, (12723/100000)⟩⟩, ⟨.polynomial 3, [8, 86, 3, 105, 101, 91, 21], ⟨areaIndex (2,4,6), true, (107617/1000000)⟩⟩, ⟨.polynomial 19, [89, 78, 5, 82, 3, 79, 60], ⟨areaIndex (3,4,7), true, (94541/1000000)⟩⟩, ⟨.polynomial 4, [16, 114, 1], ⟨areaIndex (0,2,4), true, (322713/1000000)⟩⟩, ⟨.polynomial 5, [4, 103, 84], ⟨areaIndex (2,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 16, [7, 17], ⟨areaIndex (3,4,5), true, (31881/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,5), true, (31881/250000)⟩, ⟨areaIndex (2,4,5), true, (18977/62500)⟩, ⟨areaIndex (0,2,4), true, (322713/1000000)⟩, ⟨areaIndex (3,4,7), true, (94541/1000000)⟩, ⟨areaIndex (2,4,6), true, (107617/1000000)⟩, ⟨areaIndex (0,5,6), true, (12723/100000)⟩, ⟨areaIndex (2,4,7), true, (1838/15625)⟩, ⟨areaIndex (3,5,8), true, (55257/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [10, 66], ⟨areaIndex (1,7,8), true, (10269/100000)⟩⟩, ⟨.polynomial 18, [1], ⟨areaIndex (3,5,1), false, (218119/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [54, 103, 19, 21, 16, 111, 17], ⟨areaIndex (3,6,8), true, (4239/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 103, 115, 22, 121, 110, 65], ⟨areaIndex (4,1,6), true, (15093/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 104, 116, 23, 120, 10, 86], ⟨areaIndex (4,6,7), true, (96979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 105, 117, 24, 118, 16, 4], ⟨areaIndex (1,6,7), true, (131001/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [50, 0, 107, 109, 117, 102, 9], ⟨areaIndex (3,4,6), true, (135483/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [51, 1, 108, 110, 19, 87, 85], ⟨areaIndex (5,6,9), true, (133383/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,6,9), true, (133383/1000000)⟩, ⟨areaIndex (3,4,6), true, (135483/1000000)⟩, ⟨areaIndex (1,6,7), true, (131001/1000000)⟩, ⟨areaIndex (4,6,7), true, (96979/1000000)⟩, ⟨areaIndex (4,1,6), true, (15093/100000)⟩, ⟨areaIndex (3,6,8), true, (4239/31250)⟩, ⟨areaIndex (3,5,1), false, (218119/250000)⟩, ⟨areaIndex (1,7,8), true, (10269/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [65, 4, 99, 1, 133, 10, 132], ⟨areaIndex (0,2,6), true, (12263/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [66, 5, 100, 2, 9, 7], ⟨areaIndex (3,5,6), false, (11217/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 91, 93, 96, 127, 15, 124], ⟨areaIndex (0,6,7), true, (9853/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [76, 92, 94, 97, 12, 118], ⟨areaIndex (2,4,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [77, 93, 95, 98, 106, 19, 21], ⟨areaIndex (3,7,8), true, (26447/200000)⟩⟩, ⟨.polynomial 7, [134, 125, 10], ⟨areaIndex (0,3,8), true, (20103/62500)⟩⟩, ⟨.polynomial 8, [2, 119, 100], ⟨areaIndex (2,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 9, [121, 114, 7], ⟨areaIndex (2,5,9), true, (319383/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,9), true, (319383/1000000)⟩, ⟨areaIndex (2,4,5), true, (60727/200000)⟩, ⟨areaIndex (0,3,8), true, (20103/62500)⟩, ⟨areaIndex (3,7,8), true, (26447/200000)⟩, ⟨areaIndex (2,4,7), true, (23527/200000)⟩, ⟨areaIndex (0,6,7), true, (9853/100000)⟩, ⟨areaIndex (3,5,6), false, (11217/20000)⟩, ⟨areaIndex (0,2,6), true, (12263/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [119, 117, 10], ⟨areaIndex (2,1,7), true, (317001/1000000)⟩⟩, ⟨.polynomial 11, [108, 106, 11], ⟨areaIndex (3,1,7), true, (317001/1000000)⟩⟩, ⟨.polynomial 12, [109, 15, 95], ⟨areaIndex (3,1,8), true, (20103/62500)⟩⟩, ⟨.polynomial 13, [105, 14, 98], ⟨areaIndex (4,5,6), true, (282979/1000000)⟩⟩, ⟨.polynomial 14, [20, 1, 114, 113, 77], ⟨areaIndex (3,5,8), true, (55817/500000)⟩⟩, ⟨.polynomial 2, [140, 112, 1, 143, 138, 114, 78], ⟨areaIndex (0,5,6), true, (1988/15625)⟩⟩, ⟨.polynomial 3, [7, 113, 2, 132, 128, 118, 20], ⟨areaIndex (2,4,6), true, (107769/1000000)⟩⟩, ⟨.polynomial 19, [116, 105, 4, 109, 2, 106, 87], ⟨areaIndex (3,4,7), true, (19007/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,7), true, (19007/200000)⟩, ⟨areaIndex (2,4,6), true, (107769/1000000)⟩, ⟨areaIndex (0,5,6), true, (1988/15625)⟩, ⟨areaIndex (3,5,8), true, (55817/500000)⟩, ⟨areaIndex (4,5,6), true, (282979/1000000)⟩, ⟨areaIndex (3,1,8), true, (20103/62500)⟩, ⟨areaIndex (3,1,7), true, (317001/1000000)⟩, ⟨areaIndex (2,1,7), true, (317001/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [15, 141, 1], ⟨areaIndex (0,2,4), true, (323399/1000000)⟩⟩, ⟨.polynomial 16, [5, 15], ⟨areaIndex (3,4,5), true, (63919/500000)⟩⟩, ⟨.polynomial 17, [8, 92], ⟨areaIndex (1,7,8), true, (25797/250000)⟩⟩, ⟨.polynomial 18, [1], ⟨areaIndex (3,5,1), false, (436081/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [80, 129, 17, 19, 14, 137, 15], ⟨areaIndex (3,6,8), true, (136677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [102, 129, 141, 20, 147, 136, 91], ⟨areaIndex (4,1,6), true, (150949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [103, 130, 142, 21, 146, 18, 112], ⟨areaIndex (4,6,7), true, (4849/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [104, 131, 143, 22, 144, 14, 4], ⟨areaIndex (1,6,7), true, (131363/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,7), true, (131363/1000000)⟩, ⟨areaIndex (4,6,7), true, (4849/50000)⟩, ⟨areaIndex (4,1,6), true, (150949/1000000)⟩, ⟨areaIndex (3,6,8), true, (136677/1000000)⟩, ⟨areaIndex (3,5,1), false, (436081/500000)⟩, ⟨areaIndex (1,7,8), true, (25797/250000)⟩, ⟨areaIndex (3,4,5), true, (63919/500000)⟩, ⟨areaIndex (0,2,4), true, (323399/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [76, 0, 133, 135, 143, 128, 8], ⟨areaIndex (3,4,6), true, (67773/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [77, 1, 134, 136, 17, 113, 111], ⟨areaIndex (5,6,9), true, (669/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [91, 4, 125, 1, 159, 9, 158], ⟨areaIndex (0,2,6), true, (61359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [92, 5, 126, 2, 9, 7], ⟨areaIndex (3,5,6), false, (560579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [101, 117, 119, 122, 153, 14, 150], ⟨areaIndex (0,6,7), true, (98531/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [102, 118, 120, 123, 131, 16, 18], ⟨areaIndex (3,7,8), true, (66477/500000)⟩⟩, ⟨.polynomial 7, [159, 150, 9], ⟨areaIndex (0,3,8), true, (322677/1000000)⟩⟩, ⟨.polynomial 9, [145, 138, 5], ⟨areaIndex (2,5,9), true, (1599/5000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,9), true, (1599/5000)⟩, ⟨areaIndex (0,3,8), true, (322677/1000000)⟩, ⟨areaIndex (3,7,8), true, (66477/500000)⟩, ⟨areaIndex (0,6,7), true, (98531/1000000)⟩, ⟨areaIndex (3,5,6), false, (560579/1000000)⟩, ⟨areaIndex (0,2,6), true, (61359/500000)⟩, ⟨areaIndex (5,6,9), true, (669/5000)⟩, ⟨areaIndex (3,4,6), true, (67773/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [143, 141, 8], ⟨areaIndex (2,1,7), true, (317363/1000000)⟩⟩, ⟨.polynomial 11, [132, 130, 9], ⟨areaIndex (3,1,7), true, (317363/1000000)⟩⟩, ⟨.polynomial 12, [133, 13, 119], ⟨areaIndex (3,1,8), true, (322677/1000000)⟩⟩, ⟨.polynomial 13, [129, 12, 122], ⟨areaIndex (4,5,6), true, (14149/50000)⟩⟩, ⟨.polynomial 14, [18, 1, 138, 137, 101], ⟨areaIndex (3,5,8), true, (111957/1000000)⟩⟩, ⟨.polynomial 3, [30, 136, 1, 155, 151, 141, 17], ⟨areaIndex (2,4,6), true, (3369/31250)⟩⟩, ⟨.polynomial 19, [139, 128, 3, 132, 1, 129, 110], ⟨areaIndex (3,4,7), true, (19037/200000)⟩⟩, ⟨.polynomial 4, [12, 164, 1], ⟨areaIndex (0,2,4), true, (161763/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,4), true, (161763/500000)⟩, ⟨areaIndex (3,4,7), true, (19037/200000)⟩, ⟨areaIndex (2,4,6), true, (3369/31250)⟩, ⟨areaIndex (3,5,8), true, (111957/1000000)⟩, ⟨areaIndex (4,5,6), true, (14149/50000)⟩, ⟨areaIndex (3,1,8), true, (322677/1000000)⟩, ⟨areaIndex (3,1,7), true, (317363/1000000)⟩, ⟨areaIndex (2,1,7), true, (317363/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [4, 12], ⟨areaIndex (3,4,5), true, (127913/1000000)⟩⟩, ⟨.polynomial 17, [7, 115], ⟨areaIndex (1,7,8), true, (20661/200000)⟩⟩, ⟨.polynomial 18, [1], ⟨areaIndex (3,5,1), false, (872087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [103, 152, 14, 16, 12, 160, 13], ⟨areaIndex (3,6,8), true, (136991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [125, 152, 164, 17, 170, 159, 114], ⟨areaIndex (4,1,6), true, (18869/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [126, 153, 165, 18, 166, 12, 3], ⟨areaIndex (1,6,7), true, (16431/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [98, 0, 155, 157, 165, 150, 7], ⟨areaIndex (3,4,6), true, (67783/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [99, 1, 156, 158, 15, 135, 133], ⟨areaIndex (5,6,9), true, (66951/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,9), true, (66951/500000)⟩, ⟨areaIndex (3,4,6), true, (67783/500000)⟩, ⟨areaIndex (1,6,7), true, (16431/125000)⟩, ⟨areaIndex (4,1,6), true, (18869/125000)⟩, ⟨areaIndex (3,6,8), true, (136991/1000000)⟩, ⟨areaIndex (3,5,1), false, (872087/1000000)⟩, ⟨areaIndex (1,7,8), true, (20661/200000)⟩, ⟨areaIndex (3,4,5), true, (127913/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [113, 3, 147, 1, 181, 8, 180], ⟨areaIndex (0,2,6), true, (61367/500000)⟩⟩, ⟨.polynomial 9, [163, 156, 1], ⟨areaIndex (2,5,9), true, (159951/500000)⟩⟩, ⟨.polynomial 10, [161, 159, 4], ⟨areaIndex (2,1,7), true, (39681/125000)⟩⟩, ⟨.polynomial 11, [150, 148, 5], ⟨areaIndex (3,1,7), true, (39681/125000)⟩⟩, ⟨.polynomial 12, [151, 8, 137], ⟨areaIndex (3,1,8), true, (322991/1000000)⟩⟩, ⟨.polynomial 14, [12, 0, 155, 154, 118], ⟨areaIndex (3,5,8), true, (56023/500000)⟩⟩, ⟨.polynomial 3, [47, 153, 18, 172, 168, 158, 11], ⟨areaIndex (2,4,6), true, (107817/1000000)⟩⟩, ⟨.polynomial 19, [156, 145, 2, 149, 1, 146, 127], ⟨areaIndex (3,4,7), true, (95229/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,7), true, (95229/1000000)⟩, ⟨areaIndex (2,4,6), true, (107817/1000000)⟩, ⟨areaIndex (3,5,8), true, (56023/500000)⟩, ⟨areaIndex (3,1,8), true, (322991/1000000)⟩, ⟨areaIndex (3,1,7), true, (39681/125000)⟩, ⟨areaIndex (2,1,7), true, (39681/125000)⟩, ⟨areaIndex (2,5,9), true, (159951/500000)⟩, ⟨areaIndex (0,2,6), true, (61367/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 4, [7, 181, 1], ⟨areaIndex (0,2,4), true, (323551/1000000)⟩⟩, ⟨.polynomial 17, [5, 131], ⟨areaIndex (1,7,8), true, (103333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [139, 166, 178, 9, 184, 173, 128], ⟨areaIndex (4,1,6), true, (150953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [140, 167, 179, 10, 180, 8, 1], ⟨areaIndex (1,6,7), true, (32867/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [112, 0, 169, 171, 179, 164, 4], ⟨areaIndex (3,4,6), true, (135571/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [113, 1, 170, 172, 11, 149, 147], ⟨areaIndex (5,6,9), true, (66963/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [127, 3, 161, 1, 195, 5, 194], ⟨areaIndex (0,2,6), true, (61369/500000)⟩⟩, ⟨.polynomial 9, [177, 170, 1], ⟨areaIndex (2,5,9), true, (159963/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,5,9), true, (159963/500000)⟩, ⟨areaIndex (0,2,6), true, (61369/500000)⟩, ⟨areaIndex (5,6,9), true, (66963/500000)⟩, ⟨areaIndex (3,4,6), true, (135571/1000000)⟩, ⟨areaIndex (1,6,7), true, (32867/250000)⟩, ⟨areaIndex (4,1,6), true, (150953/1000000)⟩, ⟨areaIndex (1,7,8), true, (103333/1000000)⟩, ⟨areaIndex (0,2,4), true, (323551/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 10, [175, 173, 4], ⟨areaIndex (2,1,7), true, (79367/250000)⟩⟩, ⟨.polynomial 11, [164, 162, 5], ⟨areaIndex (3,1,7), true, (79367/250000)⟩⟩, ⟨.polynomial 17, [0, 140], ⟨areaIndex (1,7,8), true, (5167/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [148, 175, 187, 4, 188, 2, 0], ⟨areaIndex (1,6,7), true, (131473/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [120, 0, 177, 179, 4, 156, 154], ⟨areaIndex (5,6,9), true, (33483/250000)⟩⟩, ⟨.polynomial 9, [183, 176, 0], ⟨areaIndex (2,5,9), true, (79983/250000)⟩⟩, ⟨.polynomial 10, [181, 179, 2], ⟨areaIndex (2,1,7), true, (317473/1000000)⟩⟩, ⟨.polynomial 11, [170, 168, 3], ⟨areaIndex (3,1,7), true, (317473/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,1,7), true, (317473/1000000)⟩, ⟨areaIndex (2,1,7), true, (317473/1000000)⟩, ⟨areaIndex (2,5,9), true, (79983/250000)⟩, ⟨areaIndex (5,6,9), true, (33483/250000)⟩, ⟨areaIndex (1,6,7), true, (131473/1000000)⟩, ⟨areaIndex (1,7,8), true, (5167/50000)⟩, ⟨areaIndex (3,1,7), true, (79367/250000)⟩, ⟨areaIndex (2,1,7), true, (79367/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [0, 146], ⟨areaIndex (1,7,8), true, (103341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [154, 181, 193, 10, 194, 2, 0], ⟨areaIndex (1,6,7), true, (65737/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [126, 0, 183, 185, 4, 162, 160], ⟨areaIndex (5,6,9), true, (66967/500000)⟩⟩, ⟨.polynomial 9, [189, 182, 0], ⟨areaIndex (2,5,9), true, (159967/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,9), true, (159967/500000)⟩, ⟨areaIndex (5,6,9), true, (66967/500000)⟩, ⟨areaIndex (1,6,7), true, (65737/500000)⟩, ⟨areaIndex (1,7,8), true, (103341/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-159967/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-150953/1000000),[])]
def factor4 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-116181/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-279/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state18, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (2,5,9), true, (159967/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((159967/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (150953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((150953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,9), true, (116181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((116181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((410241/1000000),(220/251)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(556561/1000000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(334469/500000)), ((31/251),(309651/500000)), ((31/251),(220/251)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(556561/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(556561/1000000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,13,true,(611627/1000000)⟩, ⟨3,7,false,(362771/500000)⟩, ⟨4,9,true,(258709/500000)⟩, ⟨5,7,false,(309651/500000)⟩, ⟨6,6,false,(334469/500000)⟩, ⟨7,6,true,(43301/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,8,true,(188057/1000000)⟩, ⟨9,8,true,(372203/1000000)⟩, ⟨10,8,true,(383893/1000000)⟩, ⟨5,7,false,(241291/500000)⟩, ⟨6,6,false,(627797/1000000)⟩, ⟨11,8,true,(410241/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state18, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAPR hBFP hBPS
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
  exact coordinate_bounds p hs hstate18


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  exact Stage0.phaseOne_box p hc hEHP hEHQ hAPR hBFP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmppp
