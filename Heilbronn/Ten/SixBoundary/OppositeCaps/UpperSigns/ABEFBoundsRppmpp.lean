module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/EF route BoundsRppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRppmpp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (5,6,8) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (6,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (1,6,8) true) :: tb2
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
  have hf4 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb5 := (Bracket.fact (3,6,5) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb6 := (Bracket.fact (6,2,1) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb8 := (Bracket.fact (6,8,2) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb9 := (Bracket.fact (7,8,2) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,9,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb12 := (Bracket.fact (6,9,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb13 := (Bracket.fact (6,9,4) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb14 := (Bracket.fact (7,9,4) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht14 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb15 := (Bracket.fact (4,0,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb16 := (Bracket.fact (2,5,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb17 := (Bracket.fact (8,0,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (1,8,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (6,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 37, 21], ⟨areaIndex (2,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [59, 39, 56, 44, 13], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [54, 31, 52, 32, 3], ⟨areaIndex (0,3,4), true, (9161/31250)⟩⟩, ⟨.polynomial 3, [1, 32, 43, 33, 4], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 4, [61, 25, 51, 42, 11], ⟨areaIndex (2,4,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [2, 26, 52, 35, 12], ⟨areaIndex (3,4,7), true, (121921/1000000)⟩⟩, ⟨.polynomial 6, [2, 26, 44, 35, 9], ⟨areaIndex (2,4,8), true, (107961/1000000)⟩⟩, ⟨.polynomial 7, [62, 37, 55, 5, 12], ⟨areaIndex (0,3,1), true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,1), true, (107401/1000000)⟩, ⟨areaIndex (2,4,8), true, (107961/1000000)⟩, ⟨areaIndex (3,4,7), true, (121921/1000000)⟩, ⟨areaIndex (2,4,7), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (0,3,4), true, (9161/31250)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,1,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 30, 46, 35, 11], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [39, 53, 29, 60, 38, 55, 10], ⟨areaIndex (0,4,6), true, (71839/500000)⟩⟩, ⟨.polynomial 10, [58, 44, 31, 66, 57, 46, 16], ⟨areaIndex (0,1,7), true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [41, 44, 33, 52, 38, 6, 10], ⟨areaIndex (3,4,6), true, (29447/200000)⟩⟩, ⟨.polynomial 12, [61, 39, 36, 4, 2, 40, 15], ⟨areaIndex (0,5,6), true, (66681/500000)⟩⟩, ⟨.polynomial 13, [52, 40, 37, 11, 48, 43, 15], ⟨areaIndex (2,4,6), true, (34251/250000)⟩⟩, ⟨.polynomial 14, [70, 35, 48, 62, 67, 39, 19], ⟨areaIndex (0,5,7), true, (98519/1000000)⟩⟩, ⟨.polynomial 15, [53, 59, 63, 47, 70, 33, 27], ⟨areaIndex (1,6,8), true, (71839/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,8), true, (71839/500000)⟩, ⟨areaIndex (0,5,7), true, (98519/1000000)⟩, ⟨areaIndex (2,4,6), true, (34251/250000)⟩, ⟨areaIndex (0,5,6), true, (66681/500000)⟩, ⟨areaIndex (3,4,6), true, (29447/200000)⟩, ⟨areaIndex (0,1,7), true, (112813/1000000)⟩, ⟨areaIndex (0,4,6), true, (71839/500000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 6, 2], ⟨areaIndex (0,2,4), true, (186841/500000)⟩⟩, ⟨.polynomial 17, [68, 7, 5], ⟨areaIndex (0,3,4), true, (383913/1000000)⟩⟩, ⟨.polynomial 18, [65, 3, 41], ⟨areaIndex (0,4,5), true, (284519/1000000)⟩⟩, ⟨.polynomial 19, [66, 8, 40], ⟨areaIndex (0,4,1), true, (298813/1000000)⟩⟩, ⟨.polynomial 20, [11, 53, 34], ⟨areaIndex (2,1,7), true, (293401/1000000)⟩⟩, ⟨.polynomial 21, [48, 47, 5], ⟨areaIndex (3,1,8), true, (164839/500000)⟩⟩, ⟨.polynomial 22, [2, 30], ⟨areaIndex (0,5,1), true, (97267/1000000)⟩⟩, ⟨.polynomial 23, [19], ⟨areaIndex (2,3,1), true, (21567/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,1), true, (21567/200000)⟩, ⟨areaIndex (0,5,1), true, (97267/1000000)⟩, ⟨areaIndex (3,1,8), true, (164839/500000)⟩, ⟨areaIndex (2,1,7), true, (293401/1000000)⟩, ⟨areaIndex (0,4,1), true, (298813/1000000)⟩, ⟨areaIndex (0,4,5), true, (284519/1000000)⟩, ⟨areaIndex (0,3,4), true, (383913/1000000)⟩, ⟨areaIndex (0,2,4), true, (186841/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [37, 11, 15, 79, 75, 65, 54], ⟨areaIndex (3,6,8), true, (129931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [36, 58, 70, 80, 15, 5, 39], ⟨areaIndex (1,6,7), true, (128581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [36, 1, 71, 78, 7, 57, 47], ⟨areaIndex (4,1,6), true, (175263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [37, 2, 72, 79, 75, 22, 45], ⟨areaIndex (4,6,7), true, (12209/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [36, 50, 18, 76, 41, 40], ⟨areaIndex (0,2,7), false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [37, 51, 19, 77, 85, 35], ⟨areaIndex (2,1,7), false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [38, 52, 20, 78, 13, 61], ⟨areaIndex (3,4,7), true, (13313/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,7), true, (13313/100000)⟩, ⟨areaIndex (2,1,7), false, (1297/2000)⟩, ⟨areaIndex (0,2,7), false, (573089/1000000)⟩, ⟨areaIndex (4,6,7), true, (12209/125000)⟩, ⟨areaIndex (4,1,6), true, (175263/500000)⟩, ⟨areaIndex (1,6,7), true, (128581/1000000)⟩, ⟨areaIndex (3,6,8), true, (129931/1000000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [39, 53, 21, 79, 82, 61, 10], ⟨areaIndex (3,7,8), true, (36301/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 6, 66, 24, 29, 63, 1], ⟨areaIndex (3,4,6), true, (49021/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [3, 7, 67, 25, 74, 12, 1], ⟨areaIndex (3,6,8), true, (135587/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [4, 8, 68, 26, 28, 55, 52], ⟨areaIndex (4,6,8), true, (1533/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [39, 8, 63, 2, 94, 19, 91], ⟨areaIndex (0,2,6), true, (122781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [40, 9, 64, 3, 13, 75], ⟨areaIndex (2,1,6), true, (116761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [41, 10, 65, 4, 69, 40], ⟨areaIndex (3,5,6), false, (52483/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [42, 11, 66, 5, 43, 14], ⟨areaIndex (4,5,6), false, (454201/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,6), false, (454201/1000000)⟩, ⟨areaIndex (3,5,6), false, (52483/125000)⟩, ⟨areaIndex (2,1,6), true, (116761/1000000)⟩, ⟨areaIndex (0,2,6), true, (122781/1000000)⟩, ⟨areaIndex (4,6,8), true, (1533/12500)⟩, ⟨areaIndex (3,6,8), true, (135587/1000000)⟩, ⟨areaIndex (3,4,6), true, (49021/250000)⟩, ⟨areaIndex (3,7,8), true, (36301/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [43, 12, 67, 6, 43], ⟨areaIndex (4,1,6), false, (587411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [44, 13, 68, 7, 69, 66], ⟨areaIndex (5,1,6), true, (182837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 57, 13, 65, 22, 19, 88], ⟨areaIndex (0,1,7), true, (68029/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 16, 14, 64, 81, 29], ⟨areaIndex (2,4,7), true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 17, 15, 65, 74, 10], ⟨areaIndex (3,4,7), true, (146439/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [45, 58, 62, 66, 35, 91, 89], ⟨areaIndex (0,6,7), true, (99259/1000000)⟩⟩, ⟨.polynomial 25, [9, 36, 32], ⟨areaIndex (0,2,4), true, (403463/1000000)⟩⟩, ⟨.polynomial 26, [10, 34, 82], ⟨areaIndex (0,2,5), true, (349143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,5), true, (349143/1000000)⟩, ⟨areaIndex (0,2,4), true, (403463/1000000)⟩, ⟨areaIndex (0,6,7), true, (99259/1000000)⟩, ⟨areaIndex (3,4,7), true, (146439/1000000)⟩, ⟨areaIndex (2,4,7), true, (27417/200000)⟩, ⟨areaIndex (0,1,7), true, (68029/500000)⟩, ⟨areaIndex (5,1,6), true, (182837/1000000)⟩, ⟨areaIndex (4,1,6), false, (587411/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [11, 2, 81], ⟨areaIndex (0,2,7), true, (1969/6250)⟩⟩, ⟨.polynomial 28, [96, 6, 70], ⟨areaIndex (0,4,1), true, (161029/500000)⟩⟩, ⟨.polynomial 29, [6, 84, 73], ⟨areaIndex (2,4,5), true, (64617/200000)⟩⟩, ⟨.polynomial 0, [56, 7, 72], ⟨areaIndex (2,1,7), false, (64641/100000)⟩⟩, ⟨.polynomial 30, [87, 14, 10], ⟨areaIndex (2,5,1), true, (196299/500000)⟩⟩, ⟨.polynomial 31, [15, 86, 26], ⟨areaIndex (2,1,7), true, (169171/500000)⟩⟩, ⟨.polynomial 32, [81, 19, 38], ⟨areaIndex (3,1,8), true, (74453/200000)⟩⟩, ⟨.polynomial 33, [78, 26, 70], ⟨areaIndex (4,5,6), true, (35459/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,6), true, (35459/125000)⟩, ⟨areaIndex (3,1,8), true, (74453/200000)⟩, ⟨areaIndex (2,1,7), true, (169171/500000)⟩, ⟨areaIndex (2,5,1), true, (196299/500000)⟩, ⟨areaIndex (2,1,7), false, (64641/100000)⟩, ⟨areaIndex (2,4,5), true, (64617/200000)⟩, ⟨areaIndex (0,4,1), true, (161029/500000)⟩, ⟨areaIndex (0,2,7), true, (1969/6250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [114, 94, 111, 52, 68], ⟨areaIndex (2,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [0, 86, 97, 87, 58], ⟨areaIndex (2,3,4), true, (21621/200000)⟩⟩, ⟨.polynomial 6, [0, 78, 96, 87, 61], ⟨areaIndex (2,4,8), true, (108047/1000000)⟩⟩, ⟨.polynomial 7, [114, 89, 9, 2, 64], ⟨areaIndex (0,3,1), true, (56673/500000)⟩⟩, ⟨.polynomial 8, [3, 32, 98, 87, 63], ⟨areaIndex (2,1,6), true, (14607/125000)⟩⟩, ⟨.polynomial 34, [0, 108, 94, 11, 7, 51, 73], ⟨areaIndex (1,6,7), true, (12961/100000)⟩⟩, ⟨.polynomial 10, [12, 96, 83, 14, 109, 9, 68], ⟨areaIndex (0,1,7), true, (143381/1000000)⟩⟩, ⟨.polynomial 35, [83, 105, 8, 49, 92, 2, 66], ⟨areaIndex (2,6,8), true, (10019/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,6,8), true, (10019/100000)⟩, ⟨areaIndex (0,1,7), true, (143381/1000000)⟩, ⟨areaIndex (1,6,7), true, (12961/100000)⟩, ⟨areaIndex (2,1,6), true, (14607/125000)⟩, ⟨areaIndex (0,3,1), true, (56673/500000)⟩, ⟨areaIndex (2,4,8), true, (108047/1000000)⟩, ⟨areaIndex (2,3,4), true, (21621/200000)⟩, ⟨areaIndex (2,3,1), true, (108073/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [45, 91, 8, 4, 54, 92, 67], ⟨areaIndex (0,5,6), true, (34111/250000)⟩⟩, ⟨.polynomial 13, [14, 92, 9, 8, 100, 95, 67], ⟨areaIndex (2,4,6), true, (71447/500000)⟩⟩, ⟨.polynomial 36, [19, 93, 16, 108, 121, 32, 71], ⟨areaIndex (0,3,6), true, (48893/500000)⟩⟩, ⟨.polynomial 14, [19, 88, 101, 17, 18, 92, 72], ⟨areaIndex (0,5,7), true, (115609/1000000)⟩⟩, ⟨.polynomial 37, [10, 6, 98, 101, 11, 39, 73], ⟨areaIndex (3,6,7), true, (20333/200000)⟩⟩, ⟨.polynomial 15, [107, 113, 19, 5, 124, 33, 81], ⟨areaIndex (1,6,8), true, (4901/31250)⟩⟩, ⟨.polynomial 16, [33, 60, 4], ⟨areaIndex (0,2,4), true, (409353/1000000)⟩⟩, ⟨.polynomial 38, [4, 115, 36], ⟨areaIndex (0,3,8), true, (326373/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,8), true, (326373/1000000)⟩, ⟨areaIndex (0,2,4), true, (409353/1000000)⟩, ⟨areaIndex (1,6,8), true, (4901/31250)⟩, ⟨areaIndex (3,6,7), true, (20333/200000)⟩, ⟨areaIndex (0,5,7), true, (115609/1000000)⟩, ⟨areaIndex (0,3,6), true, (48893/500000)⟩, ⟨areaIndex (2,4,6), true, (71447/500000)⟩, ⟨areaIndex (0,5,6), true, (34111/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [119, 4, 95], ⟨areaIndex (0,4,5), true, (301609/1000000)⟩⟩, ⟨.polynomial 19, [120, 10, 94], ⟨areaIndex (0,4,1), true, (329381/1000000)⟩⟩, ⟨.polynomial 39, [101, 5, 12], ⟨areaIndex (3,1,7), true, (12971/40000)⟩⟩, ⟨.polynomial 21, [102, 40, 5], ⟨areaIndex (3,1,8), true, (385419/1000000)⟩⟩, ⟨.polynomial 22, [2, 84], ⟨areaIndex (0,5,1), true, (107217/1000000)⟩⟩, ⟨.polynomial 40, [21, 38], ⟨areaIndex (3,4,5), true, (83623/500000)⟩⟩, ⟨.polynomial 41, [50, 38], ⟨areaIndex (5,1,6), true, (12181/62500)⟩⟩, ⟨.polynomial 23, [21], ⟨areaIndex (2,3,1), true, (21621/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,1), true, (21621/200000)⟩, ⟨areaIndex (5,1,6), true, (12181/62500)⟩, ⟨areaIndex (3,4,5), true, (83623/500000)⟩, ⟨areaIndex (0,5,1), true, (107217/1000000)⟩, ⟨areaIndex (3,1,8), true, (385419/1000000)⟩, ⟨areaIndex (3,1,7), true, (12971/40000)⟩, ⟨areaIndex (0,4,1), true, (329381/1000000)⟩, ⟨areaIndex (0,4,5), true, (301609/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 42, [2], ⟨areaIndex (3,5,1), false, (416377/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [51, 114, 35, 44, 9, 121, 48], ⟨areaIndex (3,6,8), true, (28411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [91, 0, 126, 15, 8, 112, 102], ⟨areaIndex (4,1,6), true, (44811/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 1, 127, 16, 130, 38, 100], ⟨areaIndex (4,6,7), true, (50817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [93, 2, 128, 17, 21, 9, 97], ⟨areaIndex (1,6,7), true, (71401/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [92, 106, 22, 132, 13, 114, 9], ⟨areaIndex (3,7,8), true, (157939/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [34, 1, 119, 25, 28, 116, 41], ⟨areaIndex (3,4,6), true, (6229/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [35, 2, 120, 26, 127, 11, 1], ⟨areaIndex (3,6,8), true, (14681/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,8), true, (14681/100000)⟩, ⟨areaIndex (3,4,6), true, (6229/31250)⟩, ⟨areaIndex (3,7,8), true, (157939/1000000)⟩, ⟨areaIndex (1,6,7), true, (71401/500000)⟩, ⟨areaIndex (4,6,7), true, (50817/500000)⟩, ⟨areaIndex (4,1,6), true, (44811/125000)⟩, ⟨areaIndex (3,6,8), true, (28411/200000)⟩, ⟨areaIndex (3,5,1), false, (416377/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [36, 3, 121, 27, 29, 108, 105], ⟨areaIndex (4,6,8), true, (30771/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [92, 6, 116, 2, 147, 18, 144], ⟨areaIndex (0,2,6), true, (63283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [93, 7, 117, 3, 10, 128], ⟨areaIndex (2,1,6), true, (117851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [94, 8, 118, 4, 13, 10], ⟨areaIndex (3,5,6), false, (96513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [95, 9, 119, 5, 96, 67], ⟨areaIndex (4,5,6), false, (453203/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [96, 10, 120, 6, 96], ⟨areaIndex (4,1,6), false, (584167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 109, 10, 117, 20, 17, 140], ⟨areaIndex (0,1,7), true, (28939/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 116, 133, 29], ⟨areaIndex (2,4,7), true, (143491/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,7), true, (143491/1000000)⟩, ⟨areaIndex (0,1,7), true, (28939/200000)⟩, ⟨areaIndex (4,1,6), false, (584167/1000000)⟩, ⟨areaIndex (4,5,6), false, (453203/1000000)⟩, ⟨areaIndex (3,5,6), false, (96513/250000)⟩, ⟨areaIndex (2,1,6), true, (117851/1000000)⟩, ⟨areaIndex (0,2,6), true, (63283/500000)⟩, ⟨areaIndex (4,6,8), true, (30771/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 117, 126, 9], ⟨areaIndex (3,4,7), true, (38119/250000)⟩⟩, ⟨.polynomial 25, [7, 87, 31], ⟨areaIndex (0,2,4), true, (206569/500000)⟩⟩, ⟨.polynomial 26, [8, 33, 133], ⟨areaIndex (0,2,5), true, (35601/100000)⟩⟩, ⟨.polynomial 27, [9, 53, 132], ⟨areaIndex (0,2,7), true, (12753/40000)⟩⟩, ⟨.polynomial 28, [147, 5, 121], ⟨areaIndex (0,4,1), true, (66139/200000)⟩⟩, ⟨.polynomial 29, [5, 135, 124], ⟨areaIndex (2,4,5), true, (329491/1000000)⟩⟩, ⟨.polynomial 0, [107, 6, 123], ⟨areaIndex (2,1,7), false, (160001/250000)⟩⟩, ⟨.polynomial 30, [138, 12, 24], ⟨areaIndex (2,5,1), true, (405747/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,1), true, (405747/1000000)⟩, ⟨areaIndex (2,1,7), false, (160001/250000)⟩, ⟨areaIndex (2,4,5), true, (329491/1000000)⟩, ⟨areaIndex (0,4,1), true, (66139/200000)⟩, ⟨areaIndex (0,2,7), true, (12753/40000)⟩, ⟨areaIndex (0,2,5), true, (35601/100000)⟩, ⟨areaIndex (0,2,4), true, (206569/500000)⟩, ⟨areaIndex (3,4,7), true, (38119/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [131, 16, 34], ⟨areaIndex (3,1,8), true, (198321/500000)⟩⟩, ⟨.polynomial 33, [128, 21, 120], ⟨areaIndex (4,5,6), true, (143817/500000)⟩⟩, ⟨.polynomial 1, [164, 144, 161, 48, 118], ⟨areaIndex (2,3,1), true, (108109/1000000)⟩⟩, ⟨.polynomial 3, [0, 136, 147, 137, 108], ⟨areaIndex (2,3,4), true, (10811/100000)⟩⟩, ⟨.polynomial 7, [163, 138, 7, 1, 113], ⟨areaIndex (0,3,1), true, (4577/40000)⟩⟩, ⟨.polynomial 8, [2, 26, 147, 136, 112], ⟨areaIndex (2,1,6), true, (117853/1000000)⟩⟩, ⟨.polynomial 9, [140, 154, 130, 43, 139, 156, 111], ⟨areaIndex (0,4,6), true, (145613/1000000)⟩⟩, ⟨.polynomial 10, [10, 145, 132, 12, 158, 7, 117], ⟨areaIndex (0,1,7), true, (147243/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,1,7), true, (147243/1000000)⟩, ⟨areaIndex (0,4,6), true, (145613/1000000)⟩, ⟨areaIndex (2,1,6), true, (117853/1000000)⟩, ⟨areaIndex (0,3,1), true, (4577/40000)⟩, ⟨areaIndex (2,3,4), true, (10811/100000)⟩, ⟨areaIndex (2,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,5,6), true, (143817/500000)⟩, ⟨areaIndex (3,1,8), true, (198321/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [132, 154, 7, 46, 141, 2, 115], ⟨areaIndex (2,6,8), true, (26693/250000)⟩⟩, ⟨.polynomial 12, [40, 140, 7, 4, 2, 141, 116], ⟨areaIndex (0,5,6), true, (140061/1000000)⟩⟩, ⟨.polynomial 13, [12, 141, 8, 7, 149, 144, 33], ⟨areaIndex (2,4,6), true, (75821/500000)⟩⟩, ⟨.polynomial 36, [17, 142, 14, 157, 170, 28, 120], ⟨areaIndex (0,3,6), true, (100073/1000000)⟩⟩, ⟨.polynomial 14, [17, 137, 150, 15, 16, 141, 121], ⟨areaIndex (0,5,7), true, (117787/1000000)⟩⟩, ⟨.polynomial 43, [9, 38, 147, 152, 10, 11, 122], ⟨areaIndex (3,5,6), true, (133153/1000000)⟩⟩, ⟨.polynomial 37, [10, 33, 148, 151, 11, 34, 123], ⟨areaIndex (3,6,7), true, (51893/500000)⟩⟩, ⟨.polynomial 15, [157, 163, 18, 6, 174, 30, 131], ⟨areaIndex (1,6,8), true, (161301/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,6,8), true, (161301/1000000)⟩, ⟨areaIndex (3,6,7), true, (51893/500000)⟩, ⟨areaIndex (3,5,6), true, (133153/1000000)⟩, ⟨areaIndex (0,5,7), true, (117787/1000000)⟩, ⟨areaIndex (0,3,6), true, (100073/1000000)⟩, ⟨areaIndex (2,4,6), true, (75821/500000)⟩, ⟨areaIndex (0,5,6), true, (140061/1000000)⟩, ⟨areaIndex (2,6,8), true, (26693/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [30, 9, 5], ⟨areaIndex (0,2,4), true, (423821/1000000)⟩⟩, ⟨.polynomial 38, [5, 165, 33], ⟨areaIndex (0,3,8), true, (339883/1000000)⟩⟩, ⟨.polynomial 18, [169, 5, 145], ⟨areaIndex (0,4,5), true, (303787/1000000)⟩⟩, ⟨.polynomial 19, [170, 11, 144], ⟨areaIndex (0,4,1), true, (333243/1000000)⟩⟩, ⟨.polynomial 20, [14, 157, 39], ⟨areaIndex (2,1,7), true, (70731/200000)⟩⟩, ⟨.polynomial 39, [152, 6, 40], ⟨areaIndex (3,1,7), true, (84897/250000)⟩⟩, ⟨.polynomial 21, [153, 38, 6], ⟨areaIndex (3,1,8), true, (401111/1000000)⟩⟩, ⟨.polynomial 40, [21, 35], ⟨areaIndex (3,4,5), true, (11193/62500)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,5), true, (11193/62500)⟩, ⟨areaIndex (3,1,8), true, (401111/1000000)⟩, ⟨areaIndex (3,1,7), true, (84897/250000)⟩, ⟨areaIndex (2,1,7), true, (70731/200000)⟩, ⟨areaIndex (0,4,1), true, (333243/1000000)⟩, ⟨areaIndex (0,4,5), true, (303787/1000000)⟩, ⟨areaIndex (0,3,8), true, (339883/1000000)⟩, ⟨areaIndex (0,2,4), true, (423821/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [45, 35], ⟨areaIndex (5,1,6), true, (24959/125000)⟩⟩, ⟨.polynomial 23, [21], ⟨areaIndex (2,3,1), true, (10811/100000)⟩⟩, ⟨.polynomial 42, [2], ⟨areaIndex (3,5,1), false, (51307/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [101, 164, 85, 41, 9, 171, 45], ⟨areaIndex (3,6,8), true, (29481/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [141, 0, 176, 16, 8, 162, 152], ⟨areaIndex (4,1,6), true, (71989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [142, 1, 177, 17, 180, 36, 150], ⟨areaIndex (4,6,7), true, (102609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [143, 2, 178, 18, 22, 8, 147], ⟨areaIndex (1,6,7), true, (73367/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [142, 156, 23, 182, 13, 164, 8], ⟨areaIndex (3,7,8), true, (80773/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,7,8), true, (80773/500000)⟩, ⟨areaIndex (1,6,7), true, (73367/500000)⟩, ⟨areaIndex (4,6,7), true, (102609/1000000)⟩, ⟨areaIndex (4,1,6), true, (71989/200000)⟩, ⟨areaIndex (3,6,8), true, (29481/200000)⟩, ⟨areaIndex (3,5,1), false, (51307/62500)⟩, ⟨areaIndex (2,3,1), true, (10811/100000)⟩, ⟨areaIndex (5,1,6), true, (24959/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [141, 157, 11, 40, 6, 139], ⟨areaIndex (3,1,7), false, (628533/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [34, 2, 170, 27, 29, 167, 40], ⟨areaIndex (3,4,6), true, (25177/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [35, 3, 171, 28, 178, 11, 2], ⟨areaIndex (3,6,8), true, (75197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [142, 6, 166, 1, 197, 18, 194], ⟨areaIndex (0,2,6), true, (128101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [143, 7, 167, 2, 10, 178], ⟨areaIndex (2,1,6), true, (118033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [144, 8, 168, 3, 13, 10], ⟨areaIndex (3,5,6), false, (377689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [145, 9, 169, 4, 146, 117], ⟨areaIndex (4,5,6), false, (452561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [146, 10, 170, 5, 146], ⟨areaIndex (4,1,6), false, (582079/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,6), false, (582079/1000000)⟩, ⟨areaIndex (4,5,6), false, (452561/1000000)⟩, ⟨areaIndex (3,5,6), false, (377689/1000000)⟩, ⟨areaIndex (2,1,6), true, (118033/1000000)⟩, ⟨areaIndex (0,2,6), true, (128101/1000000)⟩, ⟨areaIndex (3,6,8), true, (75197/500000)⟩, ⟨areaIndex (3,4,6), true, (25177/125000)⟩, ⟨areaIndex (3,1,7), false, (628533/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 25, 171, 173, 164, 161], ⟨areaIndex (4,6,8), true, (123713/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 166, 183, 30], ⟨areaIndex (2,4,7), true, (73283/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 167, 176, 8], ⟨areaIndex (3,4,7), true, (154519/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [147, 160, 164, 168, 36, 193, 191], ⟨areaIndex (0,6,7), true, (49749/500000)⟩⟩, ⟨.polynomial 25, [8, 37, 33], ⟨areaIndex (0,2,4), true, (106339/250000)⟩⟩, ⟨.polynomial 26, [9, 35, 184], ⟨areaIndex (0,2,5), true, (180581/500000)⟩⟩, ⟨.polynomial 27, [10, 2, 183], ⟨areaIndex (0,2,7), true, (320599/1000000)⟩⟩, ⟨.polynomial 29, [5, 185, 174], ⟨areaIndex (2,4,5), true, (166283/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,5), true, (166283/500000)⟩, ⟨areaIndex (0,2,7), true, (320599/1000000)⟩, ⟨areaIndex (0,2,5), true, (180581/500000)⟩, ⟨areaIndex (0,2,4), true, (106339/250000)⟩, ⟨areaIndex (0,6,7), true, (49749/500000)⟩, ⟨areaIndex (3,4,7), true, (154519/1000000)⟩, ⟨areaIndex (2,4,7), true, (73283/500000)⟩, ⟨areaIndex (4,6,8), true, (123713/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [157, 6, 173], ⟨areaIndex (2,1,7), false, (636929/1000000)⟩⟩, ⟨.polynomial 30, [188, 12, 24], ⟨areaIndex (2,5,1), true, (82141/200000)⟩⟩, ⟨.polynomial 31, [13, 187, 19], ⟨areaIndex (2,1,7), true, (357767/1000000)⟩⟩, ⟨.polynomial 44, [37, 182, 26], ⟨areaIndex (3,5,1), true, (17033/40000)⟩⟩, ⟨.polynomial 32, [183, 17, 36], ⟨areaIndex (3,1,8), true, (80939/200000)⟩⟩, ⟨.polynomial 33, [180, 23, 172], ⟨areaIndex (4,5,6), true, (288609/1000000)⟩⟩, ⟨.polynomial 7, [213, 188, 34, 28, 163], ⟨areaIndex (0,3,1), true, (114739/1000000)⟩⟩, ⟨.polynomial 45, [0, 178, 204, 189, 166], ⟨areaIndex (3,1,9), true, (19977/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,1,9), true, (19977/200000)⟩, ⟨areaIndex (0,3,1), true, (114739/1000000)⟩, ⟨areaIndex (4,5,6), true, (288609/1000000)⟩, ⟨areaIndex (3,1,8), true, (80939/200000)⟩, ⟨areaIndex (3,5,1), true, (17033/40000)⟩, ⟨areaIndex (2,1,7), true, (357767/1000000)⟩, ⟨areaIndex (2,5,1), true, (82141/200000)⟩, ⟨areaIndex (2,1,7), false, (636929/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [190, 176, 0, 185, 29], ⟨areaIndex (4,1,9), true, (93649/1000000)⟩⟩, ⟨.polynomial 9, [191, 205, 181, 45, 190, 207, 162], ⟨areaIndex (0,4,6), true, (73269/500000)⟩⟩, ⟨.polynomial 10, [38, 196, 183, 12, 209, 8, 168], ⟨areaIndex (0,1,7), true, (148949/1000000)⟩⟩, ⟨.polynomial 35, [183, 205, 6, 48, 192, 22, 166], ⟨areaIndex (2,6,8), true, (112143/1000000)⟩⟩, ⟨.polynomial 12, [41, 191, 6, 5, 2, 8, 167], ⟨areaIndex (0,5,6), true, (70603/500000)⟩⟩, ⟨.polynomial 13, [13, 192, 7, 35, 200, 195, 34], ⟨areaIndex (2,4,6), true, (77153/500000)⟩⟩, ⟨.polynomial 36, [17, 193, 42, 208, 221, 28, 171], ⟨areaIndex (0,3,6), true, (101861/1000000)⟩⟩, ⟨.polynomial 14, [17, 188, 201, 43, 16, 192, 172], ⟨areaIndex (0,5,7), true, (59427/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,7), true, (59427/500000)⟩, ⟨areaIndex (0,3,6), true, (101861/1000000)⟩, ⟨areaIndex (2,4,6), true, (77153/500000)⟩, ⟨areaIndex (0,5,6), true, (70603/500000)⟩, ⟨areaIndex (2,6,8), true, (112143/1000000)⟩, ⟨areaIndex (0,1,7), true, (148949/1000000)⟩, ⟨areaIndex (0,4,6), true, (73269/500000)⟩, ⟨areaIndex (4,1,9), true, (93649/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 43, [60, 39, 198, 203, 38, 10, 173], ⟨areaIndex (3,5,6), true, (66931/500000)⟩⟩, ⟨.polynomial 37, [61, 34, 199, 202, 39, 35, 174], ⟨areaIndex (3,6,7), true, (104391/1000000)⟩⟩, ⟨.polynomial 15, [208, 214, 46, 6, 225, 25, 182], ⟨areaIndex (1,6,8), true, (82187/500000)⟩⟩, ⟨.polynomial 16, [31, 9, 5], ⟨areaIndex (0,2,4), true, (85789/200000)⟩⟩, ⟨.polynomial 38, [5, 216, 33], ⟨areaIndex (0,3,8), true, (69051/200000)⟩⟩, ⟨.polynomial 18, [220, 5, 196], ⟨areaIndex (0,4,5), true, (152427/500000)⟩⟩, ⟨.polynomial 19, [221, 11, 195], ⟨areaIndex (0,4,1), true, (334949/1000000)⟩⟩, ⟨.polynomial 47, [6, 202, 46], ⟨areaIndex (3,5,1), true, (213267/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,1), true, (213267/500000)⟩, ⟨areaIndex (0,4,1), true, (334949/1000000)⟩, ⟨areaIndex (0,4,5), true, (152427/500000)⟩, ⟨areaIndex (0,3,8), true, (69051/200000)⟩, ⟨areaIndex (0,2,4), true, (85789/200000)⟩, ⟨areaIndex (1,6,8), true, (82187/500000)⟩, ⟨areaIndex (3,6,7), true, (104391/1000000)⟩, ⟨areaIndex (3,5,6), true, (66931/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [203, 6, 41], ⟨areaIndex (3,1,7), true, (2753/8000)⟩⟩, ⟨.polynomial 21, [204, 38, 6], ⟨areaIndex (3,1,8), true, (50971/125000)⟩⟩, ⟨.polynomial 40, [20, 36], ⟨areaIndex (3,4,5), true, (36411/200000)⟩⟩, ⟨.polynomial 48, [21, 35], ⟨areaIndex (4,5,1), true, (15549/125000)⟩⟩, ⟨.polynomial 41, [47, 37], ⟨areaIndex (5,1,6), true, (20071/100000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (109451/125000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,5,1), false, (163589/200000)⟩⟩, ⟨.polynomial 42, [7], ⟨areaIndex (3,4,5), false, (286733/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,5), false, (286733/500000)⟩, ⟨areaIndex (3,5,1), false, (163589/200000)⟩, ⟨areaIndex (3,4,1), false, (109451/125000)⟩, ⟨areaIndex (5,1,6), true, (20071/100000)⟩, ⟨areaIndex (4,5,1), true, (15549/125000)⟩, ⟨areaIndex (3,4,5), true, (36411/200000)⟩, ⟨areaIndex (3,1,8), true, (50971/125000)⟩, ⟨areaIndex (3,1,7), true, (2753/8000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [193, 45, 228, 17, 9, 214, 204], ⟨areaIndex (4,1,6), true, (11271/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [194, 46, 229, 18, 232, 38, 202], ⟨areaIndex (4,6,7), true, (102939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [195, 47, 230, 19, 23, 9, 199], ⟨areaIndex (1,6,7), true, (74097/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [194, 208, 24, 234, 14, 216, 9], ⟨areaIndex (3,7,8), true, (163031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [193, 209, 33, 42, 58, 6], ⟨areaIndex (3,1,7), false, (312407/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [36, 2, 222, 48, 81, 219, 42], ⟨areaIndex (3,4,6), true, (202257/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 3, 223, 49, 230, 12, 2], ⟨areaIndex (3,6,8), true, (75969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 218, 1, 249, 19, 246], ⟨areaIndex (0,2,6), true, (128681/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,2,6), true, (128681/1000000)⟩, ⟨areaIndex (3,6,8), true, (75969/500000)⟩, ⟨areaIndex (3,4,6), true, (202257/1000000)⟩, ⟨areaIndex (3,1,7), false, (312407/500000)⟩, ⟨areaIndex (3,7,8), true, (163031/1000000)⟩, ⟨areaIndex (1,6,7), true, (74097/500000)⟩, ⟨areaIndex (4,6,7), true, (102939/1000000)⟩, ⟨areaIndex (4,1,6), true, (11271/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 7, 219, 2, 62, 230], ⟨areaIndex (2,1,6), true, (59121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 8, 220, 3, 14, 10], ⟨areaIndex (3,5,6), false, (187407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 9, 221, 4, 10, 169], ⟨areaIndex (4,5,6), false, (56347/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [13, 10, 222, 5, 13], ⟨areaIndex (4,1,6), false, (580351/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 26, 223, 225, 216, 213], ⟨areaIndex (4,6,8), true, (31019/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 218, 235, 31], ⟨areaIndex (2,4,7), true, (9239/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 219, 228, 8], ⟨areaIndex (3,4,7), true, (38877/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [199, 212, 216, 220, 37, 245, 243], ⟨areaIndex (0,6,7), true, (24903/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,6,7), true, (24903/250000)⟩, ⟨areaIndex (3,4,7), true, (38877/250000)⟩, ⟨areaIndex (2,4,7), true, (9239/62500)⟩, ⟨areaIndex (4,6,8), true, (31019/250000)⟩, ⟨areaIndex (4,1,6), false, (580351/1000000)⟩, ⟨areaIndex (4,5,6), false, (56347/125000)⟩, ⟨areaIndex (3,5,6), false, (187407/500000)⟩, ⟨areaIndex (2,1,6), true, (59121/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [8, 38, 34], ⟨areaIndex (0,2,4), true, (17181/40000)⟩⟩, ⟨.polynomial 26, [9, 36, 236], ⟨areaIndex (0,2,5), true, (362887/1000000)⟩⟩, ⟨.polynomial 27, [10, 2, 235], ⟨areaIndex (0,2,7), true, (321293/1000000)⟩⟩, ⟨.polynomial 29, [5, 237, 226], ⟨areaIndex (2,4,5), true, (5216/15625)⟩⟩, ⟨.polynomial 0, [209, 6, 225], ⟨areaIndex (2,1,7), false, (635671/1000000)⟩⟩, ⟨.polynomial 30, [240, 12, 24], ⟨areaIndex (2,5,1), true, (25747/62500)⟩⟩, ⟨.polynomial 31, [13, 239, 19], ⟨areaIndex (2,1,7), true, (89859/250000)⟩⟩, ⟨.polynomial 44, [38, 234, 26], ⟨areaIndex (3,5,1), true, (106893/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,1), true, (106893/250000)⟩, ⟨areaIndex (2,1,7), true, (89859/250000)⟩, ⟨areaIndex (2,5,1), true, (25747/62500)⟩, ⟨areaIndex (2,1,7), false, (635671/1000000)⟩, ⟨areaIndex (2,4,5), true, (5216/15625)⟩, ⟨areaIndex (0,2,7), true, (321293/1000000)⟩, ⟨areaIndex (0,2,5), true, (362887/1000000)⟩, ⟨areaIndex (0,2,4), true, (17181/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [235, 17, 37], ⟨areaIndex (3,1,8), true, (12791/31250)⟩⟩, ⟨.polynomial 33, [232, 23, 224], ⟨areaIndex (4,5,6), true, (288939/1000000)⟩⟩, ⟨.polynomial 7, [265, 240, 35, 80, 215], ⟨areaIndex (0,3,1), true, (2299/20000)⟩⟩, ⟨.polynomial 45, [0, 50, 256, 241, 218], ⟨areaIndex (3,1,9), true, (10001/100000)⟩⟩, ⟨.polynomial 46, [242, 228, 0, 32, 29], ⟨areaIndex (4,1,9), true, (23529/250000)⟩⟩, ⟨.polynomial 9, [243, 257, 233, 46, 242, 259, 214], ⟨areaIndex (0,4,6), true, (147261/1000000)⟩⟩, ⟨.polynomial 10, [39, 248, 235, 12, 261, 8, 220], ⟨areaIndex (0,1,7), true, (7479/50000)⟩⟩, ⟨.polynomial 35, [235, 257, 6, 49, 244, 22, 33], ⟨areaIndex (2,6,8), true, (114323/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,6,8), true, (114323/1000000)⟩, ⟨areaIndex (0,1,7), true, (7479/50000)⟩, ⟨areaIndex (0,4,6), true, (147261/1000000)⟩, ⟨areaIndex (4,1,9), true, (23529/250000)⟩, ⟨areaIndex (3,1,9), true, (10001/100000)⟩, ⟨areaIndex (0,3,1), true, (2299/20000)⟩, ⟨areaIndex (4,5,6), true, (288939/1000000)⟩, ⟨areaIndex (3,1,8), true, (12791/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 12, [42, 243, 6, 5, 2, 8, 34], ⟨areaIndex (0,5,6), true, (7111/50000)⟩⟩, ⟨.polynomial 13, [13, 244, 7, 87, 252, 247, 34], ⟨areaIndex (2,4,6), true, (155053/1000000)⟩⟩, ⟨.polynomial 36, [17, 245, 43, 260, 273, 28, 223], ⟨areaIndex (0,3,6), true, (51287/500000)⟩⟩, ⟨.polynomial 14, [17, 240, 253, 44, 16, 39, 224], ⟨areaIndex (0,5,7), true, (119641/1000000)⟩⟩, ⟨.polynomial 43, [112, 39, 250, 255, 90, 10, 225], ⟨areaIndex (3,5,6), true, (134031/1000000)⟩⟩, ⟨.polynomial 37, [113, 34, 251, 254, 91, 35, 226], ⟨areaIndex (3,6,7), true, (26153/250000)⟩⟩, ⟨.polynomial 15, [260, 266, 47, 6, 277, 25, 234], ⟨areaIndex (1,6,8), true, (82879/500000)⟩⟩, ⟨.polynomial 16, [31, 9, 5], ⟨areaIndex (0,2,4), true, (86199/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,4), true, (86199/200000)⟩, ⟨areaIndex (1,6,8), true, (82879/500000)⟩, ⟨areaIndex (3,6,7), true, (26153/250000)⟩, ⟨areaIndex (3,5,6), true, (134031/1000000)⟩, ⟨areaIndex (0,5,7), true, (119641/1000000)⟩, ⟨areaIndex (0,3,6), true, (51287/500000)⟩, ⟨areaIndex (2,4,6), true, (155053/1000000)⟩, ⟨areaIndex (0,5,6), true, (7111/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [5, 268, 33], ⟨areaIndex (0,3,8), true, (43439/125000)⟩⟩, ⟨.polynomial 18, [272, 5, 248], ⟨areaIndex (0,4,5), true, (305641/1000000)⟩⟩, ⟨.polynomial 19, [273, 11, 247], ⟨areaIndex (0,4,1), true, (16779/50000)⟩⟩, ⟨.polynomial 47, [6, 254, 46], ⟨areaIndex (3,5,1), true, (427741/1000000)⟩⟩, ⟨.polynomial 39, [255, 6, 41], ⟨areaIndex (3,1,7), true, (172903/500000)⟩⟩, ⟨.polynomial 21, [256, 38, 6], ⟨areaIndex (3,1,8), true, (51337/125000)⟩⟩, ⟨.polynomial 40, [20, 36], ⟨areaIndex (3,4,5), true, (7323/40000)⟩⟩, ⟨.polynomial 48, [21, 35], ⟨areaIndex (4,5,1), true, (125023/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,5,1), true, (125023/1000000)⟩, ⟨areaIndex (3,4,5), true, (7323/40000)⟩, ⟨areaIndex (3,1,8), true, (51337/125000)⟩, ⟨areaIndex (3,1,7), true, (172903/500000)⟩, ⟨areaIndex (3,5,1), true, (427741/1000000)⟩, ⟨areaIndex (0,4,1), true, (16779/50000)⟩, ⟨areaIndex (0,4,5), true, (305641/1000000)⟩, ⟨areaIndex (0,3,8), true, (43439/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [47, 37], ⟨areaIndex (5,1,6), true, (40349/200000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (874977/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,5,1), false, (32677/40000)⟩⟩, ⟨.polynomial 42, [7], ⟨areaIndex (3,4,5), false, (572259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [245, 45, 280, 17, 9, 266, 256], ⟨areaIndex (4,1,6), true, (360989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [246, 46, 281, 18, 284, 38, 254], ⟨areaIndex (4,6,7), true, (103099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [247, 47, 282, 19, 23, 9, 251], ⟨areaIndex (1,6,7), true, (74391/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [246, 260, 24, 286, 14, 268, 9], ⟨areaIndex (3,7,8), true, (20459/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,7,8), true, (20459/125000)⟩, ⟨areaIndex (1,6,7), true, (74391/500000)⟩, ⟨areaIndex (4,6,7), true, (103099/1000000)⟩, ⟨areaIndex (4,1,6), true, (360989/1000000)⟩, ⟨areaIndex (3,4,5), false, (572259/1000000)⟩, ⟨areaIndex (3,5,1), false, (32677/40000)⟩, ⟨areaIndex (3,4,1), false, (874977/1000000)⟩, ⟨areaIndex (5,1,6), true, (40349/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [245, 261, 33, 42, 110, 6], ⟨areaIndex (3,1,7), false, (623099/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [36, 2, 274, 48, 133, 271, 42], ⟨areaIndex (3,4,6), true, (202643/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 3, 275, 49, 282, 12, 2], ⟨areaIndex (3,6,8), true, (1221/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 270, 1, 301, 19, 298], ⟨areaIndex (0,2,6), true, (32231/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 7, 271, 2, 114, 282], ⟨areaIndex (2,1,6), true, (118367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 8, 272, 3, 14, 10], ⟨areaIndex (3,5,6), false, (186799/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 9, 273, 4, 10, 221], ⟨areaIndex (4,5,6), false, (44977/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [13, 10, 274, 5, 13], ⟨areaIndex (4,1,6), false, (289667/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,6), false, (289667/500000)⟩, ⟨areaIndex (4,5,6), false, (44977/100000)⟩, ⟨areaIndex (3,5,6), false, (186799/500000)⟩, ⟨areaIndex (2,1,6), true, (118367/1000000)⟩, ⟨areaIndex (0,2,6), true, (32231/250000)⟩, ⟨areaIndex (3,6,8), true, (1221/8000)⟩, ⟨areaIndex (3,4,6), true, (202643/1000000)⟩, ⟨areaIndex (3,1,7), false, (623099/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 26, 275, 277, 268, 265], ⟨areaIndex (4,6,8), true, (124227/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 270, 287, 31], ⟨areaIndex (2,4,7), true, (29679/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 271, 280, 8], ⟨areaIndex (3,4,7), true, (31207/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [251, 264, 268, 272, 37, 297, 295], ⟨areaIndex (0,6,7), true, (99701/1000000)⟩⟩, ⟨.polynomial 25, [8, 38, 34], ⟨areaIndex (0,2,4), true, (215619/500000)⟩⟩, ⟨.polynomial 26, [9, 36, 288], ⟨areaIndex (0,2,5), true, (22759/62500)⟩⟩, ⟨.polynomial 27, [10, 2, 287], ⟨areaIndex (0,2,7), true, (2573/8000)⟩⟩, ⟨.polynomial 29, [5, 289, 278], ⟨areaIndex (2,4,5), true, (66879/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,5), true, (66879/200000)⟩, ⟨areaIndex (0,2,7), true, (2573/8000)⟩, ⟨areaIndex (0,2,5), true, (22759/62500)⟩, ⟨areaIndex (0,2,4), true, (215619/500000)⟩, ⟨areaIndex (0,6,7), true, (99701/1000000)⟩, ⟨areaIndex (3,4,7), true, (31207/200000)⟩, ⟨areaIndex (2,4,7), true, (29679/200000)⟩, ⟨areaIndex (4,6,8), true, (124227/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [261, 6, 277], ⟨areaIndex (2,1,7), false, (6351/10000)⟩⟩, ⟨.polynomial 30, [292, 12, 24], ⟨areaIndex (2,5,1), true, (51639/125000)⟩⟩, ⟨.polynomial 31, [13, 291, 19], ⟨areaIndex (2,1,7), true, (360149/1000000)⟩⟩, ⟨.polynomial 44, [38, 286, 26], ⟨areaIndex (3,5,1), true, (53597/125000)⟩⟩, ⟨.polynomial 32, [287, 17, 37], ⟨areaIndex (3,1,8), true, (411383/1000000)⟩⟩, ⟨.polynomial 33, [284, 23, 276], ⟨areaIndex (4,5,6), true, (289099/1000000)⟩⟩, ⟨.polynomial 7, [317, 292, 35, 132, 267], ⟨areaIndex (0,3,1), true, (28757/250000)⟩⟩, ⟨.polynomial 45, [0, 50, 308, 293, 270], ⟨areaIndex (3,1,9), true, (100091/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,9), true, (100091/1000000)⟩, ⟨areaIndex (0,3,1), true, (28757/250000)⟩, ⟨areaIndex (4,5,6), true, (289099/1000000)⟩, ⟨areaIndex (3,1,8), true, (411383/1000000)⟩, ⟨areaIndex (3,5,1), true, (53597/125000)⟩, ⟨areaIndex (2,1,7), true, (360149/1000000)⟩, ⟨areaIndex (2,5,1), true, (51639/125000)⟩, ⟨areaIndex (2,1,7), false, (6351/10000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [294, 280, 0, 32, 29], ⟨areaIndex (4,1,9), true, (23581/250000)⟩⟩, ⟨.polynomial 9, [295, 309, 285, 46, 294, 311, 266], ⟨areaIndex (0,4,6), true, (147549/1000000)⟩⟩, ⟨.polynomial 10, [39, 300, 287, 12, 313, 8, 272], ⟨areaIndex (0,1,7), true, (14999/100000)⟩⟩, ⟨.polynomial 35, [287, 309, 6, 49, 296, 22, 33], ⟨areaIndex (2,6,8), true, (23027/200000)⟩⟩, ⟨.polynomial 12, [42, 295, 6, 5, 2, 8, 34], ⟨areaIndex (0,5,6), true, (142797/1000000)⟩⟩, ⟨.polynomial 13, [13, 296, 7, 139, 304, 299, 34], ⟨areaIndex (2,4,6), true, (38833/250000)⟩⟩, ⟨.polynomial 36, [17, 297, 43, 312, 325, 28, 275], ⟨areaIndex (0,3,6), true, (6429/62500)⟩⟩, ⟨.polynomial 14, [17, 292, 305, 44, 16, 39, 276], ⟨areaIndex (0,5,7), true, (3003/25000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,7), true, (3003/25000)⟩, ⟨areaIndex (0,3,6), true, (6429/62500)⟩, ⟨areaIndex (2,4,6), true, (38833/250000)⟩, ⟨areaIndex (0,5,6), true, (142797/1000000)⟩, ⟨areaIndex (2,6,8), true, (23027/200000)⟩, ⟨areaIndex (0,1,7), true, (14999/100000)⟩, ⟨areaIndex (0,4,6), true, (147549/1000000)⟩, ⟨areaIndex (4,1,9), true, (23581/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [164, 39, 302, 307, 142, 10, 277], ⟨areaIndex (3,5,6), true, (134179/1000000)⟩⟩, ⟨.polynomial 37, [165, 34, 303, 306, 143, 35, 278], ⟨areaIndex (3,6,7), true, (1636/15625)⟩⟩, ⟨.polynomial 15, [312, 318, 47, 6, 329, 25, 286], ⟨areaIndex (1,6,8), true, (83139/500000)⟩⟩, ⟨.polynomial 16, [31, 9, 5], ⟨areaIndex (0,2,4), true, (86361/200000)⟩⟩, ⟨.polynomial 38, [5, 320, 33], ⟨areaIndex (0,3,8), true, (348489/1000000)⟩⟩, ⟨.polynomial 18, [324, 5, 300], ⟨areaIndex (0,4,5), true, (7653/25000)⟩⟩, ⟨.polynomial 19, [325, 11, 299], ⟨areaIndex (0,4,1), true, (33599/100000)⟩⟩, ⟨.polynomial 47, [6, 306, 46], ⟨areaIndex (3,5,1), true, (107231/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,5,1), true, (107231/250000)⟩, ⟨areaIndex (0,4,1), true, (33599/100000)⟩, ⟨areaIndex (0,4,5), true, (7653/25000)⟩, ⟨areaIndex (0,3,8), true, (348489/1000000)⟩, ⟨areaIndex (0,2,4), true, (86361/200000)⟩, ⟨areaIndex (1,6,8), true, (83139/500000)⟩, ⟨areaIndex (3,6,7), true, (1636/15625)⟩, ⟨areaIndex (3,5,6), true, (134179/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 39, [307, 6, 41], ⟨areaIndex (3,1,7), true, (173243/500000)⟩⟩, ⟨.polynomial 21, [308, 38, 6], ⟨areaIndex (3,1,8), true, (411903/1000000)⟩⟩, ⟨.polynomial 40, [20, 36], ⟨areaIndex (3,4,5), true, (1147/6250)⟩⟩, ⟨.polynomial 48, [21, 35], ⟨areaIndex (4,5,1), true, (125379/1000000)⟩⟩, ⟨.polynomial 41, [47, 37], ⟨areaIndex (5,1,6), true, (202277/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (874621/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,5,1), false, (5103/6250)⟩⟩, ⟨.polynomial 42, [7], ⟨areaIndex (3,4,5), false, (142769/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,5), false, (142769/250000)⟩, ⟨areaIndex (3,5,1), false, (5103/6250)⟩, ⟨areaIndex (3,4,1), false, (874621/1000000)⟩, ⟨areaIndex (5,1,6), true, (202277/1000000)⟩, ⟨areaIndex (4,5,1), true, (125379/1000000)⟩, ⟨areaIndex (3,4,5), true, (1147/6250)⟩, ⟨areaIndex (3,1,8), true, (411903/1000000)⟩, ⟨areaIndex (3,1,7), true, (173243/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [297, 45, 332, 17, 9, 318, 308], ⟨areaIndex (4,1,6), true, (72233/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [298, 46, 333, 18, 336, 38, 306], ⟨areaIndex (4,6,7), true, (6449/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [299, 47, 334, 19, 23, 9, 303], ⟨areaIndex (1,6,7), true, (37267/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [298, 312, 24, 338, 14, 320, 9], ⟨areaIndex (3,7,8), true, (163941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [297, 313, 33, 42, 162, 6], ⟨areaIndex (3,1,7), false, (622271/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [36, 2, 326, 48, 185, 323, 42], ⟨areaIndex (3,4,6), true, (50709/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 3, 327, 49, 334, 12, 2], ⟨areaIndex (3,6,8), true, (152919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 322, 1, 353, 19, 350], ⟨areaIndex (0,2,6), true, (5161/40000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,2,6), true, (5161/40000)⟩, ⟨areaIndex (3,6,8), true, (152919/1000000)⟩, ⟨areaIndex (3,4,6), true, (50709/250000)⟩, ⟨areaIndex (3,1,7), false, (622271/1000000)⟩, ⟨areaIndex (3,7,8), true, (163941/1000000)⟩, ⟨areaIndex (1,6,7), true, (37267/250000)⟩, ⟨areaIndex (4,6,7), true, (6449/62500)⟩, ⟨areaIndex (4,1,6), true, (72233/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 7, 323, 2, 166, 334], ⟨areaIndex (2,1,6), true, (118437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 8, 324, 3, 14, 10], ⟨areaIndex (3,5,6), false, (5828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 9, 325, 4, 10, 273], ⟨areaIndex (4,5,6), false, (224439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [13, 10, 326, 5, 13], ⟨areaIndex (4,1,6), false, (115757/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 26, 327, 329, 320, 317], ⟨areaIndex (4,6,8), true, (15537/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 322, 339, 31], ⟨areaIndex (2,4,7), true, (148683/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 323, 332, 8], ⟨areaIndex (3,4,7), true, (39079/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [303, 316, 320, 324, 37, 349, 347], ⟨areaIndex (0,6,7), true, (99737/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,6,7), true, (99737/1000000)⟩, ⟨areaIndex (3,4,7), true, (39079/250000)⟩, ⟨areaIndex (2,4,7), true, (148683/1000000)⟩, ⟨areaIndex (4,6,8), true, (15537/125000)⟩, ⟨areaIndex (4,1,6), false, (115757/200000)⟩, ⟨areaIndex (4,5,6), false, (224439/500000)⟩, ⟨areaIndex (3,5,6), false, (5828/15625)⟩, ⟨areaIndex (2,1,6), true, (118437/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [8, 38, 34], ⟨areaIndex (0,2,4), true, (215953/500000)⟩⟩, ⟨.polynomial 26, [9, 36, 340], ⟨areaIndex (0,2,5), true, (182411/500000)⟩⟩, ⟨.polynomial 27, [10, 2, 339], ⟨areaIndex (0,2,7), true, (160881/500000)⟩⟩, ⟨.polynomial 29, [5, 341, 330], ⟨areaIndex (2,4,5), true, (334683/1000000)⟩⟩, ⟨.polynomial 0, [313, 6, 329], ⟨areaIndex (2,1,7), false, (158703/250000)⟩⟩, ⟨.polynomial 30, [344, 12, 24], ⟨areaIndex (2,5,1), true, (206857/500000)⟩⟩, ⟨.polynomial 31, [13, 343, 19], ⟨areaIndex (2,1,7), true, (72101/200000)⟩⟩, ⟨.polynomial 44, [38, 338, 26], ⟨areaIndex (3,5,1), true, (26841/62500)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,5,1), true, (26841/62500)⟩, ⟨areaIndex (2,1,7), true, (72101/200000)⟩, ⟨areaIndex (2,5,1), true, (206857/500000)⟩, ⟨areaIndex (2,1,7), false, (158703/250000)⟩, ⟨areaIndex (2,4,5), true, (334683/1000000)⟩, ⟨areaIndex (0,2,7), true, (160881/500000)⟩, ⟨areaIndex (0,2,5), true, (182411/500000)⟩, ⟨areaIndex (0,2,4), true, (215953/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [339, 17, 37], ⟨areaIndex (3,1,8), true, (412197/1000000)⟩⟩, ⟨.polynomial 33, [336, 23, 328], ⟨areaIndex (4,5,6), true, (9037/31250)⟩⟩, ⟨.polynomial 7, [369, 344, 35, 184, 319], ⟨areaIndex (0,3,1), true, (57539/500000)⟩⟩, ⟨.polynomial 45, [0, 50, 360, 345, 322], ⟨areaIndex (3,1,9), true, (100129/1000000)⟩⟩, ⟨.polynomial 46, [346, 332, 0, 32, 29], ⟨areaIndex (4,1,9), true, (11803/125000)⟩⟩, ⟨.polynomial 9, [347, 361, 337, 46, 346, 363, 318], ⟨areaIndex (0,4,6), true, (73833/500000)⟩⟩, ⟨.polynomial 10, [39, 352, 339, 12, 365, 8, 324], ⟨areaIndex (0,1,7), true, (75109/500000)⟩⟩, ⟨.polynomial 35, [339, 361, 6, 49, 348, 22, 33], ⟨areaIndex (2,6,8), true, (57733/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,6,8), true, (57733/500000)⟩, ⟨areaIndex (0,1,7), true, (75109/500000)⟩, ⟨areaIndex (0,4,6), true, (73833/500000)⟩, ⟨areaIndex (4,1,9), true, (11803/125000)⟩, ⟨areaIndex (3,1,9), true, (100129/1000000)⟩, ⟨areaIndex (0,3,1), true, (57539/500000)⟩, ⟨areaIndex (4,5,6), true, (9037/31250)⟩, ⟨areaIndex (3,1,8), true, (412197/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 12, [42, 347, 6, 5, 2, 8, 34], ⟨areaIndex (0,5,6), true, (71553/500000)⟩⟩, ⟨.polynomial 13, [13, 348, 7, 191, 356, 351, 34], ⟨areaIndex (2,4,6), true, (155461/1000000)⟩⟩, ⟨.polynomial 36, [17, 349, 43, 364, 377, 28, 327], ⟨areaIndex (0,3,6), true, (102999/1000000)⟩⟩, ⟨.polynomial 14, [17, 344, 357, 44, 16, 39, 328], ⟨areaIndex (0,5,7), true, (60193/500000)⟩⟩, ⟨.polynomial 43, [216, 39, 354, 359, 194, 10, 329], ⟨areaIndex (3,5,6), true, (26851/200000)⟩⟩, ⟨.polynomial 37, [217, 34, 355, 358, 195, 35, 330], ⟨areaIndex (3,6,7), true, (419/4000)⟩⟩, ⟨.polynomial 15, [364, 370, 47, 6, 381, 25, 338], ⟨areaIndex (1,6,8), true, (166517/1000000)⟩⟩, ⟨.polynomial 16, [31, 9, 5], ⟨areaIndex (0,2,4), true, (54019/125000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,2,4), true, (54019/125000)⟩, ⟨areaIndex (1,6,8), true, (166517/1000000)⟩, ⟨areaIndex (3,6,7), true, (419/4000)⟩, ⟨areaIndex (3,5,6), true, (26851/200000)⟩, ⟨areaIndex (0,5,7), true, (60193/500000)⟩, ⟨areaIndex (0,3,6), true, (102999/1000000)⟩, ⟨areaIndex (2,4,6), true, (155461/1000000)⟩, ⟨areaIndex (0,5,6), true, (71553/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [5, 372, 33], ⟨areaIndex (0,3,8), true, (174459/500000)⟩⟩, ⟨.polynomial 18, [376, 5, 352], ⟨areaIndex (0,4,5), true, (153193/500000)⟩⟩, ⟨.polynomial 19, [377, 11, 351], ⟨areaIndex (0,4,1), true, (168109/500000)⟩⟩, ⟨.polynomial 47, [6, 358, 46], ⟨areaIndex (3,5,1), true, (107383/250000)⟩⟩, ⟨.polynomial 39, [359, 6, 41], ⟨areaIndex (3,1,7), true, (173409/500000)⟩⟩, ⟨.polynomial 21, [360, 38, 6], ⟨areaIndex (3,1,8), true, (103109/250000)⟩⟩, ⟨.polynomial 40, [20, 36], ⟨areaIndex (3,4,5), true, (36749/200000)⟩⟩, ⟨.polynomial 48, [21, 35], ⟨areaIndex (4,5,1), true, (125571/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,5,1), true, (125571/1000000)⟩, ⟨areaIndex (3,4,5), true, (36749/200000)⟩, ⟨areaIndex (3,1,8), true, (103109/250000)⟩, ⟨areaIndex (3,1,7), true, (173409/500000)⟩, ⟨areaIndex (3,5,1), true, (107383/250000)⟩, ⟨areaIndex (0,4,1), true, (168109/500000)⟩, ⟨areaIndex (0,4,5), true, (153193/500000)⟩, ⟨areaIndex (0,3,8), true, (174459/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [47, 37], ⟨areaIndex (5,1,6), true, (20269/100000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (874429/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,5,1), false, (163251/200000)⟩⟩, ⟨.polynomial 42, [7], ⟨areaIndex (3,4,5), false, (142617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [349, 45, 384, 17, 9, 370, 360], ⟨areaIndex (4,1,6), true, (72251/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [350, 46, 385, 18, 388, 38, 358], ⟨areaIndex (4,6,7), true, (10323/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [351, 47, 386, 19, 23, 9, 355], ⟨areaIndex (1,6,7), true, (37303/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [350, 364, 24, 390, 14, 372, 9], ⟨areaIndex (3,7,8), true, (8203/50000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,7,8), true, (8203/50000)⟩, ⟨areaIndex (1,6,7), true, (37303/250000)⟩, ⟨areaIndex (4,6,7), true, (10323/100000)⟩, ⟨areaIndex (4,1,6), true, (72251/200000)⟩, ⟨areaIndex (3,4,5), false, (142617/250000)⟩, ⟨areaIndex (3,5,1), false, (163251/200000)⟩, ⟨areaIndex (3,4,1), false, (874429/1000000)⟩, ⟨areaIndex (5,1,6), true, (20269/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [349, 365, 33, 42, 214, 6], ⟨areaIndex (3,1,7), false, (124369/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [36, 2, 378, 48, 237, 375, 42], ⟨areaIndex (3,4,6), true, (25367/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 3, 379, 49, 386, 12, 2], ⟨areaIndex (3,6,8), true, (30611/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 374, 1, 405, 19, 402], ⟨areaIndex (0,2,6), true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 7, 375, 2, 218, 386], ⟨areaIndex (2,1,6), true, (59237/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 8, 376, 3, 14, 10], ⟨areaIndex (3,5,6), false, (372679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 9, 377, 4, 10, 325], ⟨areaIndex (4,5,6), false, (448419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [13, 10, 378, 5, 13], ⟨areaIndex (4,1,6), false, (578493/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,1,6), false, (578493/1000000)⟩, ⟨areaIndex (4,5,6), false, (448419/1000000)⟩, ⟨areaIndex (3,5,6), false, (372679/1000000)⟩, ⟨areaIndex (2,1,6), true, (59237/500000)⟩, ⟨areaIndex (0,2,6), true, (12907/100000)⟩, ⟨areaIndex (3,6,8), true, (30611/200000)⟩, ⟨areaIndex (3,4,6), true, (25367/125000)⟩, ⟨areaIndex (3,1,7), false, (124369/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 26, 379, 381, 372, 369], ⟨areaIndex (4,6,8), true, (124331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 374, 391, 31], ⟨areaIndex (2,4,7), true, (74417/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 375, 384, 8], ⟨areaIndex (3,4,7), true, (78233/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [355, 368, 372, 376, 37, 401, 399], ⟨areaIndex (0,6,7), true, (99751/1000000)⟩⟩, ⟨.polynomial 25, [8, 38, 34], ⟨areaIndex (0,2,4), true, (432197/1000000)⟩⟩, ⟨.polynomial 26, [9, 36, 392], ⟨areaIndex (0,2,5), true, (45647/125000)⟩⟩, ⟨.polynomial 27, [10, 2, 391], ⟨areaIndex (0,2,7), true, (321821/1000000)⟩⟩, ⟨.polynomial 29, [5, 393, 382], ⟨areaIndex (2,4,5), true, (167417/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,4,5), true, (167417/500000)⟩, ⟨areaIndex (0,2,7), true, (321821/1000000)⟩, ⟨areaIndex (0,2,5), true, (45647/125000)⟩, ⟨areaIndex (0,2,4), true, (432197/1000000)⟩, ⟨areaIndex (0,6,7), true, (99751/1000000)⟩, ⟨areaIndex (3,4,7), true, (78233/500000)⟩, ⟨areaIndex (2,4,7), true, (74417/500000)⟩, ⟨areaIndex (4,6,8), true, (124331/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 0, [365, 6, 381], ⟨areaIndex (2,1,7), false, (634661/1000000)⟩⟩, ⟨.polynomial 30, [396, 12, 24], ⟨areaIndex (2,5,1), true, (103541/250000)⟩⟩, ⟨.polynomial 31, [13, 395, 19], ⟨areaIndex (2,1,7), true, (180343/500000)⟩⟩, ⟨.polynomial 44, [38, 390, 26], ⟨areaIndex (3,5,1), true, (85989/200000)⟩⟩, ⟨.polynomial 32, [391, 17, 37], ⟨areaIndex (3,1,8), true, (103143/250000)⟩⟩, ⟨.polynomial 33, [388, 23, 380], ⟨areaIndex (4,5,6), true, (28923/100000)⟩⟩, ⟨.polynomial 7, [421, 396, 35, 236, 371], ⟨areaIndex (0,3,1), true, (57553/500000)⟩⟩, ⟨.polynomial 45, [0, 50, 412, 397, 374], ⟨areaIndex (3,1,9), true, (25037/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,1,9), true, (25037/250000)⟩, ⟨areaIndex (0,3,1), true, (57553/500000)⟩, ⟨areaIndex (4,5,6), true, (28923/100000)⟩, ⟨areaIndex (3,1,8), true, (103143/250000)⟩, ⟨areaIndex (3,5,1), true, (85989/200000)⟩, ⟨areaIndex (2,1,7), true, (180343/500000)⟩, ⟨areaIndex (2,5,1), true, (103541/250000)⟩, ⟨areaIndex (2,1,7), false, (634661/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [398, 384, 0, 32, 29], ⟨areaIndex (4,1,9), true, (94477/1000000)⟩⟩, ⟨.polynomial 9, [399, 413, 389, 46, 398, 415, 370], ⟨areaIndex (0,4,6), true, (147721/1000000)⟩⟩, ⟨.polynomial 10, [39, 404, 391, 12, 417, 8, 376], ⟨areaIndex (0,1,7), true, (150357/1000000)⟩⟩, ⟨.polynomial 35, [391, 413, 6, 49, 400, 22, 33], ⟨areaIndex (2,6,8), true, (57811/500000)⟩⟩, ⟨.polynomial 12, [42, 399, 6, 5, 2, 8, 34], ⟨areaIndex (0,5,6), true, (143291/1000000)⟩⟩, ⟨.polynomial 13, [13, 400, 7, 243, 408, 403, 34], ⟨areaIndex (2,4,6), true, (155527/1000000)⟩⟩, ⟨.polynomial 36, [17, 401, 43, 416, 429, 28, 379], ⟨areaIndex (0,3,6), true, (12883/125000)⟩⟩, ⟨.polynomial 14, [17, 396, 409, 44, 16, 39, 380], ⟨areaIndex (0,5,7), true, (60263/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,5,7), true, (60263/500000)⟩, ⟨areaIndex (0,3,6), true, (12883/125000)⟩, ⟨areaIndex (2,4,6), true, (155527/1000000)⟩, ⟨areaIndex (0,5,6), true, (143291/1000000)⟩, ⟨areaIndex (2,6,8), true, (57811/500000)⟩, ⟨areaIndex (0,1,7), true, (150357/1000000)⟩, ⟨areaIndex (0,4,6), true, (147721/1000000)⟩, ⟨areaIndex (4,1,9), true, (94477/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 43, [268, 39, 406, 411, 246, 10, 381], ⟨areaIndex (3,5,6), true, (134311/1000000)⟩⟩, ⟨.polynomial 37, [269, 34, 407, 410, 247, 35, 382], ⟨areaIndex (3,6,7), true, (104773/1000000)⟩⟩, ⟨.polynomial 15, [416, 422, 47, 6, 433, 25, 390], ⟨areaIndex (1,6,8), true, (41659/250000)⟩⟩, ⟨.polynomial 16, [31, 9, 5], ⟨areaIndex (0,2,4), true, (216159/500000)⟩⟩, ⟨.polynomial 38, [5, 424, 33], ⟨areaIndex (0,3,8), true, (349119/1000000)⟩⟩, ⟨.polynomial 18, [428, 5, 404], ⟨areaIndex (0,4,5), true, (153263/500000)⟩⟩, ⟨.polynomial 19, [429, 11, 403], ⟨areaIndex (0,4,1), true, (336357/1000000)⟩⟩, ⟨.polynomial 47, [6, 410, 46], ⟨areaIndex (3,5,1), true, (430001/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,5,1), true, (430001/1000000)⟩, ⟨areaIndex (0,4,1), true, (336357/1000000)⟩, ⟨areaIndex (0,4,5), true, (153263/500000)⟩, ⟨areaIndex (0,3,8), true, (349119/1000000)⟩, ⟨areaIndex (0,2,4), true, (216159/500000)⟩, ⟨areaIndex (1,6,8), true, (41659/250000)⟩, ⟨areaIndex (3,6,7), true, (104773/1000000)⟩, ⟨areaIndex (3,5,6), true, (134311/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [411, 6, 41], ⟨areaIndex (3,1,7), true, (69397/200000)⟩⟩, ⟨.polynomial 21, [412, 38, 6], ⟨areaIndex (3,1,8), true, (412691/1000000)⟩⟩, ⟨.polynomial 40, [20, 36], ⟨areaIndex (3,4,5), true, (183863/1000000)⟩⟩, ⟨.polynomial 48, [21, 35], ⟨areaIndex (4,5,1), true, (62837/500000)⟩⟩, ⟨.polynomial 41, [47, 37], ⟨areaIndex (5,1,6), true, (202903/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (437163/500000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,5,1), false, (816137/1000000)⟩⟩, ⟨.polynomial 42, [7], ⟨areaIndex (3,4,5), false, (569999/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,5), false, (569999/1000000)⟩, ⟨areaIndex (3,5,1), false, (816137/1000000)⟩, ⟨areaIndex (3,4,1), false, (437163/500000)⟩, ⟨areaIndex (5,1,6), true, (202903/1000000)⟩, ⟨areaIndex (4,5,1), true, (62837/500000)⟩, ⟨areaIndex (3,4,5), true, (183863/1000000)⟩, ⟨areaIndex (3,1,8), true, (412691/1000000)⟩, ⟨areaIndex (3,1,7), true, (69397/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [401, 45, 436, 17, 9, 422, 412], ⟨areaIndex (4,1,6), true, (72261/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [402, 46, 437, 18, 440, 38, 410], ⟨areaIndex (4,6,7), true, (51627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [403, 47, 438, 19, 23, 9, 407], ⟨areaIndex (1,6,7), true, (149289/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [402, 416, 24, 442, 14, 424, 9], ⟨areaIndex (3,7,8), true, (164117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [401, 417, 33, 42, 266, 6], ⟨areaIndex (3,1,7), false, (31081/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [36, 2, 430, 48, 289, 427, 42], ⟨areaIndex (3,4,6), true, (20299/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 3, 431, 49, 438, 12, 2], ⟨areaIndex (3,6,8), true, (153121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 426, 1, 457, 19, 454], ⟨areaIndex (0,2,6), true, (32273/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,2,6), true, (32273/250000)⟩, ⟨areaIndex (3,6,8), true, (153121/1000000)⟩, ⟨areaIndex (3,4,6), true, (20299/100000)⟩, ⟨areaIndex (3,1,7), false, (31081/50000)⟩, ⟨areaIndex (3,7,8), true, (164117/1000000)⟩, ⟨areaIndex (1,6,7), true, (149289/1000000)⟩, ⟨areaIndex (4,6,7), true, (51627/500000)⟩, ⟨areaIndex (4,1,6), true, (72261/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 7, 427, 2, 270, 438], ⟨areaIndex (2,1,6), true, (59247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 8, 428, 3, 14, 10], ⟨areaIndex (3,5,6), false, (372511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 9, 429, 4, 10, 377], ⟨areaIndex (4,5,6), false, (224039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [13, 10, 430, 5, 13], ⟨areaIndex (4,1,6), false, (18073/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 26, 431, 433, 424, 421], ⟨areaIndex (4,6,8), true, (124349/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 10, 11, 426, 443, 31], ⟨areaIndex (2,4,7), true, (148913/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 11, 12, 427, 436, 8], ⟨areaIndex (3,4,7), true, (78273/500000)⟩⟩, ⟨.polynomial 25, [7, 37, 33], ⟨areaIndex (0,2,4), true, (21617/50000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,2,4), true, (21617/50000)⟩, ⟨areaIndex (3,4,7), true, (78273/500000)⟩, ⟨areaIndex (2,4,7), true, (148913/1000000)⟩, ⟨areaIndex (4,6,8), true, (124349/1000000)⟩, ⟨areaIndex (4,1,6), false, (18073/31250)⟩, ⟨areaIndex (4,5,6), false, (224039/500000)⟩, ⟨areaIndex (3,5,6), false, (372511/1000000)⟩, ⟨areaIndex (2,1,6), true, (59247/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 26, [8, 35, 443], ⟨areaIndex (0,2,5), true, (365383/1000000)⟩⟩, ⟨.polynomial 29, [3, 443, 432], ⟨areaIndex (2,4,5), true, (334913/1000000)⟩⟩, ⟨.polynomial 0, [415, 4, 431], ⟨areaIndex (2,1,7), false, (317291/500000)⟩⟩, ⟨.polynomial 30, [446, 10, 22], ⟨areaIndex (2,5,1), true, (414397/1000000)⟩⟩, ⟨.polynomial 31, [11, 445, 17], ⟨areaIndex (2,1,7), true, (360783/1000000)⟩⟩, ⟨.polynomial 44, [36, 440, 24], ⟨areaIndex (3,5,1), true, (215107/500000)⟩⟩, ⟨.polynomial 32, [441, 15, 35], ⟨areaIndex (3,1,8), true, (412757/1000000)⟩⟩, ⟨.polynomial 33, [438, 21, 430], ⟨areaIndex (4,5,6), true, (144627/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,5,6), true, (144627/500000)⟩, ⟨areaIndex (3,1,8), true, (412757/1000000)⟩, ⟨areaIndex (3,5,1), true, (215107/500000)⟩, ⟨areaIndex (2,1,7), true, (360783/1000000)⟩, ⟨areaIndex (2,5,1), true, (414397/1000000)⟩, ⟨areaIndex (2,1,7), false, (317291/500000)⟩, ⟨areaIndex (2,4,5), true, (334913/1000000)⟩, ⟨areaIndex (0,2,5), true, (365383/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 7, [471, 446, 33, 286, 421], ⟨areaIndex (0,3,1), true, (28781/250000)⟩⟩, ⟨.polynomial 45, [0, 48, 462, 447, 424], ⟨areaIndex (3,1,9), true, (100159/1000000)⟩⟩, ⟨.polynomial 46, [448, 434, 0, 30, 27], ⟨areaIndex (4,1,9), true, (18901/200000)⟩⟩, ⟨.polynomial 9, [449, 463, 439, 44, 448, 465, 420], ⟨areaIndex (0,4,6), true, (147747/1000000)⟩⟩, ⟨.polynomial 10, [37, 454, 441, 11, 467, 8, 426], ⟨areaIndex (0,1,7), true, (30087/200000)⟩⟩, ⟨.polynomial 35, [441, 463, 6, 47, 450, 20, 31], ⟨areaIndex (2,6,8), true, (57851/500000)⟩⟩, ⟨.polynomial 12, [40, 449, 6, 5, 2, 8, 32], ⟨areaIndex (0,5,6), true, (14339/100000)⟩⟩, ⟨.polynomial 13, [13, 450, 7, 293, 458, 453, 32], ⟨areaIndex (2,4,6), true, (77781/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,4,6), true, (77781/500000)⟩, ⟨areaIndex (0,5,6), true, (14339/100000)⟩, ⟨areaIndex (2,6,8), true, (57851/500000)⟩, ⟨areaIndex (0,1,7), true, (30087/200000)⟩, ⟨areaIndex (0,4,6), true, (147747/1000000)⟩, ⟨areaIndex (4,1,9), true, (18901/200000)⟩, ⟨areaIndex (3,1,9), true, (100159/1000000)⟩, ⟨areaIndex (0,3,1), true, (28781/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 36, [16, 451, 41, 466, 479, 26, 429], ⟨areaIndex (0,3,6), true, (1031/10000)⟩⟩, ⟨.polynomial 37, [317, 30, 455, 458, 295, 31, 430], ⟨areaIndex (3,6,7), true, (52393/500000)⟩⟩, ⟨.polynomial 15, [464, 470, 43, 4, 481, 21, 438], ⟨areaIndex (1,6,8), true, (1667/10000)⟩⟩, ⟨.polynomial 16, [27, 7, 3], ⟨areaIndex (0,2,4), true, (432401/1000000)⟩⟩, ⟨.polynomial 38, [3, 472, 29], ⟨areaIndex (0,3,8), true, (349221/1000000)⟩⟩, ⟨.polynomial 19, [476, 8, 450], ⟨areaIndex (0,4,1), true, (67287/200000)⟩⟩, ⟨.polynomial 39, [457, 4, 35], ⟨areaIndex (3,1,7), true, (13883/40000)⟩⟩, ⟨.polynomial 21, [458, 32, 4], ⟨areaIndex (3,1,8), true, (412821/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,1,8), true, (412821/1000000)⟩, ⟨areaIndex (3,1,7), true, (13883/40000)⟩, ⟨areaIndex (0,4,1), true, (67287/200000)⟩, ⟨areaIndex (0,3,8), true, (349221/1000000)⟩, ⟨areaIndex (0,2,4), true, (432401/1000000)⟩, ⟨areaIndex (1,6,8), true, (1667/10000)⟩, ⟨areaIndex (3,6,7), true, (52393/500000)⟩, ⟨areaIndex (0,3,6), true, (1031/10000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 40, [16, 30], ⟨areaIndex (3,4,5), true, (91963/500000)⟩⟩, ⟨.polynomial 48, [17, 29], ⟨areaIndex (4,5,1), true, (125729/1000000)⟩⟩, ⟨.polynomial 41, [41, 31], ⟨areaIndex (5,1,6), true, (203051/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (874271/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,5,1), false, (408037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [446, 38, 481, 12, 7, 467, 457], ⟨areaIndex (4,1,6), true, (361333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [447, 39, 482, 13, 485, 31, 455], ⟨areaIndex (4,6,7), true, (103267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [448, 40, 483, 14, 18, 8, 452], ⟨areaIndex (1,6,7), true, (149331/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,6,7), true, (149331/1000000)⟩, ⟨areaIndex (4,6,7), true, (103267/1000000)⟩, ⟨areaIndex (4,1,6), true, (361333/1000000)⟩, ⟨areaIndex (3,5,1), false, (408037/500000)⟩, ⟨areaIndex (3,4,1), false, (874271/1000000)⟩, ⟨areaIndex (5,1,6), true, (203051/1000000)⟩, ⟨areaIndex (4,5,1), true, (125729/1000000)⟩, ⟨areaIndex (3,4,5), true, (91963/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [447, 461, 19, 487, 11, 469, 8], ⟨areaIndex (3,7,8), true, (32829/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [446, 462, 28, 35, 311, 5], ⟨areaIndex (3,1,7), false, (621501/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [31, 2, 475, 41, 334, 472, 35], ⟨areaIndex (3,4,6), true, (101509/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [32, 3, 476, 42, 483, 11, 2], ⟨areaIndex (3,6,8), true, (30631/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 6, 471, 1, 502, 16, 499], ⟨areaIndex (0,2,6), true, (129103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [9, 7, 472, 2, 337, 450], ⟨areaIndex (2,4,6), false, (15053/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 8, 473, 3, 316, 484], ⟨areaIndex (2,1,6), true, (23701/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [11, 9, 474, 4, 11], ⟨areaIndex (4,1,6), false, (578253/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,1,6), false, (578253/1000000)⟩, ⟨areaIndex (2,1,6), true, (23701/200000)⟩, ⟨areaIndex (2,4,6), false, (15053/40000)⟩, ⟨areaIndex (0,2,6), true, (129103/1000000)⟩, ⟨areaIndex (3,6,8), true, (30631/200000)⟩, ⟨areaIndex (3,4,6), true, (101509/500000)⟩, ⟨areaIndex (3,1,7), false, (621501/1000000)⟩, ⟨areaIndex (3,7,8), true, (32829/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 8, 22, 475, 477, 468, 465], ⟨areaIndex (4,6,8), true, (124359/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 9, 10, 470, 487, 25], ⟨areaIndex (2,4,7), true, (37239/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 10, 11, 471, 480, 7], ⟨areaIndex (3,4,7), true, (39147/250000)⟩⟩, ⟨.polynomial 25, [6, 31, 27], ⟨areaIndex (0,2,4), true, (108103/250000)⟩⟩, ⟨.polynomial 26, [7, 29, 487], ⟨areaIndex (0,2,5), true, (365493/1000000)⟩⟩, ⟨.polynomial 29, [3, 487, 476], ⟨areaIndex (2,4,5), true, (83739/250000)⟩⟩, ⟨.polynomial 0, [459, 4, 475], ⟨areaIndex (2,1,7), false, (634539/1000000)⟩⟩, ⟨.polynomial 30, [490, 8, 20], ⟨areaIndex (2,5,1), true, (103639/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,5,1), true, (103639/250000)⟩, ⟨areaIndex (2,1,7), false, (634539/1000000)⟩, ⟨areaIndex (2,4,5), true, (83739/250000)⟩, ⟨areaIndex (0,2,5), true, (365493/1000000)⟩, ⟨areaIndex (0,2,4), true, (108103/250000)⟩, ⟨areaIndex (3,4,7), true, (39147/250000)⟩, ⟨areaIndex (2,4,7), true, (37239/250000)⟩, ⟨areaIndex (4,6,8), true, (124359/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 31, [9, 489, 16], ⟨areaIndex (2,1,7), true, (90209/250000)⟩⟩, ⟨.polynomial 32, [484, 13, 30], ⟨areaIndex (3,1,8), true, (82571/200000)⟩⟩, ⟨.polynomial 33, [481, 19, 473], ⟨areaIndex (4,5,6), true, (289267/1000000)⟩⟩, ⟨.polynomial 49, [351, 494, 501, 5, 13], ⟨areaIndex (2,3,5), true, (109493/1000000)⟩⟩, ⟨.polynomial 7, [515, 490, 30, 330, 465], ⟨areaIndex (0,3,1), true, (115133/1000000)⟩⟩, ⟨.polynomial 45, [0, 42, 506, 491, 468], ⟨areaIndex (3,1,9), true, (25041/250000)⟩⟩, ⟨.polynomial 46, [492, 478, 0, 28, 25], ⟨areaIndex (4,1,9), true, (2363/25000)⟩⟩, ⟨.polynomial 10, [33, 497, 484, 10, 510, 7, 469], ⟨areaIndex (0,1,7), true, (75241/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,1,7), true, (75241/500000)⟩, ⟨areaIndex (4,1,9), true, (2363/25000)⟩, ⟨areaIndex (3,1,9), true, (25041/250000)⟩, ⟨areaIndex (0,3,1), true, (115133/1000000)⟩, ⟨areaIndex (2,3,5), true, (109493/1000000)⟩, ⟨areaIndex (4,5,6), true, (289267/1000000)⟩, ⟨areaIndex (3,1,8), true, (82571/200000)⟩, ⟨areaIndex (2,1,7), true, (90209/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 35, [484, 506, 6, 40, 493, 17, 28], ⟨areaIndex (2,6,8), true, (23149/200000)⟩⟩, ⟨.polynomial 36, [13, 492, 35, 507, 520, 22, 470], ⟨areaIndex (0,3,6), true, (103119/1000000)⟩⟩, ⟨.polynomial 43, [358, 31, 496, 501, 336, 7, 471], ⟨areaIndex (3,5,6), true, (3359/25000)⟩⟩, ⟨.polynomial 37, [359, 27, 497, 500, 337, 28, 472], ⟨areaIndex (3,6,7), true, (13099/125000)⟩⟩, ⟨.polynomial 15, [506, 512, 38, 3, 523, 19, 480], ⟨areaIndex (1,6,8), true, (10421/62500)⟩⟩, ⟨.polynomial 50, [24, 513, 4], ⟨areaIndex (0,2,8), true, (42231/125000)⟩⟩, ⟨.polynomial 19, [517, 6, 491], ⟨areaIndex (0,4,1), true, (168241/500000)⟩⟩, ⟨.polynomial 47, [4, 498, 36], ⟨areaIndex (3,5,1), true, (430411/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,5,1), true, (430411/1000000)⟩, ⟨areaIndex (0,4,1), true, (168241/500000)⟩, ⟨areaIndex (0,2,8), true, (42231/125000)⟩, ⟨areaIndex (1,6,8), true, (10421/62500)⟩, ⟨areaIndex (3,6,7), true, (13099/125000)⟩, ⟨areaIndex (3,5,6), true, (3359/25000)⟩, ⟨areaIndex (0,3,6), true, (103119/1000000)⟩, ⟨areaIndex (2,6,8), true, (23149/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [499, 4, 32], ⟨areaIndex (3,1,7), true, (347123/1000000)⟩⟩, ⟨.polynomial 21, [500, 29, 4], ⟨areaIndex (3,1,8), true, (412891/1000000)⟩⟩, ⟨.polynomial 48, [15, 26], ⟨areaIndex (4,5,1), true, (62879/500000)⟩⟩, ⟨.polynomial 24, [0], ⟨areaIndex (3,4,1), false, (437121/500000)⟩⟩, ⟨.polynomial 42, [4], ⟨areaIndex (3,4,5), false, (569589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [486, 33, 521, 11, 6, 507, 497], ⟨areaIndex (4,1,6), true, (361349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [487, 34, 522, 12, 525, 27, 495], ⟨areaIndex (4,6,7), true, (51637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [488, 35, 523, 13, 15, 6, 492], ⟨areaIndex (1,6,7), true, (29871/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (1,6,7), true, (29871/200000)⟩, ⟨areaIndex (4,6,7), true, (51637/500000)⟩, ⟨areaIndex (4,1,6), true, (361349/1000000)⟩, ⟨areaIndex (3,4,5), false, (569589/1000000)⟩, ⟨areaIndex (3,4,1), false, (437121/500000)⟩, ⟨areaIndex (4,5,1), true, (62879/500000)⟩, ⟨areaIndex (3,1,8), true, (412891/1000000)⟩, ⟨areaIndex (3,1,7), true, (347123/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 0, 513, 33, 372, 510, 29], ⟨areaIndex (3,4,6), true, (203033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [5, 3, 508, 0, 351, 519], ⟨areaIndex (2,1,6), true, (118511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 4, 509, 1, 5, 457], ⟨areaIndex (4,5,6), false, (223891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [7, 5, 510, 2, 7], ⟨areaIndex (4,1,6), false, (578209/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [1, 499, 5, 507, 376, 24, 526], ⟨areaIndex (2,3,7), true, (49971/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,1, true⟩, [2, 500, 6, 508, 10, 1], ⟨areaIndex (4,1,7), false, (147881/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,1,7), false, (147881/500000)⟩, ⟨areaIndex (2,3,7), true, (49971/500000)⟩, ⟨areaIndex (4,1,6), false, (578209/1000000)⟩, ⟨areaIndex (4,5,6), false, (223891/500000)⟩, ⟨areaIndex (2,1,6), true, (118511/1000000)⟩, ⟨areaIndex (3,4,6), true, (203033/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-42231/125000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-168241/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-412891/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-2363/25000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-49971/500000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-75241/500000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-361349/1000000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((147881/500000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-118511/1000000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-90209/250000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
def factor17 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,8), true, (42231/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((42231/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (168241/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((168241/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,8), true, (412891/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((412891/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (2363/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((2363/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (49971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((49971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (75241/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((75241/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (361349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((361349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), false, (147881/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((147881/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (118511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((118511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (90209/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((90209/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(540013/1000000)), ((31/251),(31657/55000)), ((467779/1000000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((195227/1000000),(30909/50000)), ((31/251),(234603/500000)), ((191453/500000),(220/251)), ((177723/500000),(156699/200000)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((324439/500000),1)]

def box0 : Box := [((31/251),(540013/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((459987/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((616779/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((80273/125000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(586967/1000000)⟩, ⟨1,0,false,(540013/1000000)⟩, ⟨1,5,true,(459987/1000000)⟩, ⟨2,10,true,(611627/1000000)⟩, ⟨3,10,true,(616779/1000000)⟩, ⟨4,3,true,(446507/1000000)⟩, ⟨5,13,true,(136687/250000)⟩, ⟨6,13,true,(80273/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(540013/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((459987/1000000),(220/251)), ((186127/1000000),(159399/250000)), ((31/251),(257573/500000)), ((189821/500000),(220/251)), ((152409/1000000),(156699/200000)), ((616779/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((80273/125000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(132727/1000000)⟩, ⟨8,8,true,(99923/500000)⟩, ⟨9,7,false,(257573/500000)⟩, ⟨10,9,false,(156699/200000)⟩, ⟨11,9,true,(152409/1000000)⟩, ⟨12,6,false,(159399/250000)⟩, ⟨13,6,true,(186127/1000000)⟩, ⟨14,8,true,(189821/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(540013/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((467779/1000000),(220/251)), ((446507/1000000),(220/251)), ((467779/1000000),(220/251)), ((48133/250000),(311959/500000)), ((31/251),(117423/250000)), ((189821/500000),(220/251)), ((173603/500000),(156699/200000)), ((616779/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((80273/125000),1)]
def cutGroup2 : List Cut := [⟨15,9,true,(33913/100000)⟩, ⟨16,4,true,(446507/1000000)⟩, ⟨17,3,true,(467779/1000000)⟩, ⟨18,7,false,(117423/250000)⟩, ⟨12,6,false,(311959/500000)⟩, ⟨13,6,true,(48133/250000)⟩, ⟨15,9,true,(173603/500000)⟩, ⟨19,5,true,(467779/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(540013/1000000)), ((31/251),(31657/55000)), ((446507/1000000),(220/251)), ((97273/200000),(220/251)), ((467779/1000000),(220/251)), ((467779/1000000),(220/251)), ((195227/1000000),(155943/250000)), ((31/251),(234603/500000)), ((189821/500000),(220/251)), ((173603/500000),(156699/200000)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((324439/500000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(446507/1000000)⟩, ⟨16,4,true,(467779/1000000)⟩, ⟨2,10,true,(630603/1000000)⟩, ⟨17,3,true,(97273/200000)⟩, ⟨6,13,true,(324439/500000)⟩, ⟨21,6,true,(195227/1000000)⟩, ⟨18,7,false,(234603/500000)⟩, ⟨12,6,false,(155943/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨14,8,true,(191453/500000)⟩, ⟨15,9,true,(177723/500000)⟩, ⟨19,5,true,(97273/200000)⟩, ⟨20,2,true,(467779/1000000)⟩, ⟨16,4,true,(97273/200000)⟩, ⟨22,6,false,(30909/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAEP hAPR hBFP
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
  exact coordinate_bounds p hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5647794331139/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-246481729761/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((14245086590733/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (5,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (6,0,3) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (1,6,8) true) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb8 := (Bracket.fact (6,2,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb9 := (Bracket.fact (6,8,2) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,9,0) true) :: tb9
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
  have hf11 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,9,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb13 := (Bracket.fact (6,9,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb14 := (Bracket.fact (7,9,4) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht14 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb15 := (Bracket.fact (4,0,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb16 := (Bracket.fact (2,5,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 8 0 2 true
            [(-1,[0, 1]), (1,[0, 10]), (1,[1, 11])] ((339093887849/605000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 8) (W 0) (W 2) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb17 := (Bracket.fact (8,0,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (1,8,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (52318142011/100000000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (143368403/251000000)⟩, ⟨areaIndex (0,2,8), false, (339093887849/605000000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (47681857989/100000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (3011878568779/10040000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,4), true, (14720839133417/50200000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (52318142011/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((52318142011/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (143368403/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((143368403/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (339093887849/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((339093887849/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (47681857989/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-47681857989/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3011878568779/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3011878568779/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (14720839133417/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-14720839133417/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (6,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 37, 20], ⟨areaIndex (2,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [59, 39, 56, 44, 13], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [0, 31, 42, 32, 3], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 3, [60, 23, 50, 41, 10], ⟨areaIndex (2,4,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [56, 24, 51, 34, 11], ⟨areaIndex (3,4,7), true, (30483/250000)⟩⟩, ⟨.polynomial 5, [2, 24, 43, 34, 8], ⟨areaIndex (2,4,8), true, (107961/1000000)⟩⟩, ⟨.polynomial 6, [61, 36, 54, 4, 11], ⟨areaIndex (0,3,1), true, (107401/1000000)⟩⟩, ⟨.polynomial 7, [5, 28, 45, 34, 10], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (0,3,1), true, (107401/1000000)⟩, ⟨areaIndex (2,4,8), true, (107961/1000000)⟩, ⟨areaIndex (3,4,7), true, (30483/250000)⟩, ⟨areaIndex (2,4,7), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,1,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 52, 27, 59, 37, 54, 9], ⟨areaIndex (0,4,6), true, (71839/500000)⟩⟩, ⟨.polynomial 9, [57, 43, 29, 65, 56, 45, 15], ⟨areaIndex (0,1,7), true, (115641/1000000)⟩⟩, ⟨.polynomial 10, [40, 43, 31, 51, 37, 6, 9], ⟨areaIndex (3,4,6), true, (29447/200000)⟩⟩, ⟨.polynomial 11, [60, 38, 35, 4, 2, 39, 14], ⟨areaIndex (0,5,6), true, (2218/15625)⟩⟩, ⟨.polynomial 12, [51, 39, 36, 10, 47, 42, 14], ⟨areaIndex (2,4,6), true, (34251/250000)⟩⟩, ⟨.polynomial 13, [69, 33, 47, 61, 66, 38, 18], ⟨areaIndex (0,5,7), true, (98519/1000000)⟩⟩, ⟨.polynomial 14, [52, 58, 62, 46, 69, 32, 26], ⟨areaIndex (1,6,8), true, (71839/500000)⟩⟩, ⟨.polynomial 15, [69, 6, 2], ⟨areaIndex (0,2,4), true, (186841/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,4), true, (186841/500000)⟩, ⟨areaIndex (1,6,8), true, (71839/500000)⟩, ⟨areaIndex (0,5,7), true, (98519/1000000)⟩, ⟨areaIndex (2,4,6), true, (34251/250000)⟩, ⟨areaIndex (0,5,6), true, (2218/15625)⟩, ⟨areaIndex (3,4,6), true, (29447/200000)⟩, ⟨areaIndex (0,1,7), true, (115641/1000000)⟩, ⟨areaIndex (0,4,6), true, (71839/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 7, 5], ⟨areaIndex (0,3,4), true, (383913/1000000)⟩⟩, ⟨.polynomial 17, [64, 3, 40], ⟨areaIndex (0,4,5), true, (284519/1000000)⟩⟩, ⟨.polynomial 18, [65, 8, 38], ⟨areaIndex (0,4,1), true, (301641/1000000)⟩⟩, ⟨.polynomial 19, [11, 52, 33], ⟨areaIndex (2,1,7), true, (293401/1000000)⟩⟩, ⟨.polynomial 20, [47, 46, 5], ⟨areaIndex (3,1,8), true, (164839/500000)⟩⟩, ⟨.polynomial 21, [2, 29], ⟨areaIndex (0,5,1), true, (24547/250000)⟩⟩, ⟨.polynomial 22, [19], ⟨areaIndex (2,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 23, [53], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (21567/200000)⟩, ⟨areaIndex (0,5,1), true, (24547/250000)⟩, ⟨areaIndex (3,1,8), true, (164839/500000)⟩, ⟨areaIndex (2,1,7), true, (293401/1000000)⟩, ⟨areaIndex (0,4,1), true, (301641/1000000)⟩, ⟨areaIndex (0,4,5), true, (284519/1000000)⟩, ⟨areaIndex (0,3,4), true, (383913/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [36, 11, 15, 78, 74, 64, 53], ⟨areaIndex (3,6,8), true, (129931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [35, 57, 69, 79, 15, 5, 38], ⟨areaIndex (1,6,7), true, (16251/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [35, 1, 70, 77, 7, 56, 45], ⟨areaIndex (4,1,6), true, (351719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 2, 71, 78, 74, 22, 44], ⟨areaIndex (4,6,7), true, (9771/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [35, 48, 18, 75, 40, 39], ⟨areaIndex (0,2,7), false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [36, 49, 19, 76, 84, 34], ⟨areaIndex (2,1,7), false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [37, 50, 20, 77, 13, 60], ⟨areaIndex (3,4,7), true, (13313/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [38, 51, 21, 78, 81, 60, 10], ⟨areaIndex (3,7,8), true, (36301/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,7,8), true, (36301/250000)⟩, ⟨areaIndex (3,4,7), true, (13313/100000)⟩, ⟨areaIndex (2,1,7), false, (1297/2000)⟩, ⟨areaIndex (0,2,7), false, (573089/1000000)⟩, ⟨areaIndex (4,6,7), true, (9771/100000)⟩, ⟨areaIndex (4,1,6), true, (351719/1000000)⟩, ⟨areaIndex (1,6,7), true, (16251/125000)⟩, ⟨areaIndex (3,6,8), true, (129931/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 6, 65, 24, 29, 62, 1], ⟨areaIndex (3,4,6), true, (49021/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [3, 7, 66, 25, 73, 12, 1], ⟨areaIndex (3,6,8), true, (135587/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [4, 8, 67, 26, 28, 53, 51], ⟨areaIndex (4,6,8), true, (122673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 8, 62, 2, 93, 19, 90], ⟨areaIndex (0,2,6), true, (122781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [39, 9, 63, 3, 13, 74], ⟨areaIndex (2,1,6), true, (29227/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [40, 10, 64, 4, 68, 39], ⟨areaIndex (3,5,6), false, (418671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [41, 11, 65, 5, 42, 14], ⟨areaIndex (4,5,6), false, (419083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [42, 12, 66, 6, 42], ⟨areaIndex (4,1,6), false, (587411/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), false, (587411/1000000)⟩, ⟨areaIndex (4,5,6), false, (419083/1000000)⟩, ⟨areaIndex (3,5,6), false, (418671/1000000)⟩, ⟨areaIndex (2,1,6), true, (29227/250000)⟩, ⟨areaIndex (0,2,6), true, (122781/1000000)⟩, ⟨areaIndex (4,6,8), true, (122673/1000000)⟩, ⟨areaIndex (3,6,8), true, (135587/1000000)⟩, ⟨areaIndex (3,4,6), true, (49021/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [43, 13, 67, 7, 68, 65], ⟨areaIndex (5,1,6), true, (102221/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 56, 13, 64, 22, 19, 87], ⟨areaIndex (0,1,7), true, (140509/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 16, 14, 62, 80, 29], ⟨areaIndex (2,4,7), true, (13713/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 17, 15, 63, 73, 10], ⟨areaIndex (3,4,7), true, (36621/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [44, 57, 61, 64, 35, 90, 88], ⟨areaIndex (0,6,7), true, (99259/1000000)⟩⟩, ⟨.polynomial 24, [9, 36, 32], ⟨areaIndex (0,2,4), true, (403463/1000000)⟩⟩, ⟨.polynomial 25, [10, 34, 81], ⟨areaIndex (0,2,5), true, (357733/1000000)⟩⟩, ⟨.polynomial 26, [11, 2, 80], ⟨areaIndex (0,2,7), true, (1969/6250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,7), true, (1969/6250)⟩, ⟨areaIndex (0,2,5), true, (357733/1000000)⟩, ⟨areaIndex (0,2,4), true, (403463/1000000)⟩, ⟨areaIndex (0,6,7), true, (99259/1000000)⟩, ⟨areaIndex (3,4,7), true, (36621/250000)⟩, ⟨areaIndex (2,4,7), true, (13713/100000)⟩, ⟨areaIndex (0,1,7), true, (140509/1000000)⟩, ⟨areaIndex (5,1,6), true, (102221/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [95, 6, 68], ⟨areaIndex (0,4,1), true, (326509/1000000)⟩⟩, ⟨.polynomial 28, [6, 83, 72], ⟨areaIndex (2,4,5), true, (32313/100000)⟩⟩, ⟨.polynomial 0, [55, 7, 70], ⟨areaIndex (2,1,7), false, (129273/200000)⟩⟩, ⟨.polynomial 29, [14, 84, 25], ⟨areaIndex (2,1,7), true, (84979/250000)⟩⟩, ⟨.polynomial 30, [79, 18, 37], ⟨areaIndex (3,1,8), true, (74453/200000)⟩⟩, ⟨.polynomial 31, [76, 25, 68], ⟨areaIndex (4,5,6), true, (28371/100000)⟩⟩, ⟨.polynomial 1, [112, 92, 109, 51, 66], ⟨areaIndex (2,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [0, 84, 95, 85, 56], ⟨areaIndex (2,3,4), true, (21621/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,4), true, (21621/200000)⟩, ⟨areaIndex (2,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,5,6), true, (28371/100000)⟩, ⟨areaIndex (3,1,8), true, (74453/200000)⟩, ⟨areaIndex (2,1,7), true, (84979/250000)⟩, ⟨areaIndex (2,1,7), false, (129273/200000)⟩, ⟨areaIndex (2,4,5), true, (32313/100000)⟩, ⟨areaIndex (0,4,1), true, (326509/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [111, 86, 7, 1, 61], ⟨areaIndex (0,3,1), true, (22779/200000)⟩⟩, ⟨.polynomial 7, [2, 30, 95, 84, 60], ⟨areaIndex (2,1,6), true, (29251/250000)⟩⟩, ⟨.polynomial 32, [0, 105, 91, 9, 6, 49, 70], ⟨areaIndex (1,6,7), true, (65279/500000)⟩⟩, ⟨.polynomial 33, [78, 101, 6, 46, 88, 1, 62], ⟨areaIndex (2,6,8), true, (50103/500000)⟩⟩, ⟨.polynomial 11, [42, 87, 6, 3, 51, 88, 63], ⟨areaIndex (0,5,6), true, (2269/15625)⟩⟩, ⟨.polynomial 12, [11, 88, 7, 6, 96, 91, 63], ⟨areaIndex (2,4,6), true, (142903/1000000)⟩⟩, ⟨.polynomial 34, [16, 89, 13, 104, 117, 29, 67], ⟨areaIndex (0,3,6), true, (49129/500000)⟩⟩, ⟨.polynomial 13, [16, 83, 97, 14, 15, 88, 68], ⟨areaIndex (0,5,7), true, (116993/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,7), true, (116993/1000000)⟩, ⟨areaIndex (0,3,6), true, (49129/500000)⟩, ⟨areaIndex (2,4,6), true, (142903/1000000)⟩, ⟨areaIndex (0,5,6), true, (2269/15625)⟩, ⟨areaIndex (2,6,8), true, (50103/500000)⟩, ⟨areaIndex (1,6,7), true, (65279/500000)⟩, ⟨areaIndex (2,1,6), true, (29251/250000)⟩, ⟨areaIndex (0,3,1), true, (22779/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [15, 79, 84, 3, 111, 23, 25], ⟨areaIndex (0,1,7), true, (3001/20000)⟩⟩, ⟨.polynomial 36, [9, 6, 95, 98, 10, 37, 70], ⟨areaIndex (3,6,7), true, (101787/1000000)⟩⟩, ⟨.polynomial 14, [104, 110, 17, 6, 121, 31, 78], ⟨areaIndex (1,6,8), true, (15749/100000)⟩⟩, ⟨.polynomial 15, [31, 58, 5], ⟨areaIndex (0,2,4), true, (204681/500000)⟩⟩, ⟨.polynomial 37, [5, 112, 34], ⟨areaIndex (0,3,8), true, (65369/200000)⟩⟩, ⟨.polynomial 17, [116, 5, 92], ⟨areaIndex (0,4,5), true, (302993/1000000)⟩⟩, ⟨.polynomial 18, [117, 5, 90], ⟨areaIndex (0,4,1), true, (6721/20000)⟩⟩, ⟨.polynomial 38, [98, 5, 12], ⟨areaIndex (3,1,7), true, (65069/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,1,7), true, (65069/200000)⟩, ⟨areaIndex (0,4,1), true, (6721/20000)⟩, ⟨areaIndex (0,4,5), true, (302993/1000000)⟩, ⟨areaIndex (0,3,8), true, (65369/200000)⟩, ⟨areaIndex (0,2,4), true, (204681/500000)⟩, ⟨areaIndex (1,6,8), true, (15749/100000)⟩, ⟨areaIndex (3,6,7), true, (101787/1000000)⟩, ⟨areaIndex (0,1,7), true, (3001/20000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [99, 38, 5], ⟨areaIndex (3,1,8), true, (386077/1000000)⟩⟩, ⟨.polynomial 21, [2, 81], ⟨areaIndex (0,5,1), true, (27347/250000)⟩⟩, ⟨.polynomial 39, [20, 78], ⟨areaIndex (3,5,6), true, (27723/200000)⟩⟩, ⟨.polynomial 40, [21, 37], ⟨areaIndex (3,4,5), true, (167599/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨areaIndex (3,5,1), false, (832401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [48, 110, 32, 41, 8, 117, 45], ⟨areaIndex (3,6,8), true, (35533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [87, 0, 122, 15, 7, 108, 97], ⟨areaIndex (4,1,6), true, (72153/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 1, 123, 16, 126, 35, 96], ⟨areaIndex (4,6,7), true, (25427/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,7), true, (25427/250000)⟩, ⟨areaIndex (4,1,6), true, (72153/200000)⟩, ⟨areaIndex (3,6,8), true, (35533/250000)⟩, ⟨areaIndex (3,5,1), false, (832401/1000000)⟩, ⟨areaIndex (3,4,5), true, (167599/1000000)⟩, ⟨areaIndex (3,5,6), true, (27723/200000)⟩, ⟨areaIndex (0,5,1), true, (27347/250000)⟩, ⟨areaIndex (3,1,8), true, (386077/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [89, 2, 124, 17, 15, 8, 93], ⟨areaIndex (1,6,7), true, (72513/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [88, 101, 16, 128, 12, 110, 8], ⟨areaIndex (3,7,8), true, (158079/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [31, 1, 115, 24, 26, 112, 38], ⟨areaIndex (3,4,6), true, (199351/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [32, 2, 116, 25, 123, 10, 1], ⟨areaIndex (3,6,8), true, (36737/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [87, 5, 111, 1, 142, 16, 139], ⟨areaIndex (0,2,6), true, (126567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [88, 6, 112, 2, 9, 8], ⟨areaIndex (3,5,6), false, (383681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [89, 7, 113, 3, 90, 62], ⟨areaIndex (4,5,6), false, (209137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [90, 8, 114, 4, 90], ⟨areaIndex (4,1,6), false, (36509/62500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,1,6), false, (36509/62500)⟩, ⟨areaIndex (4,5,6), false, (209137/500000)⟩, ⟨areaIndex (3,5,6), false, (383681/1000000)⟩, ⟨areaIndex (0,2,6), true, (126567/1000000)⟩, ⟨areaIndex (3,6,8), true, (36737/250000)⟩, ⟨areaIndex (3,4,6), true, (199351/1000000)⟩, ⟨areaIndex (3,7,8), true, (158079/1000000)⟩, ⟨areaIndex (1,6,7), true, (72513/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [91, 9, 115, 5, 116, 113], ⟨areaIndex (5,1,6), true, (209363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 0, 116, 14, 118, 111, 108], ⟨areaIndex (4,6,8), true, (123973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 105, 10, 113, 19, 16, 136], ⟨areaIndex (0,1,7), true, (6041/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 10, 11, 111, 129, 29], ⟨areaIndex (2,4,7), true, (71793/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [4, 11, 12, 112, 122, 9], ⟨areaIndex (3,4,7), true, (152573/1000000)⟩⟩, ⟨.polynomial 24, [8, 84, 31], ⟨areaIndex (0,2,4), true, (103287/250000)⟩⟩, ⟨.polynomial 27, [141, 3, 114], ⟨areaIndex (0,4,1), true, (13481/40000)⟩⟩, ⟨.polynomial 28, [3, 129, 118], ⟨areaIndex (2,4,5), true, (164793/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,5), true, (164793/500000)⟩, ⟨areaIndex (0,4,1), true, (13481/40000)⟩, ⟨areaIndex (0,2,4), true, (103287/250000)⟩, ⟨areaIndex (3,4,7), true, (152573/1000000)⟩, ⟨areaIndex (2,4,7), true, (71793/500000)⟩, ⟨areaIndex (0,1,7), true, (6041/40000)⟩, ⟨areaIndex (4,6,8), true, (123973/1000000)⟩, ⟨areaIndex (5,1,6), true, (209363/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [101, 4, 116], ⟨areaIndex (2,1,7), false, (639909/1000000)⟩⟩, ⟨.polynomial 30, [124, 13, 30], ⟨areaIndex (3,1,8), true, (198719/500000)⟩⟩, ⟨.polynomial 31, [121, 18, 113], ⟨areaIndex (4,5,6), true, (71927/250000)⟩⟩, ⟨.polynomial 1, [157, 137, 154, 43, 111], ⟨areaIndex (2,3,1), true, (108109/1000000)⟩⟩, ⟨.polynomial 2, [0, 129, 140, 130, 101], ⟨areaIndex (2,3,4), true, (10811/100000)⟩⟩, ⟨.polynomial 6, [156, 131, 6, 1, 106], ⟨areaIndex (0,3,1), true, (57603/500000)⟩⟩, ⟨.polynomial 7, [2, 23, 140, 129, 105], ⟨areaIndex (2,1,6), true, (59067/500000)⟩⟩, ⟨.polynomial 8, [133, 147, 122, 40, 132, 149, 104], ⟨areaIndex (0,4,6), true, (36451/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,6), true, (36451/250000)⟩, ⟨areaIndex (2,1,6), true, (59067/500000)⟩, ⟨areaIndex (0,3,1), true, (57603/500000)⟩, ⟨areaIndex (2,3,4), true, (10811/100000)⟩, ⟨areaIndex (2,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,5,6), true, (71927/250000)⟩, ⟨areaIndex (3,1,8), true, (198719/500000)⟩, ⟨areaIndex (2,1,7), false, (639909/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [123, 146, 6, 42, 133, 1, 107], ⟨areaIndex (2,6,8), true, (21387/200000)⟩⟩, ⟨.polynomial 11, [35, 132, 6, 3, 1, 133, 108], ⟨areaIndex (0,5,6), true, (149283/1000000)⟩⟩, ⟨.polynomial 12, [10, 133, 7, 6, 141, 136, 29], ⟨areaIndex (2,4,6), true, (75863/500000)⟩⟩, ⟨.polynomial 34, [13, 134, 12, 149, 162, 24, 112], ⟨areaIndex (0,3,6), true, (25187/250000)⟩⟩, ⟨.polynomial 35, [13, 123, 128, 2, 155, 19, 21], ⟨areaIndex (0,1,7), true, (154677/1000000)⟩⟩, ⟨.polynomial 36, [8, 28, 139, 142, 9, 29, 114], ⟨areaIndex (3,6,7), true, (104069/1000000)⟩⟩, ⟨.polynomial 14, [148, 154, 15, 5, 165, 20, 122], ⟨areaIndex (1,6,8), true, (2031/12500)⟩⟩, ⟨.polynomial 15, [26, 7, 4], ⟨areaIndex (0,2,4), true, (424097/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,4), true, (424097/1000000)⟩, ⟨areaIndex (1,6,8), true, (2031/12500)⟩, ⟨areaIndex (3,6,7), true, (104069/1000000)⟩, ⟨areaIndex (0,1,7), true, (154677/1000000)⟩, ⟨areaIndex (0,3,6), true, (25187/250000)⟩, ⟨areaIndex (2,4,6), true, (75863/500000)⟩, ⟨areaIndex (0,5,6), true, (149283/1000000)⟩, ⟨areaIndex (2,6,8), true, (21387/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [4, 156, 28], ⟨areaIndex (0,3,8), true, (42587/125000)⟩⟩, ⟨.polynomial 18, [160, 4, 133], ⟨areaIndex (0,4,1), true, (340677/1000000)⟩⟩, ⟨.polynomial 38, [141, 4, 33], ⟨areaIndex (3,1,7), true, (68419/200000)⟩⟩, ⟨.polynomial 20, [142, 31, 4], ⟨areaIndex (3,1,8), true, (100607/250000)⟩⟩, ⟨.polynomial 39, [17, 120], ⟨areaIndex (3,5,6), true, (17571/125000)⟩⟩, ⟨.polynomial 40, [18, 31], ⟨areaIndex (3,4,5), true, (179801/1000000)⟩⟩, ⟨.polynomial 42, [39, 31], ⟨areaIndex (5,1,6), true, (213259/1000000)⟩⟩, ⟨.polynomial 22, [18], ⟨areaIndex (2,3,1), true, (10811/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,1), true, (10811/100000)⟩, ⟨areaIndex (5,1,6), true, (213259/1000000)⟩, ⟨areaIndex (3,4,5), true, (179801/1000000)⟩, ⟨areaIndex (3,5,6), true, (17571/125000)⟩, ⟨areaIndex (3,1,8), true, (100607/250000)⟩, ⟨areaIndex (3,1,7), true, (68419/200000)⟩, ⟨areaIndex (0,4,1), true, (340677/1000000)⟩, ⟨areaIndex (0,3,8), true, (42587/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [2], ⟨areaIndex (3,5,1), false, (820199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [92, 154, 76, 36, 8, 161, 39], ⟨areaIndex (3,6,8), true, (9223/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [131, 0, 166, 14, 8, 152, 141], ⟨areaIndex (4,1,6), true, (362503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [132, 1, 167, 15, 170, 30, 140], ⟨areaIndex (4,6,7), true, (102699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [133, 2, 168, 16, 15, 9, 137], ⟨areaIndex (1,6,7), true, (149491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [132, 145, 16, 172, 12, 154, 9], ⟨areaIndex (3,7,8), true, (161809/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [29, 1, 159, 23, 25, 156, 33], ⟨areaIndex (3,4,6), true, (201467/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [30, 2, 160, 24, 167, 11, 1], ⟨areaIndex (3,6,8), true, (150673/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,6,8), true, (150673/1000000)⟩, ⟨areaIndex (3,4,6), true, (201467/1000000)⟩, ⟨areaIndex (3,7,8), true, (161809/1000000)⟩, ⟨areaIndex (1,6,7), true, (149491/1000000)⟩, ⟨areaIndex (4,6,7), true, (102699/1000000)⟩, ⟨areaIndex (4,1,6), true, (362503/1000000)⟩, ⟨areaIndex (3,6,8), true, (9223/62500)⟩, ⟨areaIndex (3,5,1), false, (820199/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [131, 5, 155, 1, 186, 16, 183], ⟨areaIndex (0,2,6), true, (12813/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [132, 6, 156, 2, 9, 167], ⟨areaIndex (2,1,6), true, (118349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [133, 7, 157, 3, 133], ⟨areaIndex (3,4,6), false, (6578/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [134, 8, 158, 4, 13, 10], ⟨areaIndex (3,5,6), false, (2999/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [135, 9, 159, 5, 136, 108], ⟨areaIndex (4,5,6), false, (1671/4000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [136, 10, 160, 6, 136], ⟨areaIndex (4,1,6), false, (145507/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [13, 15, 161, 17, 163, 156, 153], ⟨areaIndex (4,6,8), true, (124877/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [2, 150, 11, 158, 139, 4], ⟨areaIndex (3,4,7), false, (383961/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,7), false, (383961/1000000)⟩, ⟨areaIndex (4,6,8), true, (124877/1000000)⟩, ⟨areaIndex (4,1,6), false, (145507/250000)⟩, ⟨areaIndex (4,5,6), false, (1671/4000)⟩, ⟨areaIndex (3,5,6), false, (2999/8000)⟩, ⟨areaIndex (3,4,6), false, (6578/15625)⟩, ⟨areaIndex (2,1,6), true, (118349/1000000)⟩, ⟨areaIndex (0,2,6), true, (12813/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 11, 12, 156, 174, 29], ⟨areaIndex (2,4,7), true, (1467/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 12, 13, 157, 167, 10], ⟨areaIndex (3,4,7), true, (19331/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [138, 151, 155, 158, 34, 184, 182], ⟨areaIndex (0,6,7), true, (99521/1000000)⟩⟩, ⟨.polynomial 24, [10, 35, 32], ⟨areaIndex (0,2,4), true, (21283/50000)⟩⟩, ⟨.polynomial 43, [32, 1, 30], ⟨areaIndex (0,3,7), true, (152169/500000)⟩⟩, ⟨.polynomial 28, [4, 175, 164], ⟨areaIndex (2,4,5), true, (3327/10000)⟩⟩, ⟨.polynomial 0, [147, 5, 162], ⟨areaIndex (2,1,7), false, (127359/200000)⟩⟩, ⟨.polynomial 44, [170, 33, 18], ⟨areaIndex (3,1,7), true, (1083/3125)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,1,7), true, (1083/3125)⟩, ⟨areaIndex (2,1,7), false, (127359/200000)⟩, ⟨areaIndex (2,4,5), true, (3327/10000)⟩, ⟨areaIndex (0,3,7), true, (152169/500000)⟩, ⟨areaIndex (0,2,4), true, (21283/50000)⟩, ⟨areaIndex (0,6,7), true, (99521/1000000)⟩, ⟨areaIndex (3,4,7), true, (19331/125000)⟩, ⟨areaIndex (2,4,7), true, (1467/10000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [171, 16, 33], ⟨areaIndex (3,1,8), true, (406153/1000000)⟩⟩, ⟨.polynomial 31, [168, 21, 160], ⟨areaIndex (4,5,6), true, (288699/1000000)⟩⟩, ⟨.polynomial 45, [5, 166, 193, 2, 10], ⟨areaIndex (0,1,7), true, (31531/200000)⟩⟩, ⟨.polynomial 8, [177, 191, 166, 39, 176, 193, 148], ⟨areaIndex (0,4,6), true, (146811/1000000)⟩⟩, ⟨.polynomial 33, [167, 190, 3, 41, 177, 18, 151], ⟨areaIndex (2,6,8), true, (112467/1000000)⟩⟩, ⟨.polynomial 12, [7, 176, 3, 29, 184, 179, 28], ⟨areaIndex (2,4,6), true, (154467/1000000)⟩⟩, ⟨.polynomial 34, [10, 177, 36, 192, 205, 23, 155], ⟨areaIndex (0,3,6), true, (3209/31250)⟩⟩, ⟨.polynomial 36, [50, 26, 181, 184, 31, 27, 156], ⟨areaIndex (3,6,7), true, (52371/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,6,7), true, (52371/500000)⟩, ⟨areaIndex (0,3,6), true, (3209/31250)⟩, ⟨areaIndex (2,4,6), true, (154467/1000000)⟩, ⟨areaIndex (2,6,8), true, (112467/1000000)⟩, ⟨areaIndex (0,4,6), true, (146811/1000000)⟩, ⟨areaIndex (0,1,7), true, (31531/200000)⟩, ⟨areaIndex (4,5,6), true, (288699/1000000)⟩, ⟨areaIndex (3,1,8), true, (406153/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [190, 196, 38, 3, 207, 17, 164], ⟨areaIndex (1,6,8), true, (165899/1000000)⟩⟩, ⟨.polynomial 15, [24, 5, 3], ⟨areaIndex (0,2,4), true, (13419/31250)⟩⟩, ⟨.polynomial 37, [3, 198, 26], ⟨areaIndex (0,3,8), true, (346361/1000000)⟩⟩, ⟨.polynomial 18, [202, 8, 175], ⟨areaIndex (0,4,1), true, (68731/200000)⟩⟩, ⟨.polynomial 38, [183, 4, 31], ⟨areaIndex (3,1,7), true, (347233/1000000)⟩⟩, ⟨.polynomial 20, [184, 29, 4], ⟨areaIndex (3,1,8), true, (102393/250000)⟩⟩, ⟨.polynomial 39, [12, 162], ⟨areaIndex (3,5,6), true, (35263/250000)⟩⟩, ⟨.polynomial 40, [13, 27], ⟨areaIndex (3,4,5), true, (91453/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,5), true, (91453/500000)⟩, ⟨areaIndex (3,5,6), true, (35263/250000)⟩, ⟨areaIndex (3,1,8), true, (102393/250000)⟩, ⟨areaIndex (3,1,7), true, (347233/1000000)⟩, ⟨areaIndex (0,4,1), true, (68731/200000)⟩, ⟨areaIndex (0,3,8), true, (346361/1000000)⟩, ⟨areaIndex (0,2,4), true, (13419/31250)⟩, ⟨areaIndex (1,6,8), true, (165899/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [14, 26], ⟨areaIndex (4,5,1), true, (24889/200000)⟩⟩, ⟨.polynomial 42, [38, 28], ⟨areaIndex (5,1,6), true, (26809/125000)⟩⟩, ⟨.polynomial 23, [1], ⟨areaIndex (3,4,1), false, (175111/200000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (408547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [173, 36, 208, 13, 8, 194, 183], ⟨areaIndex (4,1,6), true, (45453/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [174, 37, 209, 14, 212, 27, 182], ⟨areaIndex (4,6,7), true, (103037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [175, 38, 210, 15, 19, 9, 179], ⟨areaIndex (1,6,7), true, (151449/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [174, 187, 20, 214, 12, 196, 9], ⟨areaIndex (3,7,8), true, (163391/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,7,8), true, (163391/1000000)⟩, ⟨areaIndex (1,6,7), true, (151449/1000000)⟩, ⟨areaIndex (4,6,7), true, (103037/1000000)⟩, ⟨areaIndex (4,1,6), true, (45453/125000)⟩, ⟨areaIndex (3,5,1), false, (408547/500000)⟩, ⟨areaIndex (3,4,1), false, (175111/200000)⟩, ⟨areaIndex (5,1,6), true, (26809/125000)⟩, ⟨areaIndex (4,5,1), true, (24889/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 1, 201, 38, 67, 198, 30], ⟨areaIndex (3,4,6), true, (50581/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [26, 2, 202, 39, 209, 11, 1], ⟨areaIndex (3,6,8), true, (30463/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 197, 1, 228, 16, 225], ⟨areaIndex (0,2,6), true, (32183/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 6, 198, 2, 51, 209], ⟨areaIndex (2,1,6), true, (59307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 7, 199, 3, 9], ⟨areaIndex (3,4,6), false, (418931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 8, 200, 4, 13, 9], ⟨areaIndex (3,5,6), false, (371531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 9, 201, 5, 178, 150], ⟨areaIndex (4,5,6), false, (26089/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [12, 10, 202, 6, 12], ⟨areaIndex (4,1,6), false, (580231/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,1,6), false, (580231/1000000)⟩, ⟨areaIndex (4,5,6), false, (26089/62500)⟩, ⟨areaIndex (3,5,6), false, (371531/1000000)⟩, ⟨areaIndex (3,4,6), false, (418931/1000000)⟩, ⟨areaIndex (2,1,6), true, (59307/500000)⟩, ⟨areaIndex (0,2,6), true, (32183/250000)⟩, ⟨areaIndex (3,6,8), true, (30463/200000)⟩, ⟨areaIndex (3,4,6), true, (50581/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 14, 203, 17, 205, 198, 195], ⟨areaIndex (4,6,8), true, (31277/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [2, 192, 11, 200, 181, 4], ⟨areaIndex (3,4,7), false, (383393/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 11, 12, 198, 216, 28], ⟨areaIndex (2,4,7), true, (73999/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 12, 13, 199, 209, 10], ⟨areaIndex (3,4,7), true, (38917/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [180, 193, 197, 200, 32, 226, 224], ⟨areaIndex (0,6,7), true, (49823/500000)⟩⟩, ⟨.polynomial 24, [10, 33, 31], ⟨areaIndex (0,2,4), true, (43001/100000)⟩⟩, ⟨.polynomial 43, [31, 1, 30], ⟨areaIndex (0,3,7), true, (76769/250000)⟩⟩, ⟨.polynomial 28, [4, 217, 206], ⟨areaIndex (2,4,5), true, (166999/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,4,5), true, (166999/500000)⟩, ⟨areaIndex (0,3,7), true, (76769/250000)⟩, ⟨areaIndex (0,2,4), true, (43001/100000)⟩, ⟨areaIndex (0,6,7), true, (49823/500000)⟩, ⟨areaIndex (3,4,7), true, (38917/250000)⟩, ⟨areaIndex (2,4,7), true, (73999/500000)⟩, ⟨areaIndex (3,4,7), false, (383393/1000000)⟩, ⟨areaIndex (4,6,8), true, (31277/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [189, 5, 204], ⟨areaIndex (2,1,7), false, (635497/1000000)⟩⟩, ⟨.polynomial 44, [212, 33, 18], ⟨areaIndex (3,1,7), true, (349191/1000000)⟩⟩, ⟨.polynomial 30, [213, 16, 33], ⟨areaIndex (3,1,8), true, (205607/500000)⟩⟩, ⟨.polynomial 31, [210, 21, 202], ⟨areaIndex (4,5,6), true, (289037/1000000)⟩⟩, ⟨.polynomial 45, [5, 208, 235, 2, 10], ⟨areaIndex (0,1,7), true, (159191/1000000)⟩⟩, ⟨.polynomial 8, [219, 233, 208, 38, 218, 235, 190], ⟨areaIndex (0,4,6), true, (29519/200000)⟩⟩, ⟨.polynomial 33, [209, 232, 3, 40, 219, 18, 27], ⟨areaIndex (2,6,8), true, (114781/1000000)⟩⟩, ⟨.polynomial 12, [7, 218, 3, 71, 226, 221, 27], ⟨areaIndex (2,4,6), true, (155247/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,6), true, (155247/1000000)⟩, ⟨areaIndex (2,6,8), true, (114781/1000000)⟩, ⟨areaIndex (0,4,6), true, (29519/200000)⟩, ⟨areaIndex (0,1,7), true, (159191/1000000)⟩, ⟨areaIndex (4,5,6), true, (289037/1000000)⟩, ⟨areaIndex (3,1,8), true, (205607/500000)⟩, ⟨areaIndex (3,1,7), true, (349191/1000000)⟩, ⟨areaIndex (2,1,7), false, (635497/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [10, 219, 36, 234, 247, 23, 197], ⟨areaIndex (0,3,6), true, (25889/250000)⟩⟩, ⟨.polynomial 36, [92, 26, 223, 226, 73, 27, 198], ⟨areaIndex (3,6,7), true, (4201/40000)⟩⟩, ⟨.polynomial 14, [232, 238, 38, 3, 249, 17, 206], ⟨areaIndex (1,6,8), true, (10473/62500)⟩⟩, ⟨.polynomial 15, [24, 5, 3], ⟨areaIndex (0,2,4), true, (215787/500000)⟩⟩, ⟨.polynomial 37, [3, 240, 26], ⟨areaIndex (0,3,8), true, (348871/1000000)⟩⟩, ⟨.polynomial 18, [244, 8, 217], ⟨areaIndex (0,4,1), true, (345191/1000000)⟩⟩, ⟨.polynomial 38, [225, 4, 31], ⟨areaIndex (3,1,7), true, (174737/500000)⟩⟩, ⟨.polynomial 20, [226, 29, 4], ⟨areaIndex (3,1,8), true, (412883/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,1,8), true, (412883/1000000)⟩, ⟨areaIndex (3,1,7), true, (174737/500000)⟩, ⟨areaIndex (0,4,1), true, (345191/1000000)⟩, ⟨areaIndex (0,3,8), true, (348871/1000000)⟩, ⟨areaIndex (0,2,4), true, (215787/500000)⟩, ⟨areaIndex (1,6,8), true, (10473/62500)⟩, ⟨areaIndex (3,6,7), true, (4201/40000)⟩, ⟨areaIndex (0,3,6), true, (25889/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 39, [12, 204], ⟨areaIndex (3,5,6), true, (70609/500000)⟩⟩, ⟨.polynomial 40, [13, 27], ⟨areaIndex (3,4,5), true, (36813/200000)⟩⟩, ⟨.polynomial 46, [14, 26], ⟨areaIndex (4,5,1), true, (125099/1000000)⟩⟩, ⟨.polynomial 42, [38, 28], ⟨areaIndex (5,1,6), true, (215251/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨areaIndex (3,4,1), false, (874901/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (163187/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [215, 36, 250, 13, 8, 236, 225], ⟨areaIndex (4,1,6), true, (18211/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [216, 37, 251, 14, 254, 27, 224], ⟨areaIndex (4,6,7), true, (103203/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,7), true, (103203/1000000)⟩, ⟨areaIndex (4,1,6), true, (18211/50000)⟩, ⟨areaIndex (3,5,1), false, (163187/200000)⟩, ⟨areaIndex (3,4,1), false, (874901/1000000)⟩, ⟨areaIndex (5,1,6), true, (215251/1000000)⟩, ⟨areaIndex (4,5,1), true, (125099/1000000)⟩, ⟨areaIndex (3,4,5), true, (36813/200000)⟩, ⟨areaIndex (3,5,6), true, (70609/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [217, 38, 252, 15, 19, 9, 221], ⟨areaIndex (1,6,7), true, (152409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [216, 229, 20, 256, 12, 238, 9], ⟨areaIndex (3,7,8), true, (16411/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 1, 243, 38, 109, 240, 30], ⟨areaIndex (3,4,6), true, (101363/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [26, 2, 244, 39, 251, 11, 1], ⟨areaIndex (3,6,8), true, (38271/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 239, 1, 270, 16, 267], ⟨areaIndex (0,2,6), true, (128989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 6, 240, 2, 93, 251], ⟨areaIndex (2,1,6), true, (14847/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 7, 241, 3, 9], ⟨areaIndex (3,4,6), false, (417681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 8, 242, 4, 13, 9], ⟨areaIndex (3,5,6), false, (73993/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,6), false, (73993/200000)⟩, ⟨areaIndex (3,4,6), false, (417681/1000000)⟩, ⟨areaIndex (2,1,6), true, (14847/125000)⟩, ⟨areaIndex (0,2,6), true, (128989/1000000)⟩, ⟨areaIndex (3,6,8), true, (38271/250000)⟩, ⟨areaIndex (3,4,6), true, (101363/500000)⟩, ⟨areaIndex (3,7,8), true, (16411/100000)⟩, ⟨areaIndex (1,6,7), true, (152409/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 9, 243, 5, 220, 192], ⟨areaIndex (4,5,6), false, (83449/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [12, 10, 244, 6, 12], ⟨areaIndex (4,1,6), false, (23167/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 14, 245, 17, 247, 240, 237], ⟨areaIndex (4,6,8), true, (125191/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [2, 234, 11, 242, 223, 4], ⟨areaIndex (3,4,7), false, (76611/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 11, 12, 240, 258, 28], ⟨areaIndex (2,4,7), true, (9287/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 12, 13, 241, 251, 10], ⟨areaIndex (3,4,7), true, (31243/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [222, 235, 239, 242, 32, 268, 266], ⟨areaIndex (0,6,7), true, (49871/500000)⟩⟩, ⟨.polynomial 24, [10, 33, 31], ⟨areaIndex (0,2,4), true, (431831/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,4), true, (431831/1000000)⟩, ⟨areaIndex (0,6,7), true, (49871/500000)⟩, ⟨areaIndex (3,4,7), true, (31243/200000)⟩, ⟨areaIndex (2,4,7), true, (9287/62500)⟩, ⟨areaIndex (3,4,7), false, (76611/200000)⟩, ⟨areaIndex (4,6,8), true, (125191/1000000)⟩, ⟨areaIndex (4,1,6), false, (23167/40000)⟩, ⟨areaIndex (4,5,6), false, (83449/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [31, 1, 30], ⟨areaIndex (0,3,7), true, (308323/1000000)⟩⟩, ⟨.polynomial 28, [4, 259, 248], ⟨areaIndex (2,4,5), true, (5228/15625)⟩⟩, ⟨.polynomial 0, [231, 5, 246], ⟨areaIndex (2,1,7), false, (634903/1000000)⟩⟩, ⟨.polynomial 44, [254, 33, 18], ⟨areaIndex (3,1,7), true, (175217/500000)⟩⟩, ⟨.polynomial 30, [255, 16, 33], ⟨areaIndex (3,1,8), true, (103413/250000)⟩⟩, ⟨.polynomial 31, [252, 21, 244], ⟨areaIndex (4,5,6), true, (289203/1000000)⟩⟩, ⟨.polynomial 45, [5, 250, 277, 2, 10], ⟨areaIndex (0,1,7), true, (2499/15625)⟩⟩, ⟨.polynomial 8, [261, 275, 250, 38, 260, 277, 232], ⟨areaIndex (0,4,6), true, (73973/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,6), true, (73973/500000)⟩, ⟨areaIndex (0,1,7), true, (2499/15625)⟩, ⟨areaIndex (4,5,6), true, (289203/1000000)⟩, ⟨areaIndex (3,1,8), true, (103413/250000)⟩, ⟨areaIndex (3,1,7), true, (175217/500000)⟩, ⟨areaIndex (2,1,7), false, (634903/1000000)⟩, ⟨areaIndex (2,4,5), true, (5228/15625)⟩, ⟨areaIndex (0,3,7), true, (308323/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [251, 274, 3, 40, 261, 18, 27], ⟨areaIndex (2,6,8), true, (115683/1000000)⟩⟩, ⟨.polynomial 12, [7, 260, 3, 113, 268, 263, 27], ⟨areaIndex (2,4,6), true, (155557/1000000)⟩⟩, ⟨.polynomial 34, [10, 261, 36, 276, 289, 23, 239], ⟨areaIndex (0,3,6), true, (20791/200000)⟩⟩, ⟨.polynomial 36, [134, 26, 265, 268, 115, 27, 240], ⟨areaIndex (3,6,7), true, (26291/250000)⟩⟩, ⟨.polynomial 14, [274, 280, 38, 3, 291, 17, 248], ⟨areaIndex (1,6,8), true, (84143/500000)⟩⟩, ⟨.polynomial 15, [24, 5, 3], ⟨areaIndex (0,2,4), true, (108123/250000)⟩⟩, ⟨.polynomial 37, [3, 282, 26], ⟨areaIndex (0,3,8), true, (350039/1000000)⟩⟩, ⟨.polynomial 18, [286, 8, 259], ⟨areaIndex (0,4,1), true, (21621/62500)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,1), true, (21621/62500)⟩, ⟨areaIndex (0,3,8), true, (350039/1000000)⟩, ⟨areaIndex (0,2,4), true, (108123/250000)⟩, ⟨areaIndex (1,6,8), true, (84143/500000)⟩, ⟨areaIndex (3,6,7), true, (26291/250000)⟩, ⟨areaIndex (0,3,6), true, (20791/200000)⟩, ⟨areaIndex (2,4,6), true, (155557/1000000)⟩, ⟨areaIndex (2,6,8), true, (115683/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [267, 4, 31], ⟨areaIndex (3,1,7), true, (350573/1000000)⟩⟩, ⟨.polynomial 20, [268, 29, 4], ⟨areaIndex (3,1,8), true, (41437/100000)⟩⟩, ⟨.polynomial 39, [12, 246], ⟨areaIndex (3,5,6), true, (141299/1000000)⟩⟩, ⟨.polynomial 40, [13, 27], ⟨areaIndex (3,4,5), true, (184613/1000000)⟩⟩, ⟨.polynomial 46, [14, 26], ⟨areaIndex (4,5,1), true, (125469/1000000)⟩⟩, ⟨.polynomial 42, [38, 28], ⟨areaIndex (5,1,6), true, (215667/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨areaIndex (3,4,1), false, (874531/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (815387/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,5,1), false, (815387/1000000)⟩, ⟨areaIndex (3,4,1), false, (874531/1000000)⟩, ⟨areaIndex (5,1,6), true, (215667/1000000)⟩, ⟨areaIndex (4,5,1), true, (125469/1000000)⟩, ⟨areaIndex (3,4,5), true, (184613/1000000)⟩, ⟨areaIndex (3,5,6), true, (141299/1000000)⟩, ⟨areaIndex (3,1,8), true, (41437/100000)⟩, ⟨areaIndex (3,1,7), true, (350573/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [257, 36, 292, 13, 8, 278, 267], ⟨areaIndex (4,1,6), true, (364509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [258, 37, 293, 14, 296, 27, 266], ⟨areaIndex (4,6,7), true, (25823/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [259, 38, 294, 15, 19, 9, 263], ⟨areaIndex (1,6,7), true, (152877/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [258, 271, 20, 298, 12, 280, 9], ⟨areaIndex (3,7,8), true, (82219/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 1, 285, 38, 151, 282, 30], ⟨areaIndex (3,4,6), true, (202929/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [26, 2, 286, 39, 293, 11, 1], ⟨areaIndex (3,6,8), true, (76719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 281, 1, 312, 16, 309], ⟨areaIndex (0,2,6), true, (64551/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 6, 282, 2, 135, 293], ⟨areaIndex (2,1,6), true, (59431/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,1,6), true, (59431/500000)⟩, ⟨areaIndex (0,2,6), true, (64551/500000)⟩, ⟨areaIndex (3,6,8), true, (76719/500000)⟩, ⟨areaIndex (3,4,6), true, (202929/1000000)⟩, ⟨areaIndex (3,7,8), true, (82219/500000)⟩, ⟨areaIndex (1,6,7), true, (152877/1000000)⟩, ⟨areaIndex (4,6,7), true, (25823/250000)⟩, ⟨areaIndex (4,1,6), true, (364509/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 7, 283, 3, 9], ⟨areaIndex (3,4,6), false, (208511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 8, 284, 4, 13, 9], ⟨areaIndex (3,5,6), false, (369187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 9, 285, 5, 262, 234], ⟨areaIndex (4,5,6), false, (8343/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [12, 10, 286, 6, 12], ⟨areaIndex (4,1,6), false, (289301/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 14, 287, 17, 289, 282, 279], ⟨areaIndex (4,6,8), true, (7827/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [2, 276, 11, 284, 265, 4], ⟨areaIndex (3,4,7), false, (95719/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 11, 12, 282, 300, 28], ⟨areaIndex (2,4,7), true, (29779/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 12, 13, 283, 293, 10], ⟨areaIndex (3,4,7), true, (15651/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,7), true, (15651/100000)⟩, ⟨areaIndex (2,4,7), true, (29779/200000)⟩, ⟨areaIndex (3,4,7), false, (95719/250000)⟩, ⟨areaIndex (4,6,8), true, (7827/62500)⟩, ⟨areaIndex (4,1,6), false, (289301/500000)⟩, ⟨areaIndex (4,5,6), false, (8343/20000)⟩, ⟨areaIndex (3,5,6), false, (369187/1000000)⟩, ⟨areaIndex (3,4,6), false, (208511/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [264, 277, 281, 284, 32, 310, 308], ⟨areaIndex (0,6,7), true, (49893/500000)⟩⟩, ⟨.polynomial 24, [10, 33, 31], ⟨areaIndex (0,2,4), true, (86521/200000)⟩⟩, ⟨.polynomial 43, [31, 1, 30], ⟨areaIndex (0,3,7), true, (61781/200000)⟩⟩, ⟨.polynomial 28, [4, 301, 290], ⟨areaIndex (2,4,5), true, (66979/200000)⟩⟩, ⟨.polynomial 0, [273, 5, 288], ⟨areaIndex (2,1,7), false, (3173/5000)⟩⟩, ⟨.polynomial 44, [296, 33, 18], ⟨areaIndex (3,1,7), true, (351041/1000000)⟩⟩, ⟨.polynomial 30, [297, 16, 33], ⟨areaIndex (3,1,8), true, (103681/250000)⟩⟩, ⟨.polynomial 31, [294, 21, 286], ⟨areaIndex (4,5,6), true, (72323/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,5,6), true, (72323/250000)⟩, ⟨areaIndex (3,1,8), true, (103681/250000)⟩, ⟨areaIndex (3,1,7), true, (351041/1000000)⟩, ⟨areaIndex (2,1,7), false, (3173/5000)⟩, ⟨areaIndex (2,4,5), true, (66979/200000)⟩, ⟨areaIndex (0,3,7), true, (61781/200000)⟩, ⟨areaIndex (0,2,4), true, (86521/200000)⟩, ⟨areaIndex (0,6,7), true, (49893/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [5, 292, 319, 2, 10], ⟨areaIndex (0,1,7), true, (160299/1000000)⟩⟩, ⟨.polynomial 8, [303, 317, 292, 38, 302, 319, 274], ⟨areaIndex (0,4,6), true, (148107/1000000)⟩⟩, ⟨.polynomial 33, [293, 316, 3, 40, 303, 18, 27], ⟨areaIndex (2,6,8), true, (58039/500000)⟩⟩, ⟨.polynomial 12, [7, 302, 3, 155, 310, 305, 27], ⟨areaIndex (2,4,6), true, (38927/250000)⟩⟩, ⟨.polynomial 34, [10, 303, 36, 318, 331, 23, 281], ⟨areaIndex (0,3,6), true, (52069/500000)⟩⟩, ⟨.polynomial 36, [176, 26, 307, 310, 157, 27, 282], ⟨areaIndex (3,6,7), true, (105233/1000000)⟩⟩, ⟨.polynomial 14, [316, 322, 38, 3, 333, 17, 290], ⟨areaIndex (1,6,8), true, (84307/500000)⟩⟩, ⟨.polynomial 15, [24, 5, 3], ⟨areaIndex (0,2,4), true, (432917/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,2,4), true, (432917/1000000)⟩, ⟨areaIndex (1,6,8), true, (84307/500000)⟩, ⟨areaIndex (3,6,7), true, (105233/1000000)⟩, ⟨areaIndex (0,3,6), true, (52069/500000)⟩, ⟨areaIndex (2,4,6), true, (38927/250000)⟩, ⟨areaIndex (2,6,8), true, (58039/500000)⟩, ⟨areaIndex (0,4,6), true, (148107/1000000)⟩, ⟨areaIndex (0,1,7), true, (160299/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [3, 324, 26], ⟨areaIndex (0,3,8), true, (21911/62500)⟩⟩, ⟨.polynomial 18, [328, 8, 301], ⟨areaIndex (0,4,1), true, (346299/1000000)⟩⟩, ⟨.polynomial 38, [309, 4, 31], ⟨areaIndex (3,1,7), true, (35111/100000)⟩⟩, ⟨.polynomial 20, [310, 29, 4], ⟨areaIndex (3,1,8), true, (103763/250000)⟩⟩, ⟨.polynomial 39, [12, 288], ⟨areaIndex (3,5,6), true, (70671/500000)⟩⟩, ⟨.polynomial 40, [13, 27], ⟨areaIndex (3,4,5), true, (18489/100000)⟩⟩, ⟨.polynomial 46, [14, 26], ⟨areaIndex (4,5,1), true, (12567/100000)⟩⟩, ⟨.polynomial 42, [38, 28], ⟨areaIndex (5,1,6), true, (3373/15625)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,1,6), true, (3373/15625)⟩, ⟨areaIndex (4,5,1), true, (12567/100000)⟩, ⟨areaIndex (3,4,5), true, (18489/100000)⟩, ⟨areaIndex (3,5,6), true, (70671/500000)⟩, ⟨areaIndex (3,1,8), true, (103763/250000)⟩, ⟨areaIndex (3,1,7), true, (35111/100000)⟩, ⟨areaIndex (0,4,1), true, (346299/1000000)⟩, ⟨areaIndex (0,3,8), true, (21911/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [1], ⟨areaIndex (3,4,1), false, (87433/100000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (81511/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [299, 36, 334, 13, 8, 320, 309], ⟨areaIndex (4,1,6), true, (45581/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [300, 37, 335, 14, 338, 27, 308], ⟨areaIndex (4,6,7), true, (5167/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [301, 38, 336, 15, 19, 9, 305], ⟨areaIndex (1,6,7), true, (153103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [300, 313, 20, 340, 12, 322, 9], ⟨areaIndex (3,7,8), true, (41147/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 1, 327, 38, 193, 324, 30], ⟨areaIndex (3,4,6), true, (203037/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [26, 2, 328, 39, 335, 11, 1], ⟨areaIndex (3,6,8), true, (38401/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,8), true, (38401/250000)⟩, ⟨areaIndex (3,4,6), true, (203037/1000000)⟩, ⟨areaIndex (3,7,8), true, (41147/250000)⟩, ⟨areaIndex (1,6,7), true, (153103/1000000)⟩, ⟨areaIndex (4,6,7), true, (5167/50000)⟩, ⟨areaIndex (4,1,6), true, (45581/125000)⟩, ⟨areaIndex (3,5,1), false, (81511/100000)⟩, ⟨areaIndex (3,4,1), false, (87433/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 323, 1, 354, 16, 351], ⟨areaIndex (0,2,6), true, (32289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 6, 324, 2, 177, 335], ⟨areaIndex (2,1,6), true, (118907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 7, 325, 3, 9], ⟨areaIndex (3,4,6), false, (208341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 8, 326, 4, 13, 9], ⟨areaIndex (3,5,6), false, (184397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 9, 327, 5, 304, 276], ⟨areaIndex (4,5,6), false, (417099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [12, 10, 328, 6, 12], ⟨areaIndex (4,1,6), false, (578293/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 14, 329, 17, 331, 324, 321], ⟨areaIndex (4,6,8), true, (31313/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [2, 318, 11, 326, 307, 4], ⟨areaIndex (3,4,7), false, (382783/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,7), false, (382783/1000000)⟩, ⟨areaIndex (4,6,8), true, (31313/250000)⟩, ⟨areaIndex (4,1,6), false, (578293/1000000)⟩, ⟨areaIndex (4,5,6), false, (417099/1000000)⟩, ⟨areaIndex (3,5,6), false, (184397/500000)⟩, ⟨areaIndex (3,4,6), false, (208341/500000)⟩, ⟨areaIndex (2,1,6), true, (118907/1000000)⟩, ⟨areaIndex (0,2,6), true, (32289/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 11, 12, 324, 342, 28], ⟨areaIndex (2,4,7), true, (149057/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 12, 13, 325, 335, 10], ⟨areaIndex (3,4,7), true, (39167/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [306, 319, 323, 326, 32, 352, 350], ⟨areaIndex (0,6,7), true, (49903/500000)⟩⟩, ⟨.polynomial 24, [10, 33, 31], ⟨areaIndex (0,2,4), true, (432971/1000000)⟩⟩, ⟨.polynomial 43, [31, 1, 30], ⟨areaIndex (0,3,7), true, (309177/1000000)⟩⟩, ⟨.polynomial 28, [4, 343, 332], ⟨areaIndex (2,4,5), true, (335057/1000000)⟩⟩, ⟨.polynomial 0, [315, 5, 330], ⟨areaIndex (2,1,7), false, (317219/500000)⟩⟩, ⟨.polynomial 44, [338, 33, 18], ⟨areaIndex (3,1,7), true, (43917/125000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,1,7), true, (43917/125000)⟩, ⟨areaIndex (2,1,7), false, (317219/500000)⟩, ⟨areaIndex (2,4,5), true, (335057/1000000)⟩, ⟨areaIndex (0,3,7), true, (309177/1000000)⟩, ⟨areaIndex (0,2,4), true, (432971/1000000)⟩, ⟨areaIndex (0,6,7), true, (49903/500000)⟩, ⟨areaIndex (3,4,7), true, (39167/250000)⟩, ⟨areaIndex (2,4,7), true, (149057/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [339, 16, 33], ⟨areaIndex (3,1,8), true, (207609/500000)⟩⟩, ⟨.polynomial 31, [336, 21, 328], ⟨areaIndex (4,5,6), true, (14467/50000)⟩⟩, ⟨.polynomial 45, [5, 334, 361, 2, 10], ⟨areaIndex (0,1,7), true, (40119/250000)⟩⟩, ⟨.polynomial 8, [345, 359, 334, 38, 344, 361, 316], ⟨areaIndex (0,4,6), true, (148181/1000000)⟩⟩, ⟨.polynomial 33, [335, 358, 3, 40, 345, 18, 27], ⟨areaIndex (2,6,8), true, (116269/1000000)⟩⟩, ⟨.polynomial 12, [7, 344, 3, 197, 352, 347, 27], ⟨areaIndex (2,4,6), true, (77893/500000)⟩⟩, ⟨.polynomial 34, [10, 345, 36, 360, 373, 23, 323], ⟨areaIndex (0,3,6), true, (104227/1000000)⟩⟩, ⟨.polynomial 36, [218, 26, 349, 352, 199, 27, 324], ⟨areaIndex (3,6,7), true, (105267/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,6,7), true, (105267/1000000)⟩, ⟨areaIndex (0,3,6), true, (104227/1000000)⟩, ⟨areaIndex (2,4,6), true, (77893/500000)⟩, ⟨areaIndex (2,6,8), true, (116269/1000000)⟩, ⟨areaIndex (0,4,6), true, (148181/1000000)⟩, ⟨areaIndex (0,1,7), true, (40119/250000)⟩, ⟨areaIndex (4,5,6), true, (14467/50000)⟩, ⟨areaIndex (3,1,8), true, (207609/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 14, [358, 364, 38, 3, 375, 17, 332], ⟨areaIndex (1,6,8), true, (84387/500000)⟩⟩, ⟨.polynomial 15, [24, 5, 3], ⟨areaIndex (0,2,4), true, (433123/1000000)⟩⟩, ⟨.polynomial 37, [3, 366, 26], ⟨areaIndex (0,3,8), true, (350831/1000000)⟩⟩, ⟨.polynomial 18, [370, 8, 343], ⟨areaIndex (0,4,1), true, (86619/250000)⟩⟩, ⟨.polynomial 38, [351, 4, 31], ⟨areaIndex (3,1,7), true, (35137/100000)⟩⟩, ⟨.polynomial 20, [352, 29, 4], ⟨areaIndex (3,1,8), true, (207689/500000)⟩⟩, ⟨.polynomial 39, [12, 330], ⟨areaIndex (3,5,6), true, (70683/500000)⟩⟩, ⟨.polynomial 40, [13, 27], ⟨areaIndex (3,4,5), true, (23129/125000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,5), true, (23129/125000)⟩, ⟨areaIndex (3,5,6), true, (70683/500000)⟩, ⟨areaIndex (3,1,8), true, (207689/500000)⟩, ⟨areaIndex (3,1,7), true, (35137/100000)⟩, ⟨areaIndex (0,4,1), true, (86619/250000)⟩, ⟨areaIndex (0,3,8), true, (350831/1000000)⟩, ⟨areaIndex (0,2,4), true, (433123/1000000)⟩, ⟨areaIndex (1,6,8), true, (84387/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [14, 26], ⟨areaIndex (4,5,1), true, (62889/500000)⟩⟩, ⟨.polynomial 42, [38, 28], ⟨areaIndex (5,1,6), true, (215973/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨areaIndex (3,4,1), false, (437111/500000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (101871/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [341, 36, 376, 13, 8, 362, 351], ⟨areaIndex (4,1,6), true, (72943/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [342, 37, 377, 14, 380, 27, 350], ⟨areaIndex (4,6,7), true, (51683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [343, 38, 378, 15, 19, 9, 347], ⟨areaIndex (1,6,7), true, (38303/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [342, 355, 20, 382, 12, 364, 9], ⟨areaIndex (3,7,8), true, (8233/50000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,7,8), true, (8233/50000)⟩, ⟨areaIndex (1,6,7), true, (38303/250000)⟩, ⟨areaIndex (4,6,7), true, (51683/500000)⟩, ⟨areaIndex (4,1,6), true, (72943/200000)⟩, ⟨areaIndex (3,5,1), false, (101871/125000)⟩, ⟨areaIndex (3,4,1), false, (437111/500000)⟩, ⟨areaIndex (5,1,6), true, (215973/1000000)⟩, ⟨areaIndex (4,5,1), true, (62889/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 1, 369, 38, 235, 366, 30], ⟨areaIndex (3,4,6), true, (101547/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [26, 2, 370, 39, 377, 11, 1], ⟨areaIndex (3,6,8), true, (76843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 365, 1, 396, 16, 393], ⟨areaIndex (0,2,6), true, (64591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 6, 366, 2, 219, 377], ⟨areaIndex (2,1,6), true, (11893/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 7, 367, 3, 9], ⟨areaIndex (3,4,6), false, (416507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 8, 368, 4, 345, 317], ⟨areaIndex (4,5,6), false, (417071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [11, 9, 369, 5, 11], ⟨areaIndex (4,1,6), false, (36133/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 13, 370, 16, 372, 365, 362], ⟨areaIndex (4,6,8), true, (125263/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,6,8), true, (125263/1000000)⟩, ⟨areaIndex (4,1,6), false, (36133/62500)⟩, ⟨areaIndex (4,5,6), false, (417071/1000000)⟩, ⟨areaIndex (3,4,6), false, (416507/1000000)⟩, ⟨areaIndex (2,1,6), true, (11893/100000)⟩, ⟨areaIndex (0,2,6), true, (64591/500000)⟩, ⟨areaIndex (3,6,8), true, (76843/500000)⟩, ⟨areaIndex (3,4,6), true, (101547/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [2, 359, 10, 367, 348, 3], ⟨areaIndex (3,4,7), false, (191367/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 10, 11, 365, 383, 27], ⟨areaIndex (2,4,7), true, (149143/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 11, 12, 366, 376, 9], ⟨areaIndex (3,4,7), true, (156753/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [347, 360, 364, 367, 31, 393, 391], ⟨areaIndex (0,6,7), true, (19963/200000)⟩⟩, ⟨.polynomial 24, [9, 32, 30], ⟨areaIndex (0,2,4), true, (433149/1000000)⟩⟩, ⟨.polynomial 43, [30, 1, 29], ⟨areaIndex (0,3,7), true, (309309/1000000)⟩⟩, ⟨.polynomial 28, [4, 384, 373], ⟨areaIndex (2,4,5), true, (335143/1000000)⟩⟩, ⟨.polynomial 0, [356, 5, 371], ⟨areaIndex (2,1,7), false, (39647/62500)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,1,7), false, (39647/62500)⟩, ⟨areaIndex (2,4,5), true, (335143/1000000)⟩, ⟨areaIndex (0,3,7), true, (309309/1000000)⟩, ⟨areaIndex (0,2,4), true, (433149/1000000)⟩, ⟨areaIndex (0,6,7), true, (19963/200000)⟩, ⟨areaIndex (3,4,7), true, (156753/1000000)⟩, ⟨areaIndex (2,4,7), true, (149143/1000000)⟩, ⟨areaIndex (3,4,7), false, (191367/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [379, 32, 17], ⟨areaIndex (3,1,7), true, (351479/1000000)⟩⟩, ⟨.polynomial 30, [380, 15, 32], ⟨areaIndex (3,1,8), true, (20773/50000)⟩⟩, ⟨.polynomial 31, [377, 20, 369], ⟨areaIndex (4,5,6), true, (144683/500000)⟩⟩, ⟨.polynomial 45, [5, 375, 402, 2, 10], ⟨areaIndex (0,1,7), true, (160563/1000000)⟩⟩, ⟨.polynomial 8, [386, 400, 375, 37, 385, 402, 357], ⟨areaIndex (0,4,6), true, (148217/1000000)⟩⟩, ⟨.polynomial 33, [376, 399, 3, 39, 386, 17, 26], ⟨areaIndex (2,6,8), true, (58183/500000)⟩⟩, ⟨.polynomial 12, [7, 385, 3, 238, 393, 388, 26], ⟨areaIndex (2,4,6), true, (77913/500000)⟩⟩, ⟨.polynomial 34, [10, 386, 35, 401, 414, 22, 364], ⟨areaIndex (0,3,6), true, (10427/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,6), true, (10427/100000)⟩, ⟨areaIndex (2,4,6), true, (77913/500000)⟩, ⟨areaIndex (2,6,8), true, (58183/500000)⟩, ⟨areaIndex (0,4,6), true, (148217/1000000)⟩, ⟨areaIndex (0,1,7), true, (160563/1000000)⟩, ⟨areaIndex (4,5,6), true, (144683/500000)⟩, ⟨areaIndex (3,1,8), true, (20773/50000)⟩, ⟨areaIndex (3,1,7), true, (351479/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [259, 25, 390, 393, 240, 26, 365], ⟨areaIndex (3,6,7), true, (105283/1000000)⟩⟩, ⟨.polynomial 14, [399, 405, 37, 3, 416, 17, 373], ⟨areaIndex (1,6,8), true, (84427/500000)⟩⟩, ⟨.polynomial 15, [23, 5, 3], ⟨areaIndex (0,2,4), true, (17329/40000)⟩⟩, ⟨.polynomial 37, [3, 407, 25], ⟨areaIndex (0,3,8), true, (87739/250000)⟩⟩, ⟨.polynomial 18, [411, 8, 384], ⟨areaIndex (0,4,1), true, (346563/1000000)⟩⟩, ⟨.polynomial 38, [392, 4, 30], ⟨areaIndex (3,1,7), true, (70299/200000)⟩⟩, ⟨.polynomial 20, [393, 28, 4], ⟨areaIndex (3,1,8), true, (20777/50000)⟩⟩, ⟨.polynomial 46, [12, 24], ⟨areaIndex (4,5,1), true, (31459/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,5,1), true, (31459/250000)⟩, ⟨areaIndex (3,1,8), true, (20777/50000)⟩, ⟨areaIndex (3,1,7), true, (70299/200000)⟩, ⟨areaIndex (0,4,1), true, (346563/1000000)⟩, ⟨areaIndex (0,3,8), true, (87739/250000)⟩, ⟨areaIndex (0,2,4), true, (17329/40000)⟩, ⟨areaIndex (1,6,8), true, (84427/500000)⟩, ⟨areaIndex (3,6,7), true, (105283/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 23, [0], ⟨areaIndex (3,4,1), false, (218541/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [378, 31, 413, 9, 4, 399, 388], ⟨areaIndex (4,1,6), true, (91187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [379, 32, 414, 10, 417, 23, 387], ⟨areaIndex (4,6,7), true, (5169/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [380, 33, 415, 11, 15, 5, 384], ⟨areaIndex (1,6,7), true, (76633/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [379, 392, 16, 419, 8, 401, 5], ⟨areaIndex (3,7,8), true, (32939/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [21, 1, 406, 33, 272, 403, 26], ⟨areaIndex (3,4,6), true, (50781/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [22, 2, 407, 34, 414, 7, 1], ⟨areaIndex (3,6,8), true, (153727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [6, 5, 402, 1, 433, 12, 430], ⟨areaIndex (0,2,6), true, (25839/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,2,6), true, (25839/200000)⟩, ⟨areaIndex (3,6,8), true, (153727/1000000)⟩, ⟨areaIndex (3,4,6), true, (50781/250000)⟩, ⟨areaIndex (3,7,8), true, (32939/200000)⟩, ⟨areaIndex (1,6,7), true, (76633/500000)⟩, ⟨areaIndex (4,6,7), true, (5169/50000)⟩, ⟨areaIndex (4,1,6), true, (91187/250000)⟩, ⟨areaIndex (3,4,1), false, (218541/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [7, 6, 403, 2, 256, 414], ⟨areaIndex (2,1,6), true, (59471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [8, 7, 404, 3, 8], ⟨areaIndex (3,4,6), false, (13013/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 8, 405, 4, 382, 354], ⟨areaIndex (4,5,6), false, (417057/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [0, 394, 8, 402, 383, 1], ⟨areaIndex (3,4,7), false, (382709/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [380, 393, 397, 400, 23, 426, 424], ⟨areaIndex (0,6,7), true, (99819/1000000)⟩⟩, ⟨.polynomial 24, [5, 24, 22], ⟨areaIndex (0,2,4), true, (216619/500000)⟩⟩, ⟨.polynomial 43, [22, 1, 21], ⟨areaIndex (0,3,7), true, (77343/250000)⟩⟩, ⟨.polynomial 29, [6, 416, 11], ⟨areaIndex (2,1,7), true, (45651/125000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,1,7), true, (45651/125000)⟩, ⟨areaIndex (0,3,7), true, (77343/250000)⟩, ⟨areaIndex (0,2,4), true, (216619/500000)⟩, ⟨areaIndex (0,6,7), true, (99819/1000000)⟩, ⟨areaIndex (3,4,7), false, (382709/1000000)⟩, ⟨areaIndex (4,5,6), false, (417057/1000000)⟩, ⟨areaIndex (3,4,6), false, (13013/31250)⟩, ⟨areaIndex (2,1,6), true, (59471/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [411, 23, 12], ⟨areaIndex (3,1,7), true, (351549/1000000)⟩⟩, ⟨.polynomial 45, [2, 405, 432, 0, 5], ⟨areaIndex (0,1,7), true, (80303/500000)⟩⟩, ⟨.polynomial 34, [4, 413, 21, 428, 441, 12, 391], ⟨areaIndex (0,3,6), true, (26073/250000)⟩⟩, ⟨.polynomial 37, [0, 431, 12], ⟨areaIndex (0,3,8), true, (351019/1000000)⟩⟩, ⟨.polynomial 18, [435, 2, 408], ⟨areaIndex (0,4,1), true, (173303/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,1), true, (173303/500000)⟩, ⟨areaIndex (0,3,8), true, (351019/1000000)⟩, ⟨areaIndex (0,3,6), true, (26073/250000)⟩, ⟨areaIndex (0,1,7), true, (80303/500000)⟩, ⟨areaIndex (3,1,7), true, (351549/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-351019/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-173303/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-45651/125000),[])]
def factor9 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
def factor13 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation14
def factor14 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
def factor15 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (351019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((351019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (173303/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((173303/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (45651/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((45651/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((62343/500000),(264767/500000)), ((1547/12500),(71333/125000)), ((32027/62500),(866453/1000000)), ((520697/1000000),(866453/1000000)), ((520697/1000000),(866453/1000000)), ((520697/1000000),(875281/1000000)), ((228297/1000000),(294019/500000)), ((125219/1000000),(231977/500000)), ((51757/125000),(220/251)), ((47707/125000),(779907/1000000)), ((176877/250000),1), ((173057/1000000),(31657/55000)), ((1547/12500),(31657/55000)), ((861/1250),1)]

def box0 : Box := [((31/251),(529889/1000000)), ((31/251),(31657/55000)), ((467779/1000000),(874411/1000000)), ((501273/1000000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((207717/1000000),(30909/50000)), ((2477/20000),(234603/500000)), ((191453/500000),(220/251)), ((177723/500000),(156699/200000)), ((656457/1000000),1), ((33997/250000),(31657/55000)), ((31/251),(31657/55000)), ((132969/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(33997/250000)⟩, ⟨1,0,false,(529889/1000000)⟩, ⟨2,2,false,(874411/1000000)⟩, ⟨2,10,true,(656457/1000000)⟩, ⟨3,3,true,(501273/1000000)⟩, ⟨4,13,true,(132969/200000)⟩, ⟨5,7,true,(2477/20000)⟩, ⟨6,6,true,(207717/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(529889/1000000)), ((31/251),(31657/55000)), ((97273/200000),(874411/1000000)), ((501273/1000000),(874411/1000000)), ((501273/1000000),(874411/1000000)), ((501273/1000000),(220/251)), ((207717/1000000),(30909/50000)), ((2477/20000),(29071/62500)), ((199629/500000),(220/251)), ((91833/250000),(156699/200000)), ((656457/1000000),1), ((33997/250000),(31657/55000)), ((31/251),(31657/55000)), ((132969/200000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(29071/62500)⟩, ⟨8,8,true,(199629/500000)⟩, ⟨9,9,true,(91833/250000)⟩, ⟨10,5,true,(501273/1000000)⟩, ⟨11,2,true,(97273/200000)⟩, ⟨11,4,false,(874411/1000000)⟩, ⟨12,3,false,(874411/1000000)⟩, ⟨12,4,true,(501273/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((2477/20000),(529889/1000000)), ((30891/250000),(574571/1000000)), ((97273/200000),(217359/250000)), ((501273/1000000),(874411/1000000)), ((501273/1000000),(874411/1000000)), ((501273/1000000),(220/251)), ((207717/1000000),(121203/200000)), ((2477/20000),(29071/62500)), ((199629/500000),(220/251)), ((91833/250000),(156699/200000)), ((42997/62500),1), ((162119/1000000),(31657/55000)), ((30891/250000),(31657/55000)), ((132969/200000),1)]
def cutGroup2 : List Cut := [⟨13,1,false,(574571/1000000)⟩, ⟨14,6,false,(121203/200000)⟩, ⟨15,0,true,(2477/20000)⟩, ⟨16,1,true,(30891/250000)⟩, ⟨0,11,true,(162119/1000000)⟩, ⟨17,12,true,(30891/250000)⟩, ⟨2,2,false,(217359/250000)⟩, ⟨2,10,true,(42997/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((2477/20000),(529889/1000000)), ((30891/250000),(574571/1000000)), ((97273/200000),(217359/250000)), ((32027/62500),(874411/1000000)), ((501273/1000000),(874411/1000000)), ((501273/1000000),(43807/50000)), ((220589/1000000),(121203/200000)), ((62343/500000),(23229/50000)), ((406269/1000000),(220/251)), ((91833/250000),(15649/20000)), ((42997/62500),1), ((162119/1000000),(31657/55000)), ((30891/250000),(31657/55000)), ((135621/200000),1)]
def cutGroup3 : List Cut := [⟨3,3,true,(32027/62500)⟩, ⟨4,5,false,(43807/50000)⟩, ⟨4,13,true,(135621/200000)⟩, ⟨5,7,true,(62343/500000)⟩, ⟨6,6,true,(220589/1000000)⟩, ⟨18,9,false,(15649/20000)⟩, ⟨7,7,false,(23229/50000)⟩, ⟨8,8,true,(406269/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((2477/20000),(529889/1000000)), ((30891/250000),(572137/1000000)), ((501273/1000000),(217359/250000)), ((32027/62500),(217359/250000)), ((32027/62500),(217359/250000)), ((32027/62500),(43807/50000)), ((220589/1000000),(297733/500000)), ((62343/500000),(23229/50000)), ((406269/1000000),(220/251)), ((187359/500000),(15649/20000)), ((42997/62500),1), ((162119/1000000),(31657/55000)), ((30891/250000),(31657/55000)), ((135621/200000),1)]
def cutGroup4 : List Cut := [⟨9,9,true,(187359/500000)⟩, ⟨10,5,true,(32027/62500)⟩, ⟨11,2,true,(501273/1000000)⟩, ⟨11,4,false,(217359/250000)⟩, ⟨12,3,false,(217359/250000)⟩, ⟨12,4,true,(32027/62500)⟩, ⟨13,1,false,(572137/1000000)⟩, ⟨14,6,false,(297733/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62343/500000),(264767/500000)), ((1547/12500),(572137/1000000)), ((501273/1000000),(866453/1000000)), ((102557/200000),(217359/250000)), ((32027/62500),(217359/250000)), ((32027/62500),(43807/50000)), ((220589/1000000),(297733/500000)), ((62343/500000),(23229/50000)), ((406269/1000000),(220/251)), ((187359/500000),(15649/20000)), ((176877/250000),1), ((173057/1000000),(31657/55000)), ((1547/12500),(31657/55000)), ((135621/200000),1)]
def cutGroup5 : List Cut := [⟨15,0,true,(62343/500000)⟩, ⟨16,1,true,(1547/12500)⟩, ⟨0,11,true,(173057/1000000)⟩, ⟨1,0,false,(264767/500000)⟩, ⟨17,12,true,(1547/12500)⟩, ⟨2,2,false,(866453/1000000)⟩, ⟨2,10,true,(176877/250000)⟩, ⟨19,3,true,(102557/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62343/500000),(264767/500000)), ((1547/12500),(572137/1000000)), ((501273/1000000),(866453/1000000)), ((520697/1000000),(217359/250000)), ((32027/62500),(217359/250000)), ((32027/62500),(875281/1000000)), ((228297/1000000),(297733/500000)), ((125219/1000000),(231977/500000)), ((51757/125000),(220/251)), ((187359/500000),(779907/1000000)), ((176877/250000),1), ((173057/1000000),(31657/55000)), ((1547/12500),(31657/55000)), ((861/1250),1)]
def cutGroup6 : List Cut := [⟨3,3,true,(520697/1000000)⟩, ⟨4,5,false,(875281/1000000)⟩, ⟨4,13,true,(861/1250)⟩, ⟨5,7,true,(125219/1000000)⟩, ⟨6,6,true,(228297/1000000)⟩, ⟨18,9,false,(779907/1000000)⟩, ⟨7,7,false,(231977/500000)⟩, ⟨8,8,true,(51757/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨9,9,true,(47707/125000)⟩, ⟨10,5,true,(520697/1000000)⟩, ⟨11,2,true,(32027/62500)⟩, ⟨11,4,false,(866453/1000000)⟩, ⟨12,3,false,(866453/1000000)⟩, ⟨12,4,true,(520697/1000000)⟩, ⟨13,1,false,(71333/125000)⟩, ⟨14,6,false,(294019/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAPR hBFP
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
  exact coordinate_bounds p hbox hs hstate48


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAEP hAPR hBFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAEP hAPR hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRppmpp
