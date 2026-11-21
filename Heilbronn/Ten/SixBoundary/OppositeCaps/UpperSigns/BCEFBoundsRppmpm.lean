module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route BoundsRppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.BoundsRppmpm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf2 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb3 := (Bracket.fact (2,7,4) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb4 := (Bracket.fact (7,0,5) false) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb7 := (Bracket.fact (6,2,1) false) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb9 := (Bracket.fact (7,8,0) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb10 := (Bracket.fact (7,8,2) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,2) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,2) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb15 := (Bracket.fact (6,9,4) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb17 := (Bracket.fact (2,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 27, 22], ⟨areaIndex (3,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 0, [2, 32, 23], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [60, 34, 53, 45, 15], ⟨areaIndex (2,3,1), true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [35, 29, 34, 31, 1], ⟨areaIndex (3,4,6), true, (105997/1000000)⟩⟩, ⟨.polynomial 3, [59, 36, 51, 1, 8], ⟨areaIndex (0,3,1), true, (53977/500000)⟩⟩, ⟨.polynomial 4, [2, 27, 43, 32, 6], ⟨areaIndex (2,1,7), true, (146537/1000000)⟩⟩, ⟨.polynomial 5, [55, 28, 52, 33, 5], ⟨areaIndex (0,1,7), true, (102863/1000000)⟩⟩, ⟨.polynomial 6, [35, 43, 33, 45, 34, 44, 14], ⟨areaIndex (1,6,7), true, (3507/31250)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,6,7), true, (3507/31250)⟩, ⟨areaIndex (0,1,7), true, (102863/1000000)⟩, ⟨areaIndex (2,1,7), true, (146537/1000000)⟩, ⟨areaIndex (0,3,1), true, (53977/500000)⟩, ⟨areaIndex (3,4,6), true, (105997/1000000)⟩, ⟨areaIndex (2,3,1), true, (107811/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (3,4,7), false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [40, 62, 55, 50, 3, 45, 21], ⟨areaIndex (2,1,6), true, (29943/250000)⟩⟩, ⟨.polynomial 8, [67, 33, 61, 46, 65, 5, 15], ⟨areaIndex (0,4,6), true, (21899/200000)⟩⟩, ⟨.polynomial 9, [60, 0, 6], ⟨areaIndex (0,3,4), true, (77123/250000)⟩⟩, ⟨.polynomial 10, [57, 4, 33], ⟨areaIndex (0,4,1), true, (288863/1000000)⟩⟩, ⟨.polynomial 11, [2, 56, 31], ⟨areaIndex (0,4,8), true, (59099/200000)⟩⟩, ⟨.polynomial 12, [55, 50, 9], ⟨areaIndex (2,3,4), true, (291997/1000000)⟩⟩, ⟨.polynomial 13, [36, 34, 6], ⟨areaIndex (4,1,6), true, (18639/62500)⟩⟩, ⟨.polynomial 14, [3, 26], ⟨areaIndex (0,5,1), true, (23507/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (23507/250000)⟩, ⟨areaIndex (4,1,6), true, (18639/62500)⟩, ⟨areaIndex (2,3,4), true, (291997/1000000)⟩, ⟨areaIndex (0,4,8), true, (59099/200000)⟩, ⟨areaIndex (0,4,1), true, (288863/1000000)⟩, ⟨areaIndex (0,3,4), true, (77123/250000)⟩, ⟨areaIndex (0,4,6), true, (21899/200000)⟩, ⟨areaIndex (2,1,6), true, (29943/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [2], ⟨areaIndex (2,3,1), true, (291997/1000000)⟩⟩, ⟨.polynomial 16, [49], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 44, 63, 68, 5, 48, 36], ⟨areaIndex (4,6,8), true, (117513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [29, 41, 12, 65, 28, 27], ⟨areaIndex (0,7,8), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, true⟩, [30, 42, 13, 66, 34, 27, 25], ⟨areaIndex (2,3,7), false, (126401/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [31, 43, 14, 67, 75, 58, 12], ⟨areaIndex (2,6,7), true, (48153/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [32, 44, 15, 68, 11, 54], ⟨areaIndex (3,4,7), true, (24763/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [33, 45, 16, 69, 18, 24], ⟨areaIndex (3,1,7), false, (646653/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,1,7), false, (646653/1000000)⟩, ⟨areaIndex (3,4,7), true, (24763/200000)⟩, ⟨areaIndex (2,6,7), true, (48153/500000)⟩, ⟨areaIndex (2,3,7), false, (126401/200000)⟩, ⟨areaIndex (0,7,8), false, (659989/1000000)⟩, ⟨areaIndex (4,6,8), true, (117513/1000000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (291997/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [33, 5, 68, 14, 34, 24], ⟨areaIndex (4,1,6), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 40, 69, 70, 83, 66, 65], ⟨areaIndex (2,3,6), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [33, 22, 63, 0, 82, 78, 74], ⟨areaIndex (0,5,6), true, (27401/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [34, 23, 64, 1, 82, 22, 15], ⟨areaIndex (0,1,6), true, (32621/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 24, 65, 2, 81, 77, 74], ⟨areaIndex (0,6,7), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 25, 66, 3, 63, 58, 54], ⟨areaIndex (5,1,6), true, (186419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [9, 56, 8, 4, 65, 60, 48], ⟨areaIndex (4,6,8), true, (12037/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [35, 53, 25, 67, 38, 36], ⟨areaIndex (2,3,7), false, (294981/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,7), false, (294981/500000)⟩, ⟨areaIndex (4,6,8), true, (12037/100000)⟩, ⟨areaIndex (5,1,6), true, (186419/1000000)⟩, ⟨areaIndex (0,6,7), true, (119209/1000000)⟩, ⟨areaIndex (0,1,6), true, (32621/250000)⟩, ⟨areaIndex (0,5,6), true, (27401/125000)⟩, ⟨areaIndex (2,3,6), true, (119209/1000000)⟩, ⟨areaIndex (4,1,6), false, (659989/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 17, 60, 28, 90, 89, 87], ⟨areaIndex (0,2,6), true, (5009/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [34, 18, 61, 29, 35, 15], ⟨areaIndex (4,5,6), false, (481909/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 26, 60, 62, 66, 11], ⟨areaIndex (3,4,6), true, (7351/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 51, 55, 58, 92, 91, 2], ⟨areaIndex (0,2,7), true, (123527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 52, 56, 59, 24, 20, 8], ⟨areaIndex (0,1,7), true, (138663/1000000)⟩⟩, ⟨.polynomial 17, [83, 0, 59], ⟨areaIndex (0,4,1), true, (324663/1000000)⟩⟩, ⟨.polynomial 18, [9, 82, 53], ⟨areaIndex (0,7,8), true, (305209/1000000)⟩⟩, ⟨.polynomial 19, [13, 76, 4], ⟨areaIndex (2,3,4), true, (13193/40000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (13193/40000)⟩, ⟨areaIndex (0,7,8), true, (305209/1000000)⟩, ⟨areaIndex (0,4,1), true, (324663/1000000)⟩, ⟨areaIndex (0,1,7), true, (138663/1000000)⟩, ⟨areaIndex (0,2,7), true, (123527/1000000)⟩, ⟨areaIndex (3,4,6), true, (7351/62500)⟩, ⟨areaIndex (4,5,6), false, (481909/1000000)⟩, ⟨areaIndex (0,2,6), true, (5009/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 20, [14, 18, 66], ⟨areaIndex (2,3,7), true, (61703/200000)⟩⟩, ⟨.polynomial 21, [78, 74, 10], ⟨areaIndex (2,4,8), true, (30637/100000)⟩⟩, ⟨.polynomial 3, [97, 74, 4, 25, 46], ⟨areaIndex (0,3,1), true, (36359/200000)⟩⟩, ⟨.polynomial 22, [82, 71, 67, 26, 80, 72, 44], ⟨areaIndex (2,5,6), true, (83791/500000)⟩⟩, ⟨.polynomial 23, [17, 66, 60, 6, 15, 69, 19], ⟨areaIndex (0,5,7), true, (19789/200000)⟩⟩, ⟨.polynomial 24, [1, 67, 61, 83, 23, 70, 20], ⟨areaIndex (2,5,7), true, (101441/1000000)⟩⟩, ⟨.polynomial 8, [104, 70, 98, 83, 102, 11, 52], ⟨areaIndex (0,4,6), true, (55987/500000)⟩⟩, ⟨.polynomial 25, [9, 63, 69, 20, 93, 17, 13], ⟨areaIndex (0,1,7), true, (140933/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,1,7), true, (140933/1000000)⟩, ⟨areaIndex (0,4,6), true, (55987/500000)⟩, ⟨areaIndex (2,5,7), true, (101441/1000000)⟩, ⟨areaIndex (0,5,7), true, (19789/200000)⟩, ⟨areaIndex (2,5,6), true, (83791/500000)⟩, ⟨areaIndex (0,3,1), true, (36359/200000)⟩, ⟨areaIndex (2,4,8), true, (30637/100000)⟩, ⟨areaIndex (2,3,7), true, (61703/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [77, 26, 82, 74, 31, 64, 54], ⟨areaIndex (1,6,7), true, (121373/1000000)⟩⟩, ⟨.polynomial 9, [99, 2, 14], ⟨areaIndex (0,3,4), true, (32259/100000)⟩⟩, ⟨.polynomial 27, [96, 5, 73], ⟨areaIndex (0,4,5), true, (56989/200000)⟩⟩, ⟨.polynomial 10, [97, 3, 73], ⟨areaIndex (0,4,1), true, (326933/1000000)⟩⟩, ⟨.polynomial 28, [88, 6, 75], ⟨areaIndex (2,4,5), true, (287441/1000000)⟩⟩, ⟨.polynomial 13, [75, 73, 4], ⟨areaIndex (4,1,6), true, (307373/1000000)⟩⟩, ⟨.polynomial 14, [2, 65], ⟨areaIndex (0,5,1), true, (106421/1000000)⟩⟩, ⟨.polynomial 15, [15], ⟨areaIndex (2,3,1), true, (13193/40000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,1), true, (13193/40000)⟩, ⟨areaIndex (0,5,1), true, (106421/1000000)⟩, ⟨areaIndex (4,1,6), true, (307373/1000000)⟩, ⟨areaIndex (2,4,5), true, (287441/1000000)⟩, ⟨areaIndex (0,4,1), true, (326933/1000000)⟩, ⟨areaIndex (0,4,5), true, (56989/200000)⟩, ⟨areaIndex (0,3,4), true, (32259/100000)⟩, ⟨areaIndex (1,6,7), true, (121373/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [67, 79, 11, 102, 23, 93, 12], ⟨areaIndex (2,6,7), true, (5201/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [67, 79, 9, 103, 7, 89], ⟨areaIndex (3,4,7), true, (31389/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [68, 80, 10, 104, 15, 59], ⟨areaIndex (3,1,7), false, (637533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [39, 74, 103, 30, 117, 18, 99], ⟨areaIndex (2,3,6), true, (15421/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 25, 97, 0, 116, 112, 9], ⟨areaIndex (0,5,6), true, (44213/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 26, 98, 1, 116, 18, 9], ⟨areaIndex (0,1,6), true, (149239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [30, 88, 5, 2, 20, 92, 80], ⟨areaIndex (4,6,8), true, (25327/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 0, 96, 100, 27, 109, 24], ⟨areaIndex (0,6,7), true, (128759/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,6,7), true, (128759/1000000)⟩, ⟨areaIndex (4,6,8), true, (25327/200000)⟩, ⟨areaIndex (0,1,6), true, (149239/1000000)⟩, ⟨areaIndex (0,5,6), true, (44213/200000)⟩, ⟨areaIndex (2,3,6), true, (15421/125000)⟩, ⟨areaIndex (3,1,7), false, (637533/1000000)⟩, ⟨areaIndex (3,4,7), true, (31389/250000)⟩, ⟨areaIndex (2,6,7), true, (5201/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [65, 10, 92, 29, 66, 46], ⟨areaIndex (4,5,6), false, (7474/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 16, 91, 93, 97, 7], ⟨areaIndex (3,4,6), true, (1868/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 82, 86, 89, 123, 122, 33], ⟨areaIndex (0,2,7), true, (123701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 83, 87, 90, 15, 12, 5], ⟨areaIndex (0,1,7), true, (78809/500000)⟩⟩, ⟨.polynomial 17, [114, 0, 90], ⟨areaIndex (0,4,1), true, (171809/500000)⟩⟩, ⟨.polynomial 18, [5, 113, 84], ⟨areaIndex (0,7,8), true, (314759/1000000)⟩⟩, ⟨.polynomial 19, [10, 107, 4], ⟨areaIndex (2,3,4), true, (4199/12500)⟩⟩, ⟨.polynomial 20, [11, 14, 97], ⟨areaIndex (2,3,7), true, (80097/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,7), true, (80097/250000)⟩, ⟨areaIndex (2,3,4), true, (4199/12500)⟩, ⟨areaIndex (0,7,8), true, (314759/1000000)⟩, ⟨areaIndex (0,4,1), true, (171809/500000)⟩, ⟨areaIndex (0,1,7), true, (78809/500000)⟩, ⟨areaIndex (0,2,7), true, (123701/1000000)⟩, ⟨areaIndex (3,4,6), true, (1868/15625)⟩, ⟨areaIndex (4,5,6), false, (7474/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [109, 105, 9], ⟨areaIndex (2,4,8), true, (62527/200000)⟩⟩, ⟨.polynomial 3, [128, 105, 4, 17, 77], ⟨areaIndex (0,3,1), true, (10147/50000)⟩⟩, ⟨.polynomial 22, [21, 102, 98, 18, 111, 103, 75], ⟨areaIndex (2,5,6), true, (180519/1000000)⟩⟩, ⟨.polynomial 23, [14, 97, 91, 6, 11, 100, 50], ⟨areaIndex (0,5,7), true, (20733/200000)⟩⟩, ⟨.polynomial 24, [1, 98, 92, 114, 19, 101, 51], ⟨areaIndex (2,5,7), true, (26177/250000)⟩⟩, ⟨.polynomial 8, [135, 101, 129, 114, 133, 11, 83], ⟨areaIndex (0,4,6), true, (112387/1000000)⟩⟩, ⟨.polynomial 26, [107, 21, 112, 104, 22, 94, 84], ⟨areaIndex (1,6,7), true, (130393/1000000)⟩⟩, ⟨.polynomial 9, [129, 1, 13], ⟨areaIndex (0,3,4), true, (324939/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,4), true, (324939/1000000)⟩, ⟨areaIndex (1,6,7), true, (130393/1000000)⟩, ⟨areaIndex (0,4,6), true, (112387/1000000)⟩, ⟨areaIndex (2,5,7), true, (26177/250000)⟩, ⟨areaIndex (0,5,7), true, (20733/200000)⟩, ⟨areaIndex (2,5,6), true, (180519/1000000)⟩, ⟨areaIndex (0,3,1), true, (10147/50000)⟩, ⟨areaIndex (2,4,8), true, (62527/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [126, 4, 103], ⟨areaIndex (0,4,5), true, (57933/200000)⟩⟩, ⟨.polynomial 28, [117, 4, 104], ⟨areaIndex (2,4,5), true, (72677/250000)⟩⟩, ⟨.polynomial 13, [104, 102, 3], ⟨areaIndex (4,1,6), true, (316393/1000000)⟩⟩, ⟨.polynomial 14, [14, 94], ⟨areaIndex (0,5,1), true, (27963/250000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (4199/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [96, 108, 9, 131, 52, 122, 10], ⟨areaIndex (2,6,7), true, (105763/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [96, 108, 18, 132, 6, 118], ⟨areaIndex (3,4,7), true, (125847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [97, 109, 19, 133, 13, 88], ⟨areaIndex (3,1,7), false, (317461/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,7), false, (317461/500000)⟩, ⟨areaIndex (3,4,7), true, (125847/1000000)⟩, ⟨areaIndex (2,6,7), true, (105763/1000000)⟩, ⟨areaIndex (2,3,1), true, (4199/12500)⟩, ⟨areaIndex (0,5,1), true, (27963/250000)⟩, ⟨areaIndex (4,1,6), true, (316393/1000000)⟩, ⟨areaIndex (2,4,5), true, (72677/250000)⟩, ⟨areaIndex (0,4,5), true, (57933/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [68, 103, 132, 24, 146, 16, 128], ⟨areaIndex (2,3,6), true, (125041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [96, 23, 126, 0, 145, 141, 8], ⟨areaIndex (0,5,6), true, (111137/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [97, 24, 127, 1, 145, 16, 21], ⟨areaIndex (0,1,6), true, (155973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [59, 117, 5, 2, 18, 121, 109], ⟨areaIndex (4,6,8), true, (63811/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [95, 0, 125, 129, 25, 138, 22], ⟨areaIndex (0,6,7), true, (16273/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [94, 10, 121, 27, 95, 75], ⟨areaIndex (4,5,6), false, (23887/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 15, 120, 122, 126, 7], ⟨areaIndex (3,4,6), true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 111, 115, 118, 152, 151, 62], ⟨areaIndex (0,2,7), true, (12373/100000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,7), true, (12373/100000)⟩, ⟨areaIndex (3,4,6), true, (60043/500000)⟩, ⟨areaIndex (4,5,6), false, (23887/50000)⟩, ⟨areaIndex (0,6,7), true, (16273/125000)⟩, ⟨areaIndex (4,6,8), true, (63811/500000)⟩, ⟨areaIndex (0,1,6), true, (155973/1000000)⟩, ⟨areaIndex (0,5,6), true, (111137/500000)⟩, ⟨areaIndex (2,3,6), true, (125041/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 112, 116, 119, 27, 12, 5], ⟨areaIndex (0,1,7), true, (165557/1000000)⟩⟩, ⟨.polynomial 17, [143, 0, 119], ⟨areaIndex (0,4,1), true, (351557/1000000)⟩⟩, ⟨.polynomial 18, [5, 142, 113], ⟨areaIndex (0,7,8), true, (39523/125000)⟩⟩, ⟨.polynomial 19, [10, 136, 4], ⟨areaIndex (2,3,4), true, (338127/1000000)⟩⟩, ⟨.polynomial 20, [11, 14, 126], ⟨areaIndex (2,3,7), true, (80951/250000)⟩⟩, ⟨.polynomial 21, [138, 134, 9], ⟨areaIndex (2,4,8), true, (156811/500000)⟩⟩, ⟨.polynomial 3, [157, 134, 4, 17, 106], ⟨areaIndex (0,3,1), true, (52093/250000)⟩⟩, ⟨.polynomial 22, [21, 131, 127, 18, 140, 132, 104], ⟨areaIndex (2,5,6), true, (91403/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,6), true, (91403/500000)⟩, ⟨areaIndex (0,3,1), true, (52093/250000)⟩, ⟨areaIndex (2,4,8), true, (156811/500000)⟩, ⟨areaIndex (2,3,7), true, (80951/250000)⟩, ⟨areaIndex (2,3,4), true, (338127/1000000)⟩, ⟨areaIndex (0,7,8), true, (39523/125000)⟩, ⟨areaIndex (0,4,1), true, (351557/1000000)⟩, ⟨areaIndex (0,1,7), true, (165557/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [14, 126, 120, 6, 11, 129, 79], ⟨areaIndex (0,5,7), true, (105221/1000000)⟩⟩, ⟨.polynomial 24, [1, 127, 121, 143, 19, 130, 80], ⟨areaIndex (2,5,7), true, (26339/250000)⟩⟩, ⟨.polynomial 8, [164, 130, 158, 143, 162, 11, 112], ⟨areaIndex (0,4,6), true, (112501/1000000)⟩⟩, ⟨.polynomial 26, [136, 21, 141, 133, 22, 123, 113], ⟨areaIndex (1,6,7), true, (132129/1000000)⟩⟩, ⟨.polynomial 9, [158, 1, 13], ⟨areaIndex (0,3,4), true, (325587/1000000)⟩⟩, ⟨.polynomial 27, [155, 4, 132], ⟨areaIndex (0,4,5), true, (291221/1000000)⟩⟩, ⟨.polynomial 28, [146, 4, 133], ⟨areaIndex (2,4,5), true, (72839/250000)⟩⟩, ⟨.polynomial 13, [133, 131, 3], ⟨areaIndex (4,1,6), true, (318129/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,6), true, (318129/1000000)⟩, ⟨areaIndex (2,4,5), true, (72839/250000)⟩, ⟨areaIndex (0,4,5), true, (291221/1000000)⟩, ⟨areaIndex (0,3,4), true, (325587/1000000)⟩, ⟨areaIndex (1,6,7), true, (132129/1000000)⟩, ⟨areaIndex (0,4,6), true, (112501/1000000)⟩, ⟨areaIndex (2,5,7), true, (26339/250000)⟩, ⟨areaIndex (0,5,7), true, (105221/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [14, 123], ⟨areaIndex (0,5,1), true, (28609/250000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (338127/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [125, 137, 9, 160, 81, 151, 10], ⟨areaIndex (2,6,7), true, (13259/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [125, 137, 18, 161, 6, 147], ⟨areaIndex (3,4,7), true, (125927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [126, 138, 19, 162, 13, 117], ⟨areaIndex (3,1,7), false, (634251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [97, 132, 161, 24, 175, 16, 157], ⟨areaIndex (2,3,6), true, (62761/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [125, 23, 155, 0, 174, 170, 8], ⟨areaIndex (0,5,6), true, (27833/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [126, 24, 156, 1, 174, 16, 21], ⟨areaIndex (0,1,6), true, (158431/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,1,6), true, (158431/1000000)⟩, ⟨areaIndex (0,5,6), true, (27833/125000)⟩, ⟨areaIndex (2,3,6), true, (62761/500000)⟩, ⟨areaIndex (3,1,7), false, (634251/1000000)⟩, ⟨areaIndex (3,4,7), true, (125927/1000000)⟩, ⟨areaIndex (2,6,7), true, (13259/125000)⟩, ⟨areaIndex (2,3,1), true, (338127/1000000)⟩, ⟨areaIndex (0,5,1), true, (28609/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [88, 146, 5, 2, 18, 150, 138], ⟨areaIndex (4,6,8), true, (63889/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [124, 0, 154, 158, 25, 167, 22], ⟨areaIndex (0,6,7), true, (65199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [123, 10, 150, 27, 124, 104], ⟨areaIndex (4,5,6), false, (59697/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 15, 149, 151, 155, 7], ⟨areaIndex (3,4,6), true, (4809/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 140, 144, 147, 181, 180, 91], ⟨areaIndex (0,2,7), true, (123739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 141, 145, 148, 27, 12, 5], ⟨areaIndex (0,1,7), true, (84589/500000)⟩⟩, ⟨.polynomial 17, [172, 0, 148], ⟨areaIndex (0,4,1), true, (177589/500000)⟩⟩, ⟨.polynomial 18, [5, 171, 142], ⟨areaIndex (0,7,8), true, (158199/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,7,8), true, (158199/500000)⟩, ⟨areaIndex (0,4,1), true, (177589/500000)⟩, ⟨areaIndex (0,1,7), true, (84589/500000)⟩, ⟨areaIndex (0,2,7), true, (123739/1000000)⟩, ⟨areaIndex (3,4,6), true, (4809/40000)⟩, ⟨areaIndex (4,5,6), false, (59697/125000)⟩, ⟨areaIndex (0,6,7), true, (65199/500000)⟩, ⟨areaIndex (4,6,8), true, (63889/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [10, 165, 4], ⟨areaIndex (2,3,4), true, (338747/1000000)⟩⟩, ⟨.polynomial 20, [11, 14, 155], ⟨areaIndex (2,3,7), true, (162297/500000)⟩⟩, ⟨.polynomial 21, [167, 163, 9], ⟨areaIndex (2,4,8), true, (156889/500000)⟩⟩, ⟨.polynomial 3, [186, 163, 4, 17, 135], ⟨areaIndex (0,3,1), true, (105327/500000)⟩⟩, ⟨.polynomial 22, [21, 160, 156, 18, 169, 161, 133], ⟨areaIndex (2,5,6), true, (183577/1000000)⟩⟩, ⟨.polynomial 23, [14, 155, 149, 6, 11, 158, 108], ⟨areaIndex (0,5,7), true, (52913/500000)⟩⟩, ⟨.polynomial 24, [1, 156, 150, 172, 19, 159, 109], ⟨areaIndex (2,5,7), true, (105523/1000000)⟩⟩, ⟨.polynomial 8, [193, 159, 187, 172, 191, 11, 141], ⟨areaIndex (0,4,6), true, (11253/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,6), true, (11253/100000)⟩, ⟨areaIndex (2,5,7), true, (105523/1000000)⟩, ⟨areaIndex (0,5,7), true, (52913/500000)⟩, ⟨areaIndex (2,5,6), true, (183577/1000000)⟩, ⟨areaIndex (0,3,1), true, (105327/500000)⟩, ⟨areaIndex (2,4,8), true, (156889/500000)⟩, ⟨areaIndex (2,3,7), true, (162297/500000)⟩, ⟨areaIndex (2,3,4), true, (338747/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 26, [165, 21, 170, 162, 22, 152, 142], ⟨areaIndex (1,6,7), true, (5303/40000)⟩⟩, ⟨.polynomial 9, [187, 1, 13], ⟨areaIndex (0,3,4), true, (65151/200000)⟩⟩, ⟨.polynomial 27, [184, 4, 161], ⟨areaIndex (0,4,5), true, (145913/500000)⟩⟩, ⟨.polynomial 28, [175, 4, 162], ⟨areaIndex (2,4,5), true, (291523/1000000)⟩⟩, ⟨.polynomial 13, [162, 160, 3], ⟨areaIndex (4,1,6), true, (12743/40000)⟩⟩, ⟨.polynomial 14, [14, 152], ⟨areaIndex (0,5,1), true, (23123/200000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (338747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [154, 166, 9, 189, 110, 180, 10], ⟨areaIndex (2,6,7), true, (4247/40000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,6,7), true, (4247/40000)⟩, ⟨areaIndex (2,3,1), true, (338747/1000000)⟩, ⟨areaIndex (0,5,1), true, (23123/200000)⟩, ⟨areaIndex (4,1,6), true, (12743/40000)⟩, ⟨areaIndex (2,4,5), true, (291523/1000000)⟩, ⟨areaIndex (0,4,5), true, (145913/500000)⟩, ⟨areaIndex (0,3,4), true, (65151/200000)⟩, ⟨areaIndex (1,6,7), true, (5303/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [154, 166, 18, 190, 6, 176], ⟨areaIndex (3,4,7), true, (125947/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [155, 167, 19, 191, 13, 146], ⟨areaIndex (3,1,7), false, (633969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [126, 161, 190, 24, 204, 16, 186], ⟨areaIndex (2,3,6), true, (62817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [154, 23, 184, 0, 203, 199, 8], ⟨areaIndex (0,5,6), true, (222801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [155, 24, 185, 1, 203, 16, 21], ⟨areaIndex (0,1,6), true, (79743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [117, 175, 5, 2, 18, 179, 167], ⟨areaIndex (4,6,8), true, (63901/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [153, 0, 183, 187, 25, 196, 22], ⟨areaIndex (0,6,7), true, (130431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [152, 10, 179, 27, 153, 133], ⟨areaIndex (4,5,6), false, (477533/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,6), false, (477533/1000000)⟩, ⟨areaIndex (0,6,7), true, (130431/1000000)⟩, ⟨areaIndex (4,6,8), true, (63901/500000)⟩, ⟨areaIndex (0,1,6), true, (79743/500000)⟩, ⟨areaIndex (0,5,6), true, (222801/1000000)⟩, ⟨areaIndex (2,3,6), true, (62817/500000)⟩, ⟨areaIndex (3,1,7), false, (633969/1000000)⟩, ⟨areaIndex (3,4,7), true, (125947/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 15, 178, 180, 184, 7], ⟨areaIndex (3,4,6), true, (60141/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 169, 173, 176, 210, 209, 120], ⟨areaIndex (0,2,7), true, (123741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 170, 174, 177, 27, 12, 5], ⟨areaIndex (0,1,7), true, (85407/500000)⟩⟩, ⟨.polynomial 17, [201, 0, 177], ⟨areaIndex (0,4,1), true, (178407/500000)⟩⟩, ⟨.polynomial 18, [5, 200, 171], ⟨areaIndex (0,7,8), true, (316431/1000000)⟩⟩, ⟨.polynomial 19, [10, 194, 4], ⟨areaIndex (2,3,4), true, (84729/250000)⟩⟩, ⟨.polynomial 20, [11, 14, 184], ⟨areaIndex (2,3,7), true, (324809/1000000)⟩⟩, ⟨.polynomial 21, [196, 192, 9], ⟨areaIndex (2,4,8), true, (156901/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,8), true, (156901/500000)⟩, ⟨areaIndex (2,3,7), true, (324809/1000000)⟩, ⟨areaIndex (2,3,4), true, (84729/250000)⟩, ⟨areaIndex (0,7,8), true, (316431/1000000)⟩, ⟨areaIndex (0,4,1), true, (178407/500000)⟩, ⟨areaIndex (0,1,7), true, (85407/500000)⟩, ⟨areaIndex (0,2,7), true, (123741/1000000)⟩, ⟨areaIndex (3,4,6), true, (60141/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 3, [215, 192, 4, 17, 164], ⟨areaIndex (0,3,1), true, (211537/1000000)⟩⟩, ⟨.polynomial 22, [21, 189, 185, 18, 198, 190, 162], ⟨areaIndex (2,5,6), true, (11487/62500)⟩⟩, ⟨.polynomial 23, [14, 184, 178, 6, 11, 187, 137], ⟨areaIndex (0,5,7), true, (53041/500000)⟩⟩, ⟨.polynomial 24, [1, 185, 179, 201, 19, 188, 138], ⟨areaIndex (2,5,7), true, (26393/250000)⟩⟩, ⟨.polynomial 8, [222, 188, 216, 201, 220, 11, 170], ⟨areaIndex (0,4,6), true, (112543/1000000)⟩⟩, ⟨.polynomial 26, [194, 21, 199, 191, 22, 181, 171], ⟨areaIndex (1,6,7), true, (13271/100000)⟩⟩, ⟨.polynomial 9, [216, 1, 13], ⟨areaIndex (0,3,4), true, (13033/40000)⟩⟩, ⟨.polynomial 27, [213, 4, 190], ⟨areaIndex (0,4,5), true, (146041/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,5), true, (146041/500000)⟩, ⟨areaIndex (0,3,4), true, (13033/40000)⟩, ⟨areaIndex (1,6,7), true, (13271/100000)⟩, ⟨areaIndex (0,4,6), true, (112543/1000000)⟩, ⟨areaIndex (2,5,7), true, (26393/250000)⟩, ⟨areaIndex (0,5,7), true, (53041/500000)⟩, ⟨areaIndex (2,5,6), true, (11487/62500)⟩, ⟨areaIndex (0,3,1), true, (211537/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 28, [204, 4, 191], ⟨areaIndex (2,4,5), true, (72893/250000)⟩⟩, ⟨.polynomial 13, [191, 189, 3], ⟨areaIndex (4,1,6), true, (31871/100000)⟩⟩, ⟨.polynomial 14, [14, 181], ⟨areaIndex (0,5,1), true, (116147/1000000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (84729/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [183, 195, 9, 218, 139, 209, 10], ⟨areaIndex (2,6,7), true, (26551/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [183, 195, 18, 219, 6, 205], ⟨areaIndex (3,4,7), true, (31489/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [184, 196, 19, 220, 13, 175], ⟨areaIndex (3,1,7), false, (31693/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [155, 190, 219, 24, 233, 16, 215], ⟨areaIndex (2,3,6), true, (3927/31250)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,6), true, (3927/31250)⟩, ⟨areaIndex (3,1,7), false, (31693/50000)⟩, ⟨areaIndex (3,4,7), true, (31489/250000)⟩, ⟨areaIndex (2,6,7), true, (26551/250000)⟩, ⟨areaIndex (2,3,1), true, (84729/250000)⟩, ⟨areaIndex (0,5,1), true, (116147/1000000)⟩, ⟨areaIndex (4,1,6), true, (31871/100000)⟩, ⟨areaIndex (2,4,5), true, (72893/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [183, 23, 213, 0, 232, 228, 8], ⟨areaIndex (0,5,6), true, (27857/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [184, 24, 214, 1, 232, 16, 21], ⟨areaIndex (0,1,6), true, (79967/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [146, 204, 5, 2, 18, 208, 196], ⟨areaIndex (4,6,8), true, (63903/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [182, 0, 212, 216, 25, 225, 22], ⟨areaIndex (0,6,7), true, (32609/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [181, 10, 208, 27, 182, 162], ⟨areaIndex (4,5,6), false, (119379/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 15, 207, 209, 213, 7], ⟨areaIndex (3,4,6), true, (7519/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 198, 202, 205, 26, 11, 4], ⟨areaIndex (0,1,7), true, (85773/500000)⟩⟩, ⟨.polynomial 29, [233, 18, 1], ⟨areaIndex (0,3,4), true, (325847/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,4), true, (325847/1000000)⟩, ⟨areaIndex (0,1,7), true, (85773/500000)⟩, ⟨areaIndex (3,4,6), true, (7519/62500)⟩, ⟨areaIndex (4,5,6), false, (119379/250000)⟩, ⟨areaIndex (0,6,7), true, (32609/250000)⟩, ⟨areaIndex (4,6,8), true, (63903/500000)⟩, ⟨areaIndex (0,1,6), true, (79967/500000)⟩, ⟨areaIndex (0,5,6), true, (27857/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [230, 1, 206], ⟨areaIndex (0,4,1), true, (178773/500000)⟩⟩, ⟨.polynomial 18, [5, 229, 200], ⟨areaIndex (0,7,8), true, (79109/250000)⟩⟩, ⟨.polynomial 19, [10, 223, 4], ⟨areaIndex (2,3,4), true, (42371/125000)⟩⟩, ⟨.polynomial 20, [11, 14, 213], ⟨areaIndex (2,3,7), true, (81217/250000)⟩⟩, ⟨.polynomial 21, [225, 221, 9], ⟨areaIndex (2,4,8), true, (156903/500000)⟩⟩, ⟨.polynomial 30, [5, 211, 235, 221, 199], ⟨areaIndex (3,4,7), true, (125959/1000000)⟩⟩, ⟨.polynomial 3, [245, 222, 5, 18, 194], ⟨areaIndex (0,3,1), true, (211889/1000000)⟩⟩, ⟨.polynomial 22, [22, 219, 215, 19, 228, 220, 192], ⟨areaIndex (2,5,6), true, (183851/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,6), true, (183851/1000000)⟩, ⟨areaIndex (0,3,1), true, (211889/1000000)⟩, ⟨areaIndex (3,4,7), true, (125959/1000000)⟩, ⟨areaIndex (2,4,8), true, (156903/500000)⟩, ⟨areaIndex (2,3,7), true, (81217/250000)⟩, ⟨areaIndex (2,3,4), true, (42371/125000)⟩, ⟨areaIndex (0,7,8), true, (79109/250000)⟩, ⟨areaIndex (0,4,1), true, (178773/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [15, 214, 208, 7, 12, 217, 167], ⟨areaIndex (0,5,7), true, (53097/500000)⟩⟩, ⟨.polynomial 24, [1, 215, 209, 231, 20, 218, 168], ⟨areaIndex (2,5,7), true, (52793/500000)⟩⟩, ⟨.polynomial 8, [252, 218, 246, 231, 250, 12, 200], ⟨areaIndex (0,4,6), true, (112547/1000000)⟩⟩, ⟨.polynomial 26, [224, 22, 229, 221, 23, 211, 201], ⟨areaIndex (1,6,7), true, (132747/1000000)⟩⟩, ⟨.polynomial 27, [242, 3, 219], ⟨areaIndex (0,4,5), true, (146097/500000)⟩⟩, ⟨.polynomial 28, [233, 3, 220], ⟨areaIndex (2,4,5), true, (145793/500000)⟩⟩, ⟨.polynomial 13, [220, 218, 2], ⟨areaIndex (4,1,6), true, (318747/1000000)⟩⟩, ⟨.polynomial 14, [14, 210], ⟨areaIndex (0,5,1), true, (23277/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,1), true, (23277/200000)⟩, ⟨areaIndex (4,1,6), true, (318747/1000000)⟩, ⟨areaIndex (2,4,5), true, (145793/500000)⟩, ⟨areaIndex (0,4,5), true, (146097/500000)⟩, ⟨areaIndex (1,6,7), true, (132747/1000000)⟩, ⟨areaIndex (0,4,6), true, (112547/1000000)⟩, ⟨areaIndex (2,5,7), true, (52793/500000)⟩, ⟨areaIndex (0,5,7), true, (53097/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (42371/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [212, 224, 8, 247, 168, 238, 9], ⟨areaIndex (2,6,7), true, (26553/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [212, 224, 19, 248, 11, 203], ⟨areaIndex (3,1,7), false, (633817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [183, 218, 247, 23, 261, 15, 243], ⟨areaIndex (2,3,6), true, (15709/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [211, 22, 241, 0, 260, 256, 7], ⟨areaIndex (0,5,6), true, (222879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [212, 23, 242, 1, 260, 14, 20], ⟨areaIndex (0,1,6), true, (80063/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [174, 232, 4, 2, 17, 236, 224], ⟨areaIndex (4,6,8), true, (127807/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [210, 0, 240, 244, 53, 253, 21], ⟨areaIndex (0,6,7), true, (130437/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,6,7), true, (130437/1000000)⟩, ⟨areaIndex (4,6,8), true, (127807/1000000)⟩, ⟨areaIndex (0,1,6), true, (80063/500000)⟩, ⟨areaIndex (0,5,6), true, (222879/1000000)⟩, ⟨areaIndex (2,3,6), true, (15709/125000)⟩, ⟨areaIndex (3,1,7), false, (633817/1000000)⟩, ⟨areaIndex (2,6,7), true, (26553/250000)⟩, ⟨areaIndex (2,3,1), true, (42371/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [209, 9, 236, 26, 210, 190], ⟨areaIndex (4,5,6), false, (477509/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 13, 235, 237, 241, 19], ⟨areaIndex (3,4,6), true, (15039/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 226, 230, 233, 25, 10, 4], ⟨areaIndex (0,1,7), true, (5371/31250)⟩⟩, ⟨.polynomial 29, [261, 16, 1], ⟨areaIndex (0,3,4), true, (325859/1000000)⟩⟩, ⟨.polynomial 17, [258, 1, 234], ⟨areaIndex (0,4,1), true, (22367/62500)⟩⟩, ⟨.polynomial 18, [5, 257, 228], ⟨areaIndex (0,7,8), true, (316437/1000000)⟩⟩, ⟨.polynomial 19, [10, 251, 4], ⟨areaIndex (2,3,4), true, (42373/125000)⟩⟩, ⟨.polynomial 20, [11, 13, 241], ⟨areaIndex (2,3,7), true, (81221/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,7), true, (81221/250000)⟩, ⟨areaIndex (2,3,4), true, (42373/125000)⟩, ⟨areaIndex (0,7,8), true, (316437/1000000)⟩, ⟨areaIndex (0,4,1), true, (22367/62500)⟩, ⟨areaIndex (0,3,4), true, (325859/1000000)⟩, ⟨areaIndex (0,1,7), true, (5371/31250)⟩, ⟨areaIndex (3,4,6), true, (15039/125000)⟩, ⟨areaIndex (4,5,6), false, (477509/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [253, 249, 9], ⟨areaIndex (2,4,8), true, (313807/1000000)⟩⟩, ⟨.polynomial 30, [5, 239, 263, 249, 227], ⟨areaIndex (3,4,7), true, (3149/25000)⟩⟩, ⟨.polynomial 3, [273, 250, 5, 17, 222], ⟨areaIndex (0,3,1), true, (53009/250000)⟩⟩, ⟨.polynomial 22, [21, 247, 243, 18, 256, 248, 220], ⟨areaIndex (2,5,6), true, (183869/1000000)⟩⟩, ⟨.polynomial 23, [15, 242, 236, 7, 12, 245, 195], ⟨areaIndex (0,5,7), true, (106243/1000000)⟩⟩, ⟨.polynomial 24, [1, 243, 237, 259, 19, 246, 196], ⟨areaIndex (2,5,7), true, (10559/100000)⟩⟩, ⟨.polynomial 8, [280, 246, 274, 259, 278, 12, 228], ⟨areaIndex (0,4,6), true, (112549/1000000)⟩⟩, ⟨.polynomial 26, [252, 21, 257, 249, 22, 239, 229], ⟨areaIndex (1,6,7), true, (66379/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,6,7), true, (66379/500000)⟩, ⟨areaIndex (0,4,6), true, (112549/1000000)⟩, ⟨areaIndex (2,5,7), true, (10559/100000)⟩, ⟨areaIndex (0,5,7), true, (106243/1000000)⟩, ⟨areaIndex (2,5,6), true, (183869/1000000)⟩, ⟨areaIndex (0,3,1), true, (53009/250000)⟩, ⟨areaIndex (3,4,7), true, (3149/25000)⟩, ⟨areaIndex (2,4,8), true, (313807/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 28, [260, 2, 247], ⟨areaIndex (2,4,5), true, (29159/100000)⟩⟩, ⟨.polynomial 13, [247, 245, 1], ⟨areaIndex (4,1,6), true, (159379/500000)⟩⟩, ⟨.polynomial 14, [13, 237], ⟨areaIndex (0,5,1), true, (29123/250000)⟩⟩, ⟨.polynomial 15, [12], ⟨areaIndex (2,3,1), true, (42373/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [239, 251, 7, 274, 195, 265, 8], ⟨areaIndex (2,6,7), true, (21243/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [239, 251, 18, 275, 10, 230], ⟨areaIndex (3,1,7), false, (316899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [210, 245, 274, 22, 288, 14, 270], ⟨areaIndex (2,3,6), true, (5027/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [238, 21, 268, 0, 286, 12, 18], ⟨areaIndex (0,1,6), true, (16021/100000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,1,6), true, (16021/100000)⟩, ⟨areaIndex (2,3,6), true, (5027/40000)⟩, ⟨areaIndex (3,1,7), false, (316899/500000)⟩, ⟨areaIndex (2,6,7), true, (21243/200000)⟩, ⟨areaIndex (2,3,1), true, (42373/125000)⟩, ⟨areaIndex (0,5,1), true, (29123/250000)⟩, ⟨areaIndex (4,1,6), true, (159379/500000)⟩, ⟨areaIndex (2,4,5), true, (29159/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [233, 6, 260, 22, 234, 214], ⟨areaIndex (4,5,6), false, (238753/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 9, 259, 261, 265, 15], ⟨areaIndex (3,4,6), true, (30079/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 250, 254, 257, 21, 7, 2], ⟨areaIndex (0,1,7), true, (86009/500000)⟩⟩, ⟨.polynomial 29, [285, 12, 1], ⟨areaIndex (0,3,4), true, (65173/200000)⟩⟩, ⟨.polynomial 17, [282, 1, 258], ⟨areaIndex (0,4,1), true, (179009/500000)⟩⟩, ⟨.polynomial 19, [6, 274, 3], ⟨areaIndex (2,3,4), true, (338991/1000000)⟩⟩, ⟨.polynomial 20, [7, 9, 264], ⟨areaIndex (2,3,7), true, (32489/100000)⟩⟩, ⟨.polynomial 30, [3, 261, 285, 271, 249], ⟨areaIndex (3,4,7), true, (125961/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,7), true, (125961/1000000)⟩, ⟨areaIndex (2,3,7), true, (32489/100000)⟩, ⟨areaIndex (2,3,4), true, (338991/1000000)⟩, ⟨areaIndex (0,4,1), true, (179009/500000)⟩, ⟨areaIndex (0,3,4), true, (65173/200000)⟩, ⟨areaIndex (0,1,7), true, (86009/500000)⟩, ⟨areaIndex (3,4,6), true, (30079/250000)⟩, ⟨areaIndex (4,5,6), false, (238753/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 3, [295, 272, 3, 12, 244], ⟨areaIndex (0,3,1), true, (212099/1000000)⟩⟩, ⟨.polynomial 22, [16, 269, 265, 13, 278, 270, 242], ⟨areaIndex (2,5,6), true, (91937/500000)⟩⟩, ⟨.polynomial 24, [0, 264, 258, 280, 13, 267, 217], ⟨areaIndex (2,5,7), true, (105591/1000000)⟩⟩, ⟨.polynomial 8, [301, 267, 295, 280, 299, 9, 249], ⟨areaIndex (0,4,6), true, (2251/20000)⟩⟩, ⟨.polynomial 26, [273, 15, 278, 270, 16, 260, 250], ⟨areaIndex (1,6,7), true, (66381/500000)⟩⟩, ⟨.polynomial 11, [1, 289, 38], ⟨areaIndex (0,4,8), true, (333357/1000000)⟩⟩, ⟨.polynomial 28, [282, 3, 269], ⟨areaIndex (2,4,5), true, (291591/1000000)⟩⟩, ⟨.polynomial 13, [269, 267, 2], ⟨areaIndex (4,1,6), true, (159381/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,6), true, (159381/500000)⟩, ⟨areaIndex (2,4,5), true, (291591/1000000)⟩, ⟨areaIndex (0,4,8), true, (333357/1000000)⟩, ⟨areaIndex (1,6,7), true, (66381/500000)⟩, ⟨areaIndex (0,4,6), true, (2251/20000)⟩, ⟨areaIndex (2,5,7), true, (105591/1000000)⟩, ⟨areaIndex (2,5,6), true, (91937/500000)⟩, ⟨areaIndex (0,3,1), true, (212099/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [11, 259], ⟨areaIndex (0,5,1), true, (116539/1000000)⟩⟩, ⟨.polynomial 15, [11], ⟨areaIndex (2,3,1), true, (338991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [260, 272, 15, 296, 9, 251], ⟨areaIndex (3,1,7), false, (633791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [258, 17, 288, 20, 306, 10, 14], ⟨areaIndex (0,1,6), true, (160247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [253, 4, 280, 18, 254, 234], ⟨areaIndex (4,5,6), false, (95501/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 8, 279, 281, 285, 13], ⟨areaIndex (3,4,6), true, (120317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 270, 274, 277, 17, 5, 2], ⟨areaIndex (0,1,7), true, (86041/500000)⟩⟩, ⟨.polynomial 17, [301, 0, 277], ⟨areaIndex (0,4,1), true, (179041/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,1), true, (179041/500000)⟩, ⟨areaIndex (0,1,7), true, (86041/500000)⟩, ⟨areaIndex (3,4,6), true, (120317/1000000)⟩, ⟨areaIndex (4,5,6), false, (95501/200000)⟩, ⟨areaIndex (0,1,6), true, (160247/1000000)⟩, ⟨areaIndex (3,1,7), false, (633791/1000000)⟩, ⟨areaIndex (2,3,1), true, (338991/1000000)⟩, ⟨areaIndex (0,5,1), true, (116539/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [25, 293, 2], ⟨areaIndex (2,3,4), true, (21187/62500)⟩⟩, ⟨.polynomial 3, [312, 289, 1, 7, 261], ⟨areaIndex (0,3,1), true, (212127/1000000)⟩⟩, ⟨.polynomial 22, [11, 286, 282, 8, 295, 287, 259], ⟨areaIndex (2,5,6), true, (183877/1000000)⟩⟩, ⟨.polynomial 24, [0, 281, 275, 297, 30, 284, 234], ⟨areaIndex (2,5,7), true, (13199/125000)⟩⟩, ⟨.polynomial 26, [289, 31, 294, 286, 10, 276, 266], ⟨areaIndex (1,6,7), true, (132763/1000000)⟩⟩, ⟨.polynomial 13, [283, 281, 0], ⟨areaIndex (4,1,6), true, (318763/1000000)⟩⟩, ⟨.polynomial 14, [6, 273], ⟨areaIndex (0,5,1), true, (1457/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [273, 285, 8, 309, 5, 264], ⟨areaIndex (3,1,7), false, (633787/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,7), false, (633787/1000000)⟩, ⟨areaIndex (0,5,1), true, (1457/12500)⟩, ⟨areaIndex (4,1,6), true, (318763/1000000)⟩, ⟨areaIndex (1,6,7), true, (132763/1000000)⟩, ⟨areaIndex (2,5,7), true, (13199/125000)⟩, ⟨areaIndex (2,5,6), true, (183877/1000000)⟩, ⟨areaIndex (0,3,1), true, (212127/1000000)⟩, ⟨areaIndex (2,3,4), true, (21187/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [271, 10, 301, 33, 319, 6, 8], ⟨areaIndex (0,1,6), true, (160263/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 4, 291, 293, 297, 25], ⟨areaIndex (3,4,6), true, (60159/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [13, 282, 286, 289, 10, 3, 1], ⟨areaIndex (0,1,7), true, (172111/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,1,7), true, (172111/1000000)⟩, ⟨areaIndex (3,4,6), true, (60159/500000)⟩, ⟨areaIndex (0,1,6), true, (160263/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-333357/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-179041/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-21187/62500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-313807/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-5027/40000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-160263/1000000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-32489/100000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-172111/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-183877/1000000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-13199/125000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-318763/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-316437/1000000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation21
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-127807/1000000),[])]
def factor24 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-60159/500000),[])]
def factor25 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((721/1000),[]), (1,[3, 6])]
def factor29 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (333357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((333357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (179041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((179041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (21187/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((21187/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (313807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((313807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (5027/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((5027/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (160263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((160263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (32489/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((32489/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (172111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((172111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (183877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((183877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (13199/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((13199/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (318763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((318763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (316437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((316437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation21.terms (by simpa [CoordinateRelation21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (4,6,8), true, (127807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((127807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (60159/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((60159/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := hb (⟨areaIndex (4,5,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(518413/1000000)), ((31/251),(461827/1000000)), ((538173/1000000),(220/251)), ((268697/500000),(220/251)), ((268697/500000),(220/251)), ((268697/500000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(488983/1000000)), ((293401/500000),(220/251)), ((28711/62500),(156699/200000)), ((709353/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]

def box0 : Box := [((31/251),(518413/1000000)), ((31/251),(97947/200000)), ((102053/200000),(220/251)), ((481531/1000000),(220/251)), ((23343/55000),(220/251)), ((481587/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((605037/1000000),1), ((31/251),(271569/500000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(271569/500000)⟩, ⟨1,0,false,(518413/1000000)⟩, ⟨1,5,true,(481587/1000000)⟩, ⟨2,1,false,(97947/200000)⟩, ⟨2,2,true,(102053/200000)⟩, ⟨2,3,true,(90039/200000)⟩, ⟨3,3,true,(481531/1000000)⟩, ⟨3,10,true,(605037/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(518413/1000000)), ((31/251),(97947/200000)), ((102053/200000),(220/251)), ((8107/15625),(220/251)), ((23343/55000),(220/251)), ((481587/1000000),(220/251)), ((53209/250000),(220/251)), ((166901/1000000),(220/251)), ((31/251),(220/251)), ((431467/1000000),(220/251)), ((685377/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((33037/50000),1)]
def cutGroup1 : List Cut := [⟨3,11,false,(518469/1000000)⟩, ⟨4,10,true,(685377/1000000)⟩, ⟨5,3,true,(8107/15625)⟩, ⟨6,13,true,(144797/250000)⟩, ⟨7,13,true,(33037/50000)⟩, ⟨8,7,true,(166901/1000000)⟩, ⟨9,6,true,(53209/250000)⟩, ⟨10,9,true,(431467/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(518413/1000000)), ((31/251),(97947/200000)), ((102053/200000),(220/251)), ((8107/15625),(220/251)), ((23343/55000),(220/251)), ((8107/15625),(220/251)), ((396511/1000000),(220/251)), ((166901/1000000),(139433/250000)), ((358931/1000000),(220/251)), ((219971/500000),(156699/200000)), ((685377/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((33037/50000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(22857/100000)⟩, ⟨12,6,true,(71521/200000)⟩, ⟨13,8,true,(358931/1000000)⟩, ⟨14,7,false,(139433/250000)⟩, ⟨15,9,false,(156699/200000)⟩, ⟨16,9,true,(219971/500000)⟩, ⟨17,6,true,(396511/1000000)⟩, ⟨18,5,true,(8107/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(518413/1000000)), ((31/251),(470329/1000000)), ((8107/15625),(220/251)), ((529671/1000000),(220/251)), ((8107/15625),(220/251)), ((529671/1000000),(220/251)), ((396511/1000000),(830267/1000000)), ((166901/1000000),(139433/250000)), ((358931/1000000),(220/251)), ((219971/500000),(156699/200000)), ((692751/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨19,4,true,(8107/15625)⟩, ⟨20,1,false,(470329/1000000)⟩, ⟨20,3,true,(529671/1000000)⟩, ⟨21,5,true,(529671/1000000)⟩, ⟨22,2,true,(8107/15625)⟩, ⟨4,10,true,(692751/1000000)⟩, ⟨7,13,true,(702049/1000000)⟩, ⟨23,6,false,(830267/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(518413/1000000)), ((31/251),(461827/1000000)), ((538173/1000000),(220/251)), ((529671/1000000),(220/251)), ((8107/15625),(220/251)), ((529671/1000000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(264093/500000)), ((119739/250000),(220/251)), ((219971/500000),(156699/200000)), ((692751/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨24,6,false,(204453/250000)⟩, ⟨10,1,false,(461827/1000000)⟩, ⟨10,2,true,(538173/1000000)⟩, ⟨25,6,false,(189449/250000)⟩, ⟨26,8,true,(119739/250000)⟩, ⟨27,7,true,(43301/200000)⟩, ⟨17,6,true,(89223/200000)⟩, ⟨17,7,false,(264093/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨19,4,true,(529671/1000000)⟩, ⟨4,10,true,(709353/1000000)⟩, ⟨5,3,true,(268697/500000)⟩, ⟨28,7,false,(488983/1000000)⟩, ⟨26,8,true,(293401/500000)⟩, ⟨29,9,true,(28711/62500)⟩, ⟨18,5,true,(268697/500000)⟩, ⟨19,4,true,(268697/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAEP hAEQ hAPR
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
  exact coordinate_bounds p hs hstate33


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1674106862151/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31683756045863/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-55660363/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((202069373/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-26359151693207/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((61625310251/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4328062302677/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139656527551/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((71336172259/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((39955330546611/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3021330411/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb13 := (Bracket.fact (2,7,4) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb14 := (Bracket.fact (7,8,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb15 := (Bracket.fact (7,8,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
            [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41043085969941/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 4) (W 5) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb17 := (Bracket.fact (2,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,1,6), false, (33131449/50200000)⟩, ⟨areaIndex (4,5,6), false, (101168925261/250000000000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (116089957/251000000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (41043085969941/62750000000000)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (41043085969941/62750000000000)⟩, ⟨areaIndex (0,3,7), false, (1723689/2510000)⟩, ⟨areaIndex (0,3,4), false, (52433771553/63001000000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (14524453539/62500000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (134910043/251000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (139656527551/500000000000)⟩, ⟨areaIndex (2,5,1), true, (21706914030059/62750000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (268697/500000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (537769156273/1000000000000)⟩, ⟨areaIndex (0,3,4), true, (43454291615831/125500000000000)⟩, ⟨areaIndex (0,2,7), true, (3589655509/31500500000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (5500731357/31500500000)⟩, ⟨areaIndex (0,2,4), true, (5500731357/31500500000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (101168925261/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((101168925261/250000000000))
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
    cap_seed hs (3,4,5) true (116089957/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((116089957/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,4,5) true (41043085969941/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41043085969941/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41043085969941/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41043085969941/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52433771553/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52433771553/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (14524453539/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-14524453539/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (134910043/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-134910043/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (139656527551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139656527551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (21706914030059/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21706914030059/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (268697/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-268697/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (537769156273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-537769156273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (43454291615831/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-43454291615831/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (3589655509/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-3589655509/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5500731357/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5500731357/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5500731357/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5500731357/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 32, 24], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [34, 29, 33, 30, 0], ⟨areaIndex (3,4,6), true, (105997/1000000)⟩⟩, ⟨.polynomial 2, [54, 26, 49, 35, 15], ⟨areaIndex (3,4,7), true, (128479/1000000)⟩⟩, ⟨.polynomial 3, [44, 53, 29, 61, 42, 54, 19], ⟨areaIndex (2,5,6), true, (30611/250000)⟩⟩, ⟨.polynomial 4, [2, 60, 43, 55, 48, 53, 14], ⟨areaIndex (0,5,6), true, (143137/1000000)⟩⟩, ⟨.polynomial 5, [1, 29, 23, 45, 40, 32, 6], ⟨areaIndex (2,5,7), true, (55191/500000)⟩⟩, ⟨.polynomial 6, [64, 32, 57, 45, 62, 4, 15], ⟨areaIndex (0,4,6), true, (62729/500000)⟩⟩, ⟨.polynomial 7, [55, 25, 31, 2, 54, 27, 9], ⟨areaIndex (0,1,7), true, (150419/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (150419/1000000)⟩, ⟨areaIndex (0,4,6), true, (62729/500000)⟩, ⟨areaIndex (2,5,7), true, (55191/500000)⟩, ⟨areaIndex (0,5,6), true, (143137/1000000)⟩, ⟨areaIndex (2,5,6), true, (30611/250000)⟩, ⟨areaIndex (3,4,7), true, (128479/1000000)⟩, ⟨areaIndex (3,4,6), true, (105997/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 26, 59, 43, 64, 36, 17], ⟨areaIndex (0,6,7), true, (6217/62500)⟩⟩, ⟨.polynomial 9, [36, 44, 46, 32, 49, 27, 16], ⟨areaIndex (1,6,7), true, (35789/250000)⟩⟩, ⟨.polynomial 10, [57, 2, 34], ⟨areaIndex (0,4,1), true, (336419/1000000)⟩⟩, ⟨.polynomial 11, [4, 56, 33], ⟨areaIndex (0,4,8), true, (155729/500000)⟩⟩, ⟨.polynomial 12, [3, 57, 29], ⟨areaIndex (0,7,8), true, (8921/31250)⟩⟩, ⟨.polynomial 13, [57, 52, 11], ⟨areaIndex (2,3,4), true, (291997/1000000)⟩⟩, ⟨.polynomial 14, [52, 8, 39], ⟨areaIndex (2,4,5), true, (148191/500000)⟩⟩, ⟨.polynomial 15, [39, 38, 5], ⟨areaIndex (4,1,6), true, (82289/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,6), true, (82289/250000)⟩, ⟨areaIndex (2,4,5), true, (148191/500000)⟩, ⟨areaIndex (2,3,4), true, (291997/1000000)⟩, ⟨areaIndex (0,7,8), true, (8921/31250)⟩, ⟨areaIndex (0,4,8), true, (155729/500000)⟩, ⟨areaIndex (0,4,1), true, (336419/1000000)⟩, ⟨areaIndex (1,6,7), true, (35789/250000)⟩, ⟨areaIndex (0,6,7), true, (6217/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 30], ⟨areaIndex (0,5,1), true, (121323/1000000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (2,3,1), true, (291997/1000000)⟩⟩, ⟨.polynomial 18, [1], ⟨areaIndex (0,3,1), true, (121323/1000000)⟩⟩, ⟨.polynomial 19, [52], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 48, 11, 70, 8, 51, 41], ⟨areaIndex (4,6,8), true, (15323/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [35, 46, 67, 68, 75, 60, 17], ⟨areaIndex (2,6,7), true, (48593/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [35, 46, 14, 69, 34, 33], ⟨areaIndex (0,7,8), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [36, 47, 15, 70, 4, 26], ⟨areaIndex (3,1,7), false, (322501/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,1,7), false, (322501/500000)⟩, ⟨areaIndex (0,7,8), false, (659989/1000000)⟩, ⟨areaIndex (2,6,7), true, (48593/500000)⟩, ⟨areaIndex (4,6,8), true, (15323/125000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (0,3,1), true, (121323/1000000)⟩, ⟨areaIndex (2,3,1), true, (291997/1000000)⟩, ⟨areaIndex (0,5,1), true, (121323/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [36, 3, 69, 17, 37, 24], ⟨areaIndex (4,1,6), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 42, 70, 16, 83, 68, 67], ⟨areaIndex (2,3,6), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 24, 65, 0, 82, 77, 75], ⟨areaIndex (0,5,6), true, (244647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 25, 66, 1, 82, 8, 16], ⟨areaIndex (0,1,6), true, (140957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [34, 52, 64, 66, 38, 36], ⟨areaIndex (2,3,7), false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [34, 8, 63, 68, 82, 76, 16], ⟨areaIndex (0,6,7), true, (124013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 14, 59, 28, 88, 87, 85], ⟨areaIndex (0,2,6), true, (5083/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [34, 15, 60, 29, 35, 11], ⟨areaIndex (4,5,6), false, (394509/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,5,6), false, (394509/1000000)⟩, ⟨areaIndex (0,2,6), true, (5083/50000)⟩, ⟨areaIndex (0,6,7), true, (124013/1000000)⟩, ⟨areaIndex (2,3,7), false, (294981/500000)⟩, ⟨areaIndex (0,1,6), true, (140957/1000000)⟩, ⟨areaIndex (0,5,6), true, (244647/1000000)⟩, ⟨areaIndex (2,3,6), true, (119209/1000000)⟩, ⟨areaIndex (4,1,6), false, (659989/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 22, 60, 61, 65, 29], ⟨areaIndex (3,4,6), true, (118589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 51, 56, 58, 90, 89, 2], ⟨areaIndex (0,2,7), true, (6803/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 52, 57, 59, 83, 7], ⟨areaIndex (0,5,7), true, (61721/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 53, 58, 60, 24, 18, 7], ⟨areaIndex (0,1,7), true, (176657/1000000)⟩⟩, ⟨.polynomial 20, [83, 1, 61], ⟨areaIndex (0,4,5), true, (154721/500000)⟩⟩, ⟨.polynomial 21, [84, 1, 61], ⟨areaIndex (0,4,1), true, (362657/1000000)⟩⟩, ⟨.polynomial 22, [8, 83, 55], ⟨areaIndex (0,7,8), true, (310013/1000000)⟩⟩, ⟨.polynomial 23, [13, 78, 6], ⟨areaIndex (2,3,4), true, (165399/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (165399/500000)⟩, ⟨areaIndex (0,7,8), true, (310013/1000000)⟩, ⟨areaIndex (0,4,1), true, (362657/1000000)⟩, ⟨areaIndex (0,4,5), true, (154721/500000)⟩, ⟨areaIndex (0,1,7), true, (176657/1000000)⟩, ⟨areaIndex (0,5,7), true, (61721/500000)⟩, ⟨areaIndex (0,2,7), true, (6803/50000)⟩, ⟨areaIndex (3,4,6), true, (118589/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [14, 18, 68], ⟨areaIndex (2,3,7), true, (61879/200000)⟩⟩, ⟨.polynomial 25, [4, 59, 14, 66, 9], ⟨areaIndex (0,5,7), true, (65309/500000)⟩⟩, ⟨.polynomial 26, [97, 75, 4, 24, 48], ⟨areaIndex (0,3,1), true, (48613/250000)⟩⟩, ⟨.polynomial 27, [28, 72, 69, 25, 82, 73, 46], ⟨areaIndex (2,5,6), true, (11339/62500)⟩⟩, ⟨.polynomial 5, [0, 68, 62, 84, 22, 71, 19], ⟨areaIndex (2,5,7), true, (29869/250000)⟩⟩, ⟨.polynomial 6, [103, 71, 96, 84, 101, 12, 54], ⟨areaIndex (0,4,6), true, (128379/1000000)⟩⟩, ⟨.polynomial 7, [8, 64, 70, 19, 93, 66, 14], ⟨areaIndex (0,1,7), true, (98973/500000)⟩⟩, ⟨.polynomial 28, [77, 25, 84, 75, 29, 65, 56], ⟨areaIndex (1,6,7), true, (463/3125)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,7), true, (463/3125)⟩, ⟨areaIndex (0,1,7), true, (98973/500000)⟩, ⟨areaIndex (0,4,6), true, (128379/1000000)⟩, ⟨areaIndex (2,5,7), true, (29869/250000)⟩, ⟨areaIndex (2,5,6), true, (11339/62500)⟩, ⟨areaIndex (0,3,1), true, (48613/250000)⟩, ⟨areaIndex (0,5,7), true, (65309/500000)⟩, ⟨areaIndex (2,3,7), true, (61879/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [95, 6, 73], ⟨areaIndex (0,4,5), true, (158309/500000)⟩⟩, ⟨.polynomial 10, [96, 2, 73], ⟨areaIndex (0,4,1), true, (191973/500000)⟩⟩, ⟨.polynomial 11, [4, 95, 29], ⟨areaIndex (0,4,8), true, (343963/1000000)⟩⟩, ⟨.polynomial 14, [89, 6, 76], ⟨areaIndex (2,4,5), true, (76369/250000)⟩⟩, ⟨.polynomial 15, [76, 75, 4], ⟨areaIndex (4,1,6), true, (4177/12500)⟩⟩, ⟨.polynomial 16, [3, 67], ⟨areaIndex (0,5,1), true, (138463/1000000)⟩⟩, ⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (165399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [70, 83, 25, 105, 4, 86, 76], ⟨areaIndex (4,6,8), true, (63493/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8), true, (63493/500000)⟩, ⟨areaIndex (2,3,1), true, (165399/500000)⟩, ⟨areaIndex (0,5,1), true, (138463/1000000)⟩, ⟨areaIndex (4,1,6), true, (4177/12500)⟩, ⟨areaIndex (2,4,5), true, (76369/250000)⟩, ⟨areaIndex (0,4,8), true, (343963/1000000)⟩, ⟨areaIndex (0,4,1), true, (191973/500000)⟩, ⟨areaIndex (0,4,5), true, (158309/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [70, 81, 14, 103, 25, 95, 12], ⟨areaIndex (2,6,7), true, (106803/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [70, 81, 10, 104, 14, 60], ⟨areaIndex (3,1,7), false, (63597/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [35, 75, 103, 28, 116, 17, 100], ⟨areaIndex (2,3,6), true, (30873/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 26, 98, 0, 115, 110, 10], ⟨areaIndex (0,5,6), true, (252363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [70, 27, 99, 1, 115, 17, 10], ⟨areaIndex (0,1,6), true, (32347/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 5, 95, 100, 27, 108, 22], ⟨areaIndex (0,6,7), true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [65, 9, 91, 29, 66, 42], ⟨areaIndex (4,5,6), false, (19613/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 15, 91, 92, 96, 60], ⟨areaIndex (3,4,6), true, (120273/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,6), true, (120273/1000000)⟩, ⟨areaIndex (4,5,6), false, (19613/50000)⟩, ⟨areaIndex (0,6,7), true, (16483/125000)⟩, ⟨areaIndex (0,1,6), true, (32347/200000)⟩, ⟨areaIndex (0,5,6), true, (252363/1000000)⟩, ⟨areaIndex (2,3,6), true, (30873/250000)⟩, ⟨areaIndex (3,1,7), false, (63597/100000)⟩, ⟨areaIndex (2,6,7), true, (106803/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 82, 87, 89, 121, 120, 33], ⟨areaIndex (0,2,7), true, (136257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 83, 88, 90, 16, 5], ⟨areaIndex (0,5,7), true, (67449/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 84, 89, 91, 16, 12, 5], ⟨areaIndex (0,1,7), true, (202181/1000000)⟩⟩, ⟨.polynomial 20, [114, 1, 92], ⟨areaIndex (0,4,5), true, (160449/500000)⟩⟩, ⟨.polynomial 21, [115, 1, 92], ⟨areaIndex (0,4,1), true, (388181/1000000)⟩⟩, ⟨.polynomial 22, [7, 114, 86], ⟨areaIndex (0,7,8), true, (39733/125000)⟩⟩, ⟨.polynomial 23, [11, 109, 6], ⟨areaIndex (2,3,4), true, (67353/200000)⟩⟩, ⟨.polynomial 24, [12, 14, 99], ⟨areaIndex (2,3,7), true, (64659/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,7), true, (64659/200000)⟩, ⟨areaIndex (2,3,4), true, (67353/200000)⟩, ⟨areaIndex (0,7,8), true, (39733/125000)⟩, ⟨areaIndex (0,4,1), true, (388181/1000000)⟩, ⟨areaIndex (0,4,5), true, (160449/500000)⟩, ⟨areaIndex (0,1,7), true, (202181/1000000)⟩, ⟨areaIndex (0,5,7), true, (67449/500000)⟩, ⟨areaIndex (0,2,7), true, (136257/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 30, [111, 106, 16], ⟨areaIndex (2,4,8), true, (156493/500000)⟩⟩, ⟨.polynomial 25, [5, 91, 13, 98, 10], ⟨areaIndex (0,5,7), true, (135913/1000000)⟩⟩, ⟨.polynomial 26, [129, 107, 5, 19, 80], ⟨areaIndex (0,3,1), true, (11007/50000)⟩⟩, ⟨.polynomial 27, [23, 104, 101, 20, 114, 105, 78], ⟨areaIndex (2,5,6), true, (9737/50000)⟩⟩, ⟨.polynomial 5, [0, 100, 94, 116, 19, 103, 51], ⟨areaIndex (2,5,7), true, (7697/62500)⟩⟩, ⟨.polynomial 7, [8, 95, 101, 17, 124, 97, 14], ⟨areaIndex (0,1,7), true, (103481/500000)⟩⟩, ⟨.polynomial 28, [108, 21, 115, 106, 23, 96, 87], ⟨areaIndex (1,6,7), true, (159817/1000000)⟩⟩, ⟨.polynomial 29, [126, 5, 104], ⟨areaIndex (0,4,5), true, (321913/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,5), true, (321913/1000000)⟩, ⟨areaIndex (1,6,7), true, (159817/1000000)⟩, ⟨areaIndex (0,1,7), true, (103481/500000)⟩, ⟨areaIndex (2,5,7), true, (7697/62500)⟩, ⟨areaIndex (2,5,6), true, (9737/50000)⟩, ⟨areaIndex (0,3,1), true, (11007/50000)⟩, ⟨areaIndex (0,5,7), true, (135913/1000000)⟩, ⟨areaIndex (2,4,8), true, (156493/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [127, 2, 104], ⟨areaIndex (0,4,1), true, (196481/500000)⟩⟩, ⟨.polynomial 14, [119, 4, 106], ⟨areaIndex (2,4,5), true, (9661/31250)⟩⟩, ⟨.polynomial 15, [106, 105, 3], ⟨areaIndex (4,1,6), true, (345817/1000000)⟩⟩, ⟨.polynomial 16, [2, 97], ⟨areaIndex (0,5,1), true, (70857/500000)⟩⟩, ⟨.polynomial 17, [13], ⟨areaIndex (2,3,1), true, (67353/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [99, 110, 11, 132, 54, 124, 9], ⟨areaIndex (2,6,7), true, (108697/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [99, 110, 8, 133, 11, 89], ⟨areaIndex (3,1,7), false, (316399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [64, 104, 132, 25, 145, 15, 129], ⟨areaIndex (2,3,6), true, (125451/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,6), true, (125451/1000000)⟩, ⟨areaIndex (3,1,7), false, (316399/500000)⟩, ⟨areaIndex (2,6,7), true, (108697/1000000)⟩, ⟨areaIndex (2,3,1), true, (67353/200000)⟩, ⟨areaIndex (0,5,1), true, (70857/500000)⟩, ⟨areaIndex (4,1,6), true, (345817/1000000)⟩, ⟨areaIndex (2,4,5), true, (9661/31250)⟩, ⟨areaIndex (0,4,1), true, (196481/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [98, 24, 127, 0, 144, 139, 8], ⟨areaIndex (0,5,6), true, (253791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [99, 25, 128, 1, 144, 14, 8], ⟨areaIndex (0,1,6), true, (41983/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [61, 118, 4, 2, 17, 121, 111], ⟨areaIndex (4,6,8), true, (127677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [96, 0, 125, 130, 26, 138, 21], ⟨areaIndex (0,6,7), true, (66527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [95, 9, 121, 28, 96, 72], ⟨areaIndex (4,5,6), false, (9799/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 14, 121, 122, 126, 90], ⟨areaIndex (3,4,6), true, (30219/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 112, 117, 119, 151, 150, 63], ⟨areaIndex (0,2,7), true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 113, 118, 120, 15, 6], ⟨areaIndex (0,5,7), true, (34149/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,7), true, (34149/250000)⟩, ⟨areaIndex (0,2,7), true, (34071/250000)⟩, ⟨areaIndex (3,4,6), true, (30219/250000)⟩, ⟨areaIndex (4,5,6), false, (9799/25000)⟩, ⟨areaIndex (0,6,7), true, (66527/500000)⟩, ⟨areaIndex (4,6,8), true, (127677/1000000)⟩, ⟨areaIndex (0,1,6), true, (41983/250000)⟩, ⟨areaIndex (0,5,6), true, (253791/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 114, 119, 121, 15, 12, 6], ⟨areaIndex (0,1,7), true, (51887/250000)⟩⟩, ⟨.polynomial 20, [144, 1, 122], ⟨areaIndex (0,4,5), true, (80649/250000)⟩⟩, ⟨.polynomial 21, [145, 1, 122], ⟨areaIndex (0,4,1), true, (98387/250000)⟩⟩, ⟨.polynomial 22, [7, 144, 116], ⟨areaIndex (0,7,8), true, (159527/500000)⟩⟩, ⟨.polynomial 23, [12, 139, 6], ⟨areaIndex (2,3,4), true, (339327/1000000)⟩⟩, ⟨.polynomial 24, [13, 15, 129], ⟨areaIndex (2,3,7), true, (81787/250000)⟩⟩, ⟨.polynomial 30, [141, 136, 11], ⟨areaIndex (2,4,8), true, (313677/1000000)⟩⟩, ⟨.polynomial 25, [5, 121, 14, 128, 10], ⟨areaIndex (0,5,7), true, (68379/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,7), true, (68379/500000)⟩, ⟨areaIndex (2,4,8), true, (313677/1000000)⟩, ⟨areaIndex (2,3,7), true, (81787/250000)⟩, ⟨areaIndex (2,3,4), true, (339327/1000000)⟩, ⟨areaIndex (0,7,8), true, (159527/500000)⟩, ⟨areaIndex (0,4,1), true, (98387/250000)⟩, ⟨areaIndex (0,4,5), true, (80649/250000)⟩, ⟨areaIndex (0,1,7), true, (51887/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [159, 137, 5, 19, 110], ⟨areaIndex (0,3,1), true, (56211/250000)⟩⟩, ⟨.polynomial 27, [23, 134, 131, 20, 144, 135, 108], ⟨areaIndex (2,5,6), true, (197029/1000000)⟩⟩, ⟨.polynomial 5, [0, 130, 124, 146, 20, 133, 81], ⟨areaIndex (2,5,7), true, (123829/1000000)⟩⟩, ⟨.polynomial 7, [8, 125, 131, 18, 154, 127, 14], ⟨areaIndex (0,1,7), true, (52183/250000)⟩⟩, ⟨.polynomial 28, [138, 22, 145, 136, 23, 126, 117], ⟨areaIndex (1,6,7), true, (80953/500000)⟩⟩, ⟨.polynomial 29, [156, 5, 134], ⟨areaIndex (0,4,5), true, (161379/500000)⟩⟩, ⟨.polynomial 10, [157, 2, 134], ⟨areaIndex (0,4,1), true, (98683/250000)⟩⟩, ⟨.polynomial 14, [149, 4, 136], ⟨areaIndex (2,4,5), true, (309829/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,5), true, (309829/1000000)⟩, ⟨areaIndex (0,4,1), true, (98683/250000)⟩, ⟨areaIndex (0,4,5), true, (161379/500000)⟩, ⟨areaIndex (1,6,7), true, (80953/500000)⟩, ⟨areaIndex (0,1,7), true, (52183/250000)⟩, ⟨areaIndex (2,5,7), true, (123829/1000000)⟩, ⟨areaIndex (2,5,6), true, (197029/1000000)⟩, ⟨areaIndex (0,3,1), true, (56211/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [136, 135, 3], ⟨areaIndex (4,1,6), true, (173953/500000)⟩⟩, ⟨.polynomial 17, [12], ⟨areaIndex (2,3,1), true, (339327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [128, 139, 10, 161, 83, 153, 8], ⟨areaIndex (2,6,7), true, (54511/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [128, 139, 7, 162, 10, 118], ⟨areaIndex (3,1,7), false, (632217/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [93, 133, 161, 24, 174, 14, 158], ⟨areaIndex (2,3,6), true, (62997/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [127, 23, 156, 0, 173, 168, 7], ⟨areaIndex (0,5,6), true, (127037/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [89, 146, 3, 1, 15, 149, 139], ⟨areaIndex (4,6,8), true, (63893/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [124, 0, 153, 158, 24, 166, 19], ⟨areaIndex (0,6,7), true, (66617/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,6,7), true, (66617/500000)⟩, ⟨areaIndex (4,6,8), true, (63893/500000)⟩, ⟨areaIndex (0,5,6), true, (127037/500000)⟩, ⟨areaIndex (2,3,6), true, (62997/500000)⟩, ⟨areaIndex (3,1,7), false, (632217/1000000)⟩, ⟨areaIndex (2,6,7), true, (54511/500000)⟩, ⟨areaIndex (2,3,1), true, (339327/1000000)⟩, ⟨areaIndex (4,1,6), true, (173953/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [123, 7, 149, 26, 124, 100], ⟨areaIndex (4,5,6), false, (97963/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 12, 149, 150, 154, 118], ⟨areaIndex (3,4,6), true, (120987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 140, 145, 147, 179, 178, 91], ⟨areaIndex (0,2,7), true, (136293/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 141, 146, 148, 13, 5], ⟨areaIndex (0,5,7), true, (68451/500000)⟩⟩, ⟨.polynomial 20, [171, 0, 149], ⟨areaIndex (0,4,5), true, (161451/500000)⟩⟩, ⟨.polynomial 22, [5, 170, 142], ⟨areaIndex (0,7,8), true, (159617/500000)⟩⟩, ⟨.polynomial 23, [9, 165, 4], ⟨areaIndex (2,3,4), true, (339981/1000000)⟩⟩, ⟨.polynomial 24, [10, 12, 155], ⟨areaIndex (2,3,7), true, (20501/62500)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,7), true, (20501/62500)⟩, ⟨areaIndex (2,3,4), true, (339981/1000000)⟩, ⟨areaIndex (0,7,8), true, (159617/500000)⟩, ⟨areaIndex (0,4,5), true, (161451/500000)⟩, ⟨areaIndex (0,5,7), true, (68451/500000)⟩, ⟨areaIndex (0,2,7), true, (136293/1000000)⟩, ⟨areaIndex (3,4,6), true, (120987/1000000)⟩, ⟨areaIndex (4,5,6), false, (97963/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [167, 162, 9], ⟨areaIndex (2,4,8), true, (156893/500000)⟩⟩, ⟨.polynomial 25, [4, 147, 11, 154, 8], ⟨areaIndex (0,5,7), true, (17117/125000)⟩⟩, ⟨.polynomial 26, [185, 163, 19, 16, 136], ⟨areaIndex (0,3,1), true, (226453/1000000)⟩⟩, ⟨.polynomial 27, [19, 160, 157, 17, 170, 161, 134], ⟨areaIndex (2,5,6), true, (49479/250000)⟩⟩, ⟨.polynomial 5, [0, 156, 150, 172, 17, 159, 107], ⟨areaIndex (2,5,7), true, (24803/200000)⟩⟩, ⟨.polynomial 7, [22, 151, 157, 15, 180, 153, 12], ⟨areaIndex (0,1,7), true, (104569/500000)⟩⟩, ⟨.polynomial 28, [164, 19, 171, 162, 20, 152, 143], ⟨areaIndex (1,6,7), true, (32491/200000)⟩⟩, ⟨.polynomial 29, [182, 5, 160], ⟨areaIndex (0,4,5), true, (40367/125000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,5), true, (40367/125000)⟩, ⟨areaIndex (1,6,7), true, (32491/200000)⟩, ⟨areaIndex (0,1,7), true, (104569/500000)⟩, ⟨areaIndex (2,5,7), true, (24803/200000)⟩, ⟨areaIndex (2,5,6), true, (49479/250000)⟩, ⟨areaIndex (0,3,1), true, (226453/1000000)⟩, ⟨areaIndex (0,5,7), true, (17117/125000)⟩, ⟨areaIndex (2,4,8), true, (156893/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 10, [183, 2, 160], ⟨areaIndex (0,4,1), true, (197569/500000)⟩⟩, ⟨.polynomial 14, [175, 4, 162], ⟨areaIndex (2,4,5), true, (62003/200000)⟩⟩, ⟨.polynomial 15, [162, 161, 3], ⟨areaIndex (4,1,6), true, (69691/200000)⟩⟩, ⟨.polynomial 17, [12], ⟨areaIndex (2,3,1), true, (339981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [154, 165, 10, 187, 109, 179, 8], ⟨areaIndex (2,6,7), true, (27287/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [154, 165, 7, 188, 10, 144], ⟨areaIndex (3,1,7), false, (316009/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [119, 159, 187, 22, 200, 14, 184], ⟨areaIndex (2,3,6), true, (31529/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [153, 21, 182, 0, 199, 194, 7], ⟨areaIndex (0,5,6), true, (50827/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,6), true, (50827/200000)⟩, ⟨areaIndex (2,3,6), true, (31529/250000)⟩, ⟨areaIndex (3,1,7), false, (316009/500000)⟩, ⟨areaIndex (2,6,7), true, (27287/250000)⟩, ⟨areaIndex (2,3,1), true, (339981/1000000)⟩, ⟨areaIndex (4,1,6), true, (69691/200000)⟩, ⟨areaIndex (2,4,5), true, (62003/200000)⟩, ⟨areaIndex (0,4,1), true, (197569/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [115, 172, 3, 1, 15, 175, 165], ⟨areaIndex (4,6,8), true, (31951/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [150, 0, 179, 184, 22, 192, 19], ⟨areaIndex (0,6,7), true, (66631/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [149, 7, 175, 24, 150, 126], ⟨areaIndex (4,5,6), false, (48979/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 12, 175, 176, 180, 144], ⟨areaIndex (3,4,6), true, (4841/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 166, 171, 173, 205, 204, 117], ⟨areaIndex (0,2,7), true, (27259/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 167, 172, 174, 13, 5], ⟨areaIndex (0,5,7), true, (27393/200000)⟩⟩, ⟨.polynomial 20, [197, 0, 175], ⟨areaIndex (0,4,5), true, (64593/200000)⟩⟩, ⟨.polynomial 22, [5, 196, 168], ⟨areaIndex (0,7,8), true, (159631/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,7,8), true, (159631/500000)⟩, ⟨areaIndex (0,4,5), true, (64593/200000)⟩, ⟨areaIndex (0,5,7), true, (27393/200000)⟩, ⟨areaIndex (0,2,7), true, (27259/200000)⟩, ⟨areaIndex (3,4,6), true, (4841/40000)⟩, ⟨areaIndex (4,5,6), false, (48979/125000)⟩, ⟨areaIndex (0,6,7), true, (66631/500000)⟩, ⟨areaIndex (4,6,8), true, (31951/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [9, 191, 4], ⟨areaIndex (2,3,4), true, (340141/1000000)⟩⟩, ⟨.polynomial 24, [10, 12, 181], ⟨areaIndex (2,3,7), true, (41033/125000)⟩⟩, ⟨.polynomial 30, [193, 188, 9], ⟨areaIndex (2,4,8), true, (78451/250000)⟩⟩, ⟨.polynomial 25, [4, 173, 11, 180, 8], ⟨areaIndex (0,5,7), true, (34243/250000)⟩⟩, ⟨.polynomial 26, [211, 189, 19, 16, 162], ⟨areaIndex (0,3,1), true, (45381/200000)⟩⟩, ⟨.polynomial 27, [19, 186, 183, 17, 196, 187, 160], ⟨areaIndex (2,5,6), true, (3096/15625)⟩⟩, ⟨.polynomial 5, [0, 182, 176, 198, 17, 185, 133], ⟨areaIndex (2,5,7), true, (12407/100000)⟩⟩, ⟨.polynomial 7, [22, 177, 183, 15, 206, 179, 12], ⟨areaIndex (0,1,7), true, (10463/50000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,1,7), true, (10463/50000)⟩, ⟨areaIndex (2,5,7), true, (12407/100000)⟩, ⟨areaIndex (2,5,6), true, (3096/15625)⟩, ⟨areaIndex (0,3,1), true, (45381/200000)⟩, ⟨areaIndex (0,5,7), true, (34243/250000)⟩, ⟨areaIndex (2,4,8), true, (78451/250000)⟩, ⟨areaIndex (2,3,7), true, (41033/125000)⟩, ⟨areaIndex (2,3,4), true, (340141/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [190, 19, 197, 188, 20, 178, 169], ⟨areaIndex (1,6,7), true, (1301/8000)⟩⟩, ⟨.polynomial 29, [208, 5, 186], ⟨areaIndex (0,4,5), true, (80743/250000)⟩⟩, ⟨.polynomial 10, [209, 2, 186], ⟨areaIndex (0,4,1), true, (19763/50000)⟩⟩, ⟨.polynomial 14, [201, 4, 188], ⟨areaIndex (2,4,5), true, (31007/100000)⟩⟩, ⟨.polynomial 15, [188, 187, 3], ⟨areaIndex (4,1,6), true, (2789/8000)⟩⟩, ⟨.polynomial 17, [12], ⟨areaIndex (2,3,1), true, (340141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [180, 191, 10, 213, 135, 205, 8], ⟨areaIndex (2,6,7), true, (109181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [180, 191, 7, 214, 10, 170], ⟨areaIndex (3,1,7), false, (315981/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,1,7), false, (315981/500000)⟩, ⟨areaIndex (2,6,7), true, (109181/1000000)⟩, ⟨areaIndex (2,3,1), true, (340141/1000000)⟩, ⟨areaIndex (4,1,6), true, (2789/8000)⟩, ⟨areaIndex (2,4,5), true, (31007/100000)⟩, ⟨areaIndex (0,4,1), true, (19763/50000)⟩, ⟨areaIndex (0,4,5), true, (80743/250000)⟩, ⟨areaIndex (1,6,7), true, (1301/8000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [145, 185, 213, 22, 226, 14, 210], ⟨areaIndex (2,3,6), true, (126151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [179, 21, 208, 0, 225, 220, 7], ⟨areaIndex (0,5,6), true, (5083/20000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [141, 198, 3, 1, 15, 201, 191], ⟨areaIndex (4,6,8), true, (63903/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [176, 0, 205, 210, 22, 218, 19], ⟨areaIndex (0,6,7), true, (66633/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [175, 7, 201, 24, 176, 152], ⟨areaIndex (4,5,6), false, (15673/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 12, 201, 202, 206, 170], ⟨areaIndex (3,4,6), true, (30259/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [1, 192, 197, 199, 12, 4], ⟨areaIndex (0,5,7), true, (6849/50000)⟩⟩, ⟨.polynomial 20, [222, 0, 200], ⟨areaIndex (0,4,5), true, (16149/50000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,5), true, (16149/50000)⟩, ⟨areaIndex (0,5,7), true, (6849/50000)⟩, ⟨areaIndex (3,4,6), true, (30259/250000)⟩, ⟨areaIndex (4,5,6), false, (15673/40000)⟩, ⟨areaIndex (0,6,7), true, (66633/500000)⟩, ⟨areaIndex (4,6,8), true, (63903/500000)⟩, ⟨areaIndex (0,5,6), true, (5083/20000)⟩, ⟨areaIndex (2,3,6), true, (126151/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [4, 221, 193], ⟨areaIndex (0,7,8), true, (159633/500000)⟩⟩, ⟨.polynomial 23, [8, 216, 3], ⟨areaIndex (2,3,4), true, (340187/1000000)⟩⟩, ⟨.polynomial 24, [9, 11, 206], ⟨areaIndex (2,3,7), true, (82083/250000)⟩⟩, ⟨.polynomial 30, [218, 213, 8], ⟨areaIndex (2,4,8), true, (156903/500000)⟩⟩, ⟨.polynomial 25, [4, 198, 10, 205, 7], ⟨areaIndex (0,5,7), true, (68491/500000)⟩⟩, ⟨.polynomial 26, [236, 214, 18, 15, 187], ⟨areaIndex (0,3,1), true, (9081/40000)⟩⟩, ⟨.polynomial 27, [18, 211, 208, 16, 221, 212, 185], ⟨areaIndex (2,5,6), true, (198201/1000000)⟩⟩, ⟨.polynomial 5, [0, 207, 201, 223, 16, 210, 158], ⟨areaIndex (2,5,7), true, (24817/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,7), true, (24817/200000)⟩, ⟨areaIndex (2,5,6), true, (198201/1000000)⟩, ⟨areaIndex (0,3,1), true, (9081/40000)⟩, ⟨areaIndex (0,5,7), true, (68491/500000)⟩, ⟨areaIndex (2,4,8), true, (156903/500000)⟩, ⟨areaIndex (2,3,7), true, (82083/250000)⟩, ⟨areaIndex (2,3,4), true, (340187/1000000)⟩, ⟨areaIndex (0,7,8), true, (159633/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [21, 202, 208, 14, 231, 204, 11], ⟨areaIndex (0,1,7), true, (13081/62500)⟩⟩, ⟨.polynomial 28, [215, 18, 222, 213, 19, 203, 194], ⟨areaIndex (1,6,7), true, (162669/1000000)⟩⟩, ⟨.polynomial 29, [233, 5, 211], ⟨areaIndex (0,4,5), true, (161491/500000)⟩⟩, ⟨.polynomial 10, [234, 2, 211], ⟨areaIndex (0,4,1), true, (12353/31250)⟩⟩, ⟨.polynomial 14, [226, 4, 213], ⟨areaIndex (2,4,5), true, (62017/200000)⟩⟩, ⟨.polynomial 15, [213, 212, 3], ⟨areaIndex (4,1,6), true, (348669/1000000)⟩⟩, ⟨.polynomial 17, [12], ⟨areaIndex (2,3,1), true, (340187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [205, 216, 10, 238, 160, 230, 8], ⟨areaIndex (2,6,7), true, (109189/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,6,7), true, (109189/1000000)⟩, ⟨areaIndex (2,3,1), true, (340187/1000000)⟩, ⟨areaIndex (4,1,6), true, (348669/1000000)⟩, ⟨areaIndex (2,4,5), true, (62017/200000)⟩, ⟨areaIndex (0,4,1), true, (12353/31250)⟩, ⟨areaIndex (0,4,5), true, (161491/500000)⟩, ⟨areaIndex (1,6,7), true, (162669/1000000)⟩, ⟨areaIndex (0,1,7), true, (13081/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [205, 216, 7, 239, 10, 195], ⟨areaIndex (3,1,7), false, (631947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [170, 210, 238, 21, 251, 14, 235], ⟨areaIndex (2,3,6), true, (1577/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [204, 20, 233, 0, 250, 245, 7], ⟨areaIndex (0,5,6), true, (127077/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [166, 223, 3, 1, 15, 226, 216], ⟨areaIndex (4,6,8), true, (127807/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [201, 0, 230, 235, 47, 243, 19], ⟨areaIndex (0,6,7), true, (133267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [200, 7, 226, 23, 201, 177], ⟨areaIndex (4,5,6), false, (391823/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 12, 226, 227, 231, 195], ⟨areaIndex (3,4,6), true, (121039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [1, 217, 222, 224, 12, 4], ⟨areaIndex (0,5,7), true, (17123/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,7), true, (17123/125000)⟩, ⟨areaIndex (3,4,6), true, (121039/1000000)⟩, ⟨areaIndex (4,5,6), false, (391823/1000000)⟩, ⟨areaIndex (0,6,7), true, (133267/1000000)⟩, ⟨areaIndex (4,6,8), true, (127807/1000000)⟩, ⟨areaIndex (0,5,6), true, (127077/500000)⟩, ⟨areaIndex (2,3,6), true, (1577/12500)⟩, ⟨areaIndex (3,1,7), false, (631947/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [247, 0, 225], ⟨areaIndex (0,4,5), true, (40373/125000)⟩⟩, ⟨.polynomial 23, [7, 240, 2], ⟨areaIndex (2,3,4), true, (340199/1000000)⟩⟩, ⟨.polynomial 24, [8, 10, 230], ⟨areaIndex (2,3,7), true, (328349/1000000)⟩⟩, ⟨.polynomial 27, [14, 232, 229, 12, 242, 233, 206], ⟨areaIndex (2,5,6), true, (198217/1000000)⟩⟩, ⟨.polynomial 5, [0, 228, 222, 244, 12, 231, 179], ⟨areaIndex (2,5,7), true, (15511/125000)⟩⟩, ⟨.polynomial 7, [17, 223, 229, 10, 252, 225, 7], ⟨areaIndex (0,1,7), true, (104653/500000)⟩⟩, ⟨.polynomial 10, [253, 0, 230], ⟨areaIndex (0,4,1), true, (197653/500000)⟩⟩, ⟨.polynomial 14, [245, 2, 232], ⟨areaIndex (2,4,5), true, (38761/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,4,5), true, (38761/125000)⟩, ⟨areaIndex (0,4,1), true, (197653/500000)⟩, ⟨areaIndex (0,1,7), true, (104653/500000)⟩, ⟨areaIndex (2,5,7), true, (15511/125000)⟩, ⟨areaIndex (2,5,6), true, (198217/1000000)⟩, ⟨areaIndex (2,3,7), true, (328349/1000000)⟩, ⟨areaIndex (2,3,4), true, (340199/1000000)⟩, ⟨areaIndex (0,4,5), true, (40373/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [6], ⟨areaIndex (2,3,1), true, (340199/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [223, 234, 9, 256, 178, 248, 5], ⟨areaIndex (2,6,7), true, (109191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [187, 227, 255, 13, 268, 7, 252], ⟨areaIndex (2,3,6), true, (126163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [221, 12, 250, 0, 267, 262, 10], ⟨areaIndex (0,5,6), true, (50831/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [14, 230, 235, 237, 11, 0], ⟨areaIndex (0,5,7), true, (27397/200000)⟩⟩, ⟨.polynomial 24, [2, 3, 241], ⟨areaIndex (2,3,7), true, (164177/500000)⟩⟩, ⟨.polynomial 27, [6, 243, 240, 5, 253, 244, 217], ⟨areaIndex (2,5,6), true, (198221/1000000)⟩⟩, ⟨.polynomial 7, [8, 233, 239, 3, 262, 235, 17], ⟨areaIndex (0,1,7), true, (209309/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,7), true, (209309/1000000)⟩, ⟨areaIndex (2,5,6), true, (198221/1000000)⟩, ⟨areaIndex (2,3,7), true, (164177/500000)⟩, ⟨areaIndex (0,5,7), true, (27397/200000)⟩, ⟨areaIndex (0,5,6), true, (50831/200000)⟩, ⟨areaIndex (2,3,6), true, (126163/1000000)⟩, ⟨areaIndex (2,6,7), true, (109191/1000000)⟩, ⟨areaIndex (2,3,1), true, (340199/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 10, [263, 0, 240], ⟨areaIndex (0,4,1), true, (395309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [231, 242, 4, 264, 186, 256, 2], ⟨areaIndex (2,6,7), true, (13649/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [195, 235, 263, 21, 276, 4, 260], ⟨areaIndex (2,3,6), true, (31541/250000)⟩⟩, ⟨.polynomial 24, [0, 1, 247], ⟨areaIndex (2,3,7), true, (82089/250000)⟩⟩, ⟨.polynomial 7, [3, 238, 244, 8, 267, 240, 22], ⟨areaIndex (0,1,7), true, (20931/100000)⟩⟩, ⟨.polynomial 10, [268, 0, 245], ⟨areaIndex (0,4,1), true, (39531/100000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,4,1), true, (39531/100000)⟩, ⟨areaIndex (0,1,7), true, (20931/100000)⟩, ⟨areaIndex (2,3,7), true, (82089/250000)⟩, ⟨areaIndex (2,3,6), true, (31541/250000)⟩, ⟨areaIndex (2,6,7), true, (13649/125000)⟩, ⟨areaIndex (0,4,1), true, (395309/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-39531/100000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((721/1000),[]), (1,[3, 6])]
def factor3 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-82089/250000),[])]
def factor4 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,1), true, (39531/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((39531/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (82089/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((82089/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(96237/200000)), ((31/251),(457403/1000000)), ((542597/1000000),(220/251)), ((540159/1000000),(220/251)), ((540159/1000000),(220/251)), ((540159/1000000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(487313/1000000)), ((594491/1000000),(220/251)), ((232101/500000),(156699/200000)), ((713153/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((711059/1000000),1)]

def box0 : Box := [((31/251),(96237/200000)), ((31/251),(457403/1000000)), ((542597/1000000),(220/251)), ((268697/500000),(220/251)), ((268697/500000),(220/251)), ((268697/500000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(244087/500000)), ((148277/250000),(220/251)), ((230993/500000),(156699/200000)), ((713153/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((708683/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(96237/200000)⟩, ⟨1,13,true,(708683/1000000)⟩, ⟨2,7,false,(244087/500000)⟩, ⟨3,1,false,(457403/1000000)⟩, ⟨3,2,true,(542597/1000000)⟩, ⟨4,8,true,(148277/250000)⟩, ⟨5,9,true,(230993/500000)⟩, ⟨6,10,true,(713153/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(96237/200000)), ((31/251),(457403/1000000)), ((542597/1000000),(220/251)), ((540159/1000000),(220/251)), ((540159/1000000),(220/251)), ((540159/1000000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(487313/1000000)), ((593413/1000000),(220/251)), ((463753/1000000),(156699/200000)), ((713153/1000000),1), ((31/251),(518469/1000000)), ((31/251),(31657/55000)), ((711059/1000000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(540159/1000000)⟩, ⟨2,7,false,(487629/1000000)⟩, ⟨4,8,true,(593413/1000000)⟩, ⟨5,9,true,(463753/1000000)⟩, ⟨8,5,true,(540159/1000000)⟩, ⟨9,4,true,(540159/1000000)⟩, ⟨1,13,true,(711059/1000000)⟩, ⟨2,7,false,(487313/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨4,8,true,(594491/1000000)⟩, ⟨5,9,true,(232101/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAEQ hAPR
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
  exact coordinate_bounds p hbox hs hstate27


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.BoundsRppmpm
