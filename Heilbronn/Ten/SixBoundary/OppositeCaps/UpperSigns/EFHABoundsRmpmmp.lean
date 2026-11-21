module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHABoundsR

/-! The scalar contradiction of the EF/HA route BoundsRmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.BoundsRmpmmp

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

open UpperSigns.EF_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-16490675728817/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((213323209/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-271751076941/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((29974480819119/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((12107/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hP 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (2,6,4) false
    exact h
  let tb8 := (Bracket.fact (2,6,4) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb9 := (Bracket.fact (6,0,5) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb10 := (Bracket.fact (3,7,9) false) :: tb9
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
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 7) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) ((hQ 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,7,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (7,2,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb13 := (Bracket.fact (2,6,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,8,5) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb16 := (Bracket.fact (6,8,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb17 := (Bracket.fact (6,8,1) false) :: tb16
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
  have hf18 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (6,9,0) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (6,9,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (5,7,2) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (4,1,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb23 := (Bracket.fact (5,0,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht23 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht23 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht23 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb24 := (Bracket.fact (9,3,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (19850037451069/62750000000000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (13121730891/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((13121730891/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (82145203/172562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((82145203/172562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (35727641/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35727641/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27022359/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27022359/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (19850037451069/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-19850037451069/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (67424598147/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67424598147/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (-1,[124, 456]), (1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 3 5 6
def clause : Clause := [[(-1,[35, 146]), (-1,[356, 14]), (-1,[56, 134]), (1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (3,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(-1,[23, 69]), (1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (1,[239, 56]), (-1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (-1,[239, 57]), (1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (7,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 2 0 9 5 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 37, 24], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [71, 62, 70, 65, 18], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [72, 40, 0, 54, 18], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 3, [52, 30, 51, 34, 5], ⟨246, true, (23677/200000)⟩⟩, ⟨.polynomial 4, [51, 41, 50, 42, 14], ⟨156, true, (7799/62500)⟩⟩, ⟨.polynomial 5, [74, 43, 66, 2, 12], ⟨13, true, (56453/500000)⟩⟩, ⟨.polynomial 6, [44, 25, 39, 1, 5], ⟨157, true, (55139/500000)⟩⟩, ⟨.polynomial 7, [59, 63, 45, 74, 4, 66, 14], ⟨37, true, (59907/500000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (59907/500000)⟩, ⟨157, true, (55139/500000)⟩, ⟨13, true, (56453/500000)⟩, ⟨156, true, (7799/62500)⟩, ⟨246, true, (23677/200000)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨136, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 50, 31, 59, 42, 52, 11], ⟨257, true, (71839/500000)⟩⟩, ⟨.polynomial 9, [71, 46, 36, 73, 66, 50, 14], ⟨46, true, (125117/1000000)⟩⟩, ⟨.polynomial 10, [73, 43, 40, 4, 69, 50, 15], ⟨47, true, (22247/200000)⟩⟩, ⟨.polynomial 11, [75, 38, 48, 73, 71, 51, 13], ⟨36, true, (50607/250000)⟩⟩, ⟨.polynomial 12, [64, 39, 49, 60, 58, 52, 14], ⟨236, true, (7549/40000)⟩⟩, ⟨.polynomial 13, [50, 39, 35, 53, 49, 40, 15], ⟨367, true, (65551/500000)⟩⟩, ⟨.polynomial 14, [84, 34, 66, 67, 78, 56, 31], ⟨379, true, (121529/1000000)⟩⟩, ⟨.polynomial 15, [7, 68, 0], ⟨39, true, (334343/1000000)⟩⟩]
def state1 : List Endpoint := [⟨39, true, (334343/1000000)⟩, ⟨379, true, (121529/1000000)⟩, ⟨367, true, (65551/500000)⟩, ⟨236, true, (7549/40000)⟩, ⟨36, true, (50607/250000)⟩, ⟨47, true, (22247/200000)⟩, ⟨46, true, (125117/1000000)⟩, ⟨257, true, (71839/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [6, 76, 47], ⟨45, true, (311117/1000000)⟩⟩, ⟨.polynomial 17, [6, 73, 43], ⟨14, true, (59447/200000)⟩⟩, ⟨.polynomial 18, [77, 74, 11], ⟨15, true, (148139/500000)⟩⟩, ⟨.polynomial 19, [6, 65, 56], ⟨235, true, (14989/40000)⟩⟩, ⟨.polynomial 20, [11, 64, 13], ⟨125, true, (86739/250000)⟩⟩, ⟨.polynomial 21, [54, 7, 40], ⟨136, true, (158551/500000)⟩⟩, ⟨.polynomial 22, [55, 7, 40], ⟨139, true, (307529/1000000)⟩⟩, ⟨.polynomial 23, [54, 50, 18], ⟨145, true, (4856/15625)⟩⟩]
def state2 : List Endpoint := [⟨145, true, (4856/15625)⟩, ⟨139, true, (307529/1000000)⟩, ⟨136, true, (158551/500000)⟩, ⟨125, true, (86739/250000)⟩, ⟨235, true, (14989/40000)⟩, ⟨15, true, (148139/500000)⟩, ⟨14, true, (59447/200000)⟩, ⟨45, true, (311117/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 25], ⟨479, true, (149173/1000000)⟩⟩, ⟨.polynomial 25, [6], ⟨13, true, (148139/500000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (10769/15625)⟩⟩, ⟨.polynomial 27, [65], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [44, 65, 88, 16, 43, 40], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [42, 55, 85, 18, 87, 57, 52], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 23, 86, 89, 98, 76, 75], ⟨267, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 24, 87, 90, 96, 72, 71], ⟨347, true, (38683/200000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (38683/200000)⟩, ⟨267, true, (119209/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10769/15625)⟩, ⟨13, true, (148139/500000)⟩, ⟨479, true, (149173/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨347, true, (38683/200000)⟩, ⟨267, true, (119209/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10769/15625)⟩, ⟨13, true, (148139/500000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, true, (4856/15625)⟩, ⟨139, true, (307529/1000000)⟩, ⟨136, true, (158551/500000)⟩, ⟨125, true, (86739/250000)⟩, ⟨235, true, (14989/40000)⟩, ⟨14, true, (59447/200000)⟩, ⟨45, true, (311117/1000000)⟩, ⟨39, true, (334343/1000000)⟩, ⟨379, true, (121529/1000000)⟩, ⟨236, true, (7549/40000)⟩, ⟨257, true, (71839/500000)⟩, ⟨246, true, (23677/200000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 23, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 53, 55, 57, 58, 59, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 82, 85, 86, 87, 88, 90, 91, 96, 97, 98, 99, 101, 102] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [30, 2, 59, 64, 65, 15], ⟨37, true, (121749/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [4, 37, 61, 63, 64, 39, 38], ⟨579, true, (1529/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [31, 50, 58, 19, 70, 1, 66], ⟨67, true, (1931/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [32, 51, 59, 20, 14, 52], ⟨156, true, (64283/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [31, 47, 60, 23, 57, 11, 2], ⟨679, true, (105601/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [30, 40, 58, 60, 17, 54, 51], ⟨357, true, (4519/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [31, 41, 59, 61, 23, 16, 50], ⟨367, true, (36169/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [32, 42, 60, 62, 63, 3, 44], ⟨567, true, (49373/500000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (49373/500000)⟩, ⟨367, true, (36169/250000)⟩, ⟨357, true, (4519/12500)⟩, ⟨679, true, (105601/1000000)⟩, ⟨156, true, (64283/500000)⟩, ⟨67, true, (1931/20000)⟩, ⟨579, true, (1529/12500)⟩, ⟨37, true, (121749/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [13, 48, 53, 8, 60, 32], ⟨357, false, (77911/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [14, 49, 54, 9, 13, 30], ⟨457, false, (457/1000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 50, 55, 10, 59, 18], ⟨157, true, (135581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [35, 0, 56, 5, 76, 17], ⟨37, true, (178403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [3, 4, 5, 60, 61, 1], ⟨156, true, (65089/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [35, 48, 29, 58, 83, 82, 80], ⟨27, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [35, 1, 55, 57, 80, 79, 20], ⟨36, true, (162693/500000)⟩⟩, ⟨.polynomial 28, [27, 38], ⟨239, true, (222171/1000000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (222171/1000000)⟩, ⟨36, true, (162693/500000)⟩, ⟨27, true, (118069/1000000)⟩, ⟨156, true, (65089/500000)⟩, ⟨37, true, (178403/1000000)⟩, ⟨157, true, (135581/1000000)⟩, ⟨457, false, (457/1000)⟩, ⟨357, false, (77911/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [8, 52], ⟨135, true, (174649/250000)⟩⟩, ⟨.polynomial 30, [3, 76, 70], ⟨29, true, (304069/1000000)⟩⟩, ⟨.polynomial 31, [6, 77, 34], ⟨39, true, (98233/250000)⟩⟩, ⟨.polynomial 32, [83, 78, 17], ⟨59, true, (1927/6250)⟩⟩, ⟨.polynomial 33, [82, 17, 56], ⟨16, true, (5651/20000)⟩⟩, ⟨.polynomial 34, [18, 80, 16], ⟨69, true, (295151/1000000)⟩⟩, ⟨.polynomial 35, [40, 77, 11], ⟨125, true, (372259/1000000)⟩⟩, ⟨.polynomial 36, [78, 24, 59], ⟨126, true, (305209/1000000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (305209/1000000)⟩, ⟨125, true, (372259/1000000)⟩, ⟨69, true, (295151/1000000)⟩, ⟨16, true, (5651/20000)⟩, ⟨59, true, (1927/6250)⟩, ⟨39, true, (98233/250000)⟩, ⟨29, true, (304069/1000000)⟩, ⟨135, true, (174649/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [67, 65, 11], ⟨145, true, (158089/500000)⟩⟩, ⟨.polynomial 38, [68, 64, 17], ⟨457, true, (142373/500000)⟩⟩, ⟨.polynomial 39, [96, 4, 8, 11, 58], ⟨26, true, (150583/1000000)⟩⟩, ⟨.polynomial 2, [97, 10, 33, 39, 61], ⟨123, true, (200791/1000000)⟩⟩, ⟨.polynomial 40, [0, 75, 86, 11, 57], ⟨138, true, (111081/1000000)⟩⟩, ⟨.polynomial 41, [81, 0, 79, 12, 34], ⟨358, true, (114171/1000000)⟩⟩, ⟨.polynomial 4, [7, 78, 86, 13, 59], ⟨156, true, (132259/1000000)⟩⟩, ⟨.polynomial 42, [14, 71, 76, 6, 36], ⟨157, true, (136929/1000000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (136929/1000000)⟩, ⟨156, true, (132259/1000000)⟩, ⟨358, true, (114171/1000000)⟩, ⟨138, true, (111081/1000000)⟩, ⟨123, true, (200791/1000000)⟩, ⟨26, true, (150583/1000000)⟩, ⟨457, true, (142373/500000)⟩, ⟨145, true, (158089/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨157, true, (136929/1000000)⟩, ⟨156, true, (132259/1000000)⟩, ⟨358, true, (114171/1000000)⟩, ⟨123, true, (200791/1000000)⟩, ⟨26, true, (150583/1000000)⟩, ⟨457, true, (142373/500000)⟩, ⟨126, true, (305209/1000000)⟩, ⟨16, true, (5651/20000)⟩, ⟨59, true, (1927/6250)⟩, ⟨39, true, (98233/250000)⟩, ⟨29, true, (304069/1000000)⟩, ⟨135, true, (174649/250000)⟩, ⟨239, true, (222171/1000000)⟩, ⟨27, true, (118069/1000000)⟩, ⟨457, false, (457/1000)⟩, ⟨357, true, (4519/12500)⟩, ⟨67, true, (1931/20000)⟩, ⟨579, true, (1529/12500)⟩, ⟨347, true, (38683/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨13, true, (148139/500000)⟩, ⟨139, true, (307529/1000000)⟩, ⟨235, true, (14989/40000)⟩, ⟨14, true, (59447/200000)⟩, ⟨45, true, (311117/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 18, 22, 26, 29, 30, 32, 35, 38, 41, 44, 45, 46, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 101, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [23, 51, 45, 65, 7, 54, 29], ⟨46, true, (1993/15625)⟩⟩, ⟨.polynomial 43, [60, 52, 46, 23, 7, 55, 30], ⟨246, true, (65033/500000)⟩⟩, ⟨.polynomial 10, [26, 51, 7, 22, 66, 55, 31], ⟨47, true, (87477/500000)⟩⟩, ⟨.polynomial 12, [25, 48, 54, 62, 61, 56, 29], ⟨236, true, (204361/1000000)⟩⟩, ⟨.polynomial 44, [46, 22, 25, 9, 54, 48, 33], ⟨479, true, (9377/62500)⟩⟩, ⟨.polynomial 45, [73, 46, 14, 63, 15, 56, 38], ⟨56, true, (97571/1000000)⟩⟩, ⟨.polynomial 46, [74, 23, 18, 70, 16, 21, 42], ⟨257, true, (8457/50000)⟩⟩, ⟨.polynomial 47, [29, 46, 18, 62, 10, 24, 38], ⟨379, true, (148189/1000000)⟩⟩]
def state8 : List Endpoint := [⟨379, true, (148189/1000000)⟩, ⟨257, true, (8457/50000)⟩, ⟨56, true, (97571/1000000)⟩, ⟨479, true, (9377/62500)⟩, ⟨236, true, (204361/1000000)⟩, ⟨47, true, (87477/500000)⟩, ⟨246, true, (65033/500000)⟩, ⟨46, true, (1993/15625)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [7, 2, 55], ⟨45, true, (318123/1000000)⟩⟩, ⟨.polynomial 17, [6, 72, 53], ⟨14, true, (180477/500000)⟩⟩, ⟨.polynomial 48, [7, 71, 5], ⟨49, true, (208993/500000)⟩⟩, ⟨.polynomial 18, [75, 74, 11], ⟨15, true, (322929/1000000)⟩⟩, ⟨.polynomial 19, [8, 70, 63], ⟨235, true, (390361/1000000)⟩⟩, ⟨.polynomial 20, [6, 70, 13], ⟨125, true, (399069/1000000)⟩⟩, ⟨.polynomial 22, [63, 6, 53], ⟨139, true, (334189/1000000)⟩⟩, ⟨.polynomial 23, [62, 60, 16], ⟨145, true, (318259/1000000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (318259/1000000)⟩, ⟨139, true, (334189/1000000)⟩, ⟨125, true, (399069/1000000)⟩, ⟨235, true, (390361/1000000)⟩, ⟨15, true, (322929/1000000)⟩, ⟨49, true, (208993/500000)⟩, ⟨14, true, (180477/500000)⟩, ⟨45, true, (318123/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [31, 30], ⟨347, true, (200019/1000000)⟩⟩, ⟨.polynomial 25, [5], ⟨13, true, (322929/1000000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (681741/1000000)⟩⟩, ⟨.polynomial 27, [30], ⟨345, false, (75351/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 20, 83, 84, 24, 78, 26], ⟨267, true, (134849/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [40, 61, 37, 84, 29, 63, 62], ⟨579, true, (63471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [56, 73, 80, 18, 8, 33], ⟨156, true, (13557/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [55, 70, 81, 21, 36, 20, 87], ⟨67, true, (3357/31250)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (3357/31250)⟩, ⟨156, true, (13557/100000)⟩, ⟨579, true, (63471/500000)⟩, ⟨267, true, (134849/1000000)⟩, ⟨345, false, (75351/250000)⟩, ⟨134, false, (681741/1000000)⟩, ⟨13, true, (322929/1000000)⟩, ⟨347, true, (200019/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [56, 71, 82, 22, 34, 13, 32], ⟨69, true, (10007/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [55, 64, 80, 82, 12, 36, 75], ⟨357, true, (364789/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [56, 65, 81, 83, 84, 3, 67], ⟨567, true, (49939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [8, 71, 76, 10, 9, 17], ⟨17, true, (23323/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 72, 77, 11, 8, 54], ⟨457, false, (455141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 73, 78, 12, 40, 13], ⟨157, true, (69357/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [59, 0, 79, 4, 95, 12], ⟨37, true, (953/5000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [58, 70, 23, 80, 99, 98, 41], ⟨27, true, (15181/125000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (15181/125000)⟩, ⟨37, true, (953/5000)⟩, ⟨157, true, (69357/500000)⟩, ⟨457, false, (455141/1000000)⟩, ⟨17, true, (23323/250000)⟩, ⟨567, true, (49939/500000)⟩, ⟨357, true, (364789/1000000)⟩, ⟨69, true, (10007/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨27, true, (15181/125000)⟩, ⟨37, true, (953/5000)⟩, ⟨157, true, (69357/500000)⟩, ⟨457, false, (455141/1000000)⟩, ⟨17, true, (23323/250000)⟩, ⟨567, true, (49939/500000)⟩, ⟨357, true, (364789/1000000)⟩, ⟨69, true, (10007/31250)⟩, ⟨67, true, (3357/31250)⟩, ⟨156, true, (13557/100000)⟩, ⟨579, true, (63471/500000)⟩, ⟨267, true, (134849/1000000)⟩, ⟨134, false, (681741/1000000)⟩, ⟨13, true, (322929/1000000)⟩, ⟨347, true, (200019/1000000)⟩, ⟨139, true, (334189/1000000)⟩, ⟨235, true, (390361/1000000)⟩, ⟨45, true, (318123/1000000)⟩, ⟨379, true, (148189/1000000)⟩, ⟨257, true, (8457/50000)⟩, ⟨47, true, (87477/500000)⟩, ⟨358, true, (114171/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 23, 24, 25, 29, 34, 51, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [24, 9, 43, 45, 63, 62, 13], ⟨36, true, (329739/1000000)⟩⟩, ⟨.polynomial 28, [17, 27], ⟨239, true, (231441/1000000)⟩⟩, ⟨.polynomial 29, [7, 40], ⟨135, true, (43733/62500)⟩⟩, ⟨.polynomial 30, [3, 62, 56], ⟨29, true, (38431/125000)⟩⟩, ⟨.polynomial 31, [5, 63, 22], ⟨39, true, (431789/1000000)⟩⟩, ⟨.polynomial 50, [25, 9, 47], ⟨14, true, (180623/500000)⟩⟩, ⟨.polynomial 32, [67, 65, 16], ⟨59, true, (156471/500000)⟩⟩, ⟨.polynomial 33, [11, 15, 45], ⟨16, true, (73429/250000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (73429/250000)⟩, ⟨59, true, (156471/500000)⟩, ⟨14, true, (180623/500000)⟩, ⟨39, true, (431789/1000000)⟩, ⟨29, true, (38431/125000)⟩, ⟨135, true, (43733/62500)⟩, ⟨239, true, (231441/1000000)⟩, ⟨36, true, (329739/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [27, 63, 10], ⟨125, true, (200427/500000)⟩⟩, ⟨.polynomial 36, [64, 20, 47], ⟨126, true, (320849/1000000)⟩⟩, ⟨.polynomial 37, [55, 53, 19], ⟨145, true, (32157/100000)⟩⟩, ⟨.polynomial 38, [56, 52, 16], ⟨457, true, (142939/500000)⟩⟩, ⟨.polynomial 39, [77, 19, 8, 11, 46], ⟨26, true, (31253/200000)⟩⟩, ⟨.polynomial 2, [78, 10, 26, 29, 49], ⟨123, true, (109033/500000)⟩⟩, ⟨.polynomial 40, [0, 35, 72, 11, 46], ⟨138, true, (23897/200000)⟩⟩, ⟨.polynomial 41, [67, 0, 65, 12, 27], ⟨358, true, (117099/1000000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (117099/1000000)⟩, ⟨138, true, (23897/200000)⟩, ⟨123, true, (109033/500000)⟩, ⟨26, true, (31253/200000)⟩, ⟨457, true, (142939/500000)⟩, ⟨145, true, (32157/100000)⟩, ⟨126, true, (320849/1000000)⟩, ⟨125, true, (200427/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [7, 65, 72, 13, 48], ⟨156, true, (13593/100000)⟩⟩, ⟨.polynomial 51, [30, 59, 11, 64, 29], ⟨17, true, (23333/250000)⟩⟩, ⟨.polynomial 42, [15, 60, 65, 7, 30], ⟨157, true, (3483/25000)⟩⟩, ⟨.polynomial 9, [13, 68, 62, 81, 11, 71, 46], ⟨46, true, (135917/1000000)⟩⟩, ⟨.polynomial 43, [77, 69, 63, 36, 10, 72, 47], ⟨246, true, (133929/1000000)⟩⟩, ⟨.polynomial 10, [38, 68, 9, 34, 82, 72, 48], ⟨47, true, (184773/1000000)⟩⟩, ⟨.polynomial 12, [38, 65, 71, 79, 78, 73, 46], ⟨236, true, (41383/200000)⟩⟩, ⟨.polynomial 13, [72, 65, 28, 74, 29, 66, 47], ⟨367, true, (150317/1000000)⟩⟩]
def state14 : List Endpoint := [⟨367, true, (150317/1000000)⟩, ⟨236, true, (41383/200000)⟩, ⟨47, true, (184773/1000000)⟩, ⟨246, true, (133929/1000000)⟩, ⟨46, true, (135917/1000000)⟩, ⟨157, true, (3483/25000)⟩, ⟨17, true, (23333/250000)⟩, ⟨156, true, (13593/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [64, 38, 39, 12, 72, 66, 51], ⟨479, true, (6393/40000)⟩⟩, ⟨.polynomial 45, [90, 64, 20, 81, 21, 74, 56], ⟨56, true, (102787/1000000)⟩⟩, ⟨.polynomial 46, [91, 36, 24, 87, 22, 32, 60], ⟨257, true, (43333/250000)⟩⟩, ⟨.polynomial 47, [43, 64, 24, 80, 13, 37, 56], ⟨379, true, (30753/200000)⟩⟩, ⟨.polynomial 16, [8, 2, 73], ⟨45, true, (41463/125000)⟩⟩, ⟨.polynomial 17, [7, 11, 71], ⟨14, true, (74221/200000)⟩⟩, ⟨.polynomial 48, [8, 89, 5], ⟨49, true, (218799/500000)⟩⟩, ⟨.polynomial 18, [92, 13, 12], ⟨15, true, (81413/250000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (81413/250000)⟩, ⟨49, true, (218799/500000)⟩, ⟨14, true, (74221/200000)⟩, ⟨45, true, (41463/125000)⟩, ⟨379, true, (30753/200000)⟩, ⟨257, true, (43333/250000)⟩, ⟨56, true, (102787/1000000)⟩, ⟨479, true, (6393/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [9, 88, 81], ⟨235, true, (78583/200000)⟩⟩, ⟨.polynomial 20, [6, 88, 14], ⟨125, true, (101413/250000)⟩⟩, ⟨.polynomial 21, [81, 10, 72], ⟨136, true, (336317/1000000)⟩⟩, ⟨.polynomial 22, [82, 7, 72], ⟨139, true, (67953/200000)⟩⟩, ⟨.polynomial 23, [81, 79, 19], ⟨145, true, (32193/100000)⟩⟩, ⟨.polynomial 49, [43, 40], ⟨347, true, (202491/1000000)⟩⟩, ⟨.polynomial 25, [6], ⟨13, true, (81413/250000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (67807/100000)⟩⟩]
def state16 : List Endpoint := [⟨134, false, (67807/100000)⟩, ⟨13, true, (81413/250000)⟩, ⟨347, true, (202491/1000000)⟩, ⟨145, true, (32193/100000)⟩, ⟨139, true, (67953/200000)⟩, ⟨136, true, (336317/1000000)⟩, ⟨125, true, (101413/250000)⟩, ⟨235, true, (78583/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨134, false, (67807/100000)⟩, ⟨13, true, (81413/250000)⟩, ⟨347, true, (202491/1000000)⟩, ⟨145, true, (32193/100000)⟩, ⟨139, true, (67953/200000)⟩, ⟨136, true, (336317/1000000)⟩, ⟨125, true, (101413/250000)⟩, ⟨235, true, (78583/200000)⟩, ⟨49, true, (218799/500000)⟩, ⟨14, true, (74221/200000)⟩, ⟨45, true, (41463/125000)⟩, ⟨379, true, (30753/200000)⟩, ⟨257, true, (43333/250000)⟩, ⟨236, true, (41383/200000)⟩, ⟨47, true, (184773/1000000)⟩, ⟨246, true, (133929/1000000)⟩, ⟨157, true, (3483/25000)⟩, ⟨17, true, (23333/250000)⟩, ⟨358, true, (117099/1000000)⟩, ⟨26, true, (31253/200000)⟩, ⟨126, true, (320849/1000000)⟩, ⟨59, true, (156471/500000)⟩, ⟨29, true, (38431/125000)⟩, ⟨135, true, (43733/62500)⟩, ⟨27, true, (15181/125000)⟩, ⟨67, true, (3357/31250)⟩, ⟨16, false, (294981/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22, 24, 27, 30, 33, 36, 37, 40, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [23], ⟨345, false, (18767/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 17, 18, 66, 20, 61, 21], ⟨267, true, (138461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [28, 44, 27, 19, 23, 46, 45], ⟨579, true, (127671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [39, 56, 63, 16, 9, 26], ⟨156, true, (136523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 53, 64, 19, 28, 18, 69], ⟨67, true, (109203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [39, 54, 65, 20, 27, 13, 26], ⟨69, true, (40757/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [38, 47, 63, 65, 13, 29, 58], ⟨357, true, (73077/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [39, 48, 64, 66, 20, 12, 57], ⟨367, true, (150719/1000000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (150719/1000000)⟩, ⟨357, true, (73077/200000)⟩, ⟨69, true, (40757/125000)⟩, ⟨67, true, (109203/1000000)⟩, ⟨156, true, (136523/1000000)⟩, ⟨579, true, (127671/1000000)⟩, ⟨267, true, (138461/1000000)⟩, ⟨345, false, (18767/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [40, 49, 65, 67, 68, 4, 51], ⟨567, true, (1563/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [9, 55, 60, 11, 10, 18], ⟨17, true, (47781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 56, 61, 12, 9, 38], ⟨457, false, (454367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 57, 62, 13, 34, 14], ⟨157, true, (35031/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [43, 0, 63, 5, 78, 13], ⟨37, true, (38391/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [42, 54, 24, 64, 82, 81, 35], ⟨27, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [42, 10, 61, 63, 81, 80, 15], ⟨36, true, (41273/125000)⟩⟩, ⟨.polynomial 28, [22, 45], ⟨239, true, (46591/200000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (46591/200000)⟩, ⟨36, true, (41273/125000)⟩, ⟨27, true, (121903/1000000)⟩, ⟨37, true, (38391/200000)⟩, ⟨157, true, (35031/250000)⟩, ⟨457, false, (454367/1000000)⟩, ⟨17, true, (47781/500000)⟩, ⟨567, true, (1563/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [7, 58], ⟨135, true, (349941/500000)⟩⟩, ⟨.polynomial 30, [3, 80, 74], ⟨29, true, (307903/1000000)⟩⟩, ⟨.polynomial 31, [5, 81, 29], ⟨39, true, (1371/3125)⟩⟩, ⟨.polynomial 50, [33, 9, 65], ⟨14, true, (74667/200000)⟩⟩, ⟨.polynomial 32, [85, 83, 17], ⟨59, true, (313671/1000000)⟩⟩, ⟨.polynomial 33, [11, 16, 63], ⟨16, true, (59553/200000)⟩⟩, ⟨.polynomial 35, [34, 81, 10], ⟨125, true, (50807/125000)⟩⟩, ⟨.polynomial 36, [82, 21, 65], ⟨126, true, (324461/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (324461/1000000)⟩, ⟨125, true, (50807/125000)⟩, ⟨16, true, (59553/200000)⟩, ⟨59, true, (313671/1000000)⟩, ⟨14, true, (74667/200000)⟩, ⟨39, true, (1371/3125)⟩, ⟨29, true, (307903/1000000)⟩, ⟨135, true, (349941/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [75, 16, 66], ⟨136, true, (336719/1000000)⟩⟩, ⟨.polynomial 37, [74, 72, 21], ⟨145, true, (322523/1000000)⟩⟩, ⟨.polynomial 38, [75, 71, 17], ⟨457, true, (17877/62500)⟩⟩, ⟨.polynomial 39, [96, 21, 9, 12, 65], ⟨26, true, (157253/1000000)⟩⟩, ⟨.polynomial 2, [97, 11, 29, 35, 68], ⟨123, true, (55061/250000)⟩⟩, ⟨.polynomial 40, [0, 47, 91, 12, 65], ⟨138, true, (120691/1000000)⟩⟩, ⟨.polynomial 41, [86, 0, 84, 13, 30], ⟨358, true, (58987/500000)⟩⟩, ⟨.polynomial 4, [8, 84, 91, 14, 67], ⟨156, true, (136641/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (136641/1000000)⟩, ⟨358, true, (58987/500000)⟩, ⟨138, true, (120691/1000000)⟩, ⟨123, true, (55061/250000)⟩, ⟨26, true, (157253/1000000)⟩, ⟨457, true, (17877/62500)⟩, ⟨145, true, (322523/1000000)⟩, ⟨136, true, (336719/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨156, true, (136641/1000000)⟩, ⟨358, true, (58987/500000)⟩, ⟨123, true, (55061/250000)⟩, ⟨26, true, (157253/1000000)⟩, ⟨457, true, (17877/62500)⟩, ⟨145, true, (322523/1000000)⟩, ⟨136, true, (336719/1000000)⟩, ⟨126, true, (324461/1000000)⟩, ⟨16, true, (59553/200000)⟩, ⟨59, true, (313671/1000000)⟩, ⟨14, true, (74667/200000)⟩, ⟨39, true, (1371/3125)⟩, ⟨29, true, (307903/1000000)⟩, ⟨135, true, (349941/500000)⟩, ⟨239, true, (46591/200000)⟩, ⟨27, true, (121903/1000000)⟩, ⟨457, false, (454367/1000000)⟩, ⟨357, true, (73077/200000)⟩, ⟨67, true, (109203/1000000)⟩, ⟨579, true, (127671/1000000)⟩, ⟨134, false, (67807/100000)⟩, ⟨13, true, (81413/250000)⟩, ⟨347, true, (202491/1000000)⟩, ⟨139, true, (67953/200000)⟩, ⟨235, true, (78583/200000)⟩, ⟨45, true, (41463/125000)⟩, ⟨16, false, (294981/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21, 25, 27, 29, 32, 33, 34, 36, 39, 42, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [13, 48, 1, 5, 27], ⟨345, true, (61899/500000)⟩⟩, ⟨.polynomial 51, [22, 47, 11, 52, 21], ⟨17, true, (23967/250000)⟩⟩, ⟨.polynomial 42, [15, 48, 53, 7, 22], ⟨157, true, (70113/500000)⟩⟩, ⟨.polynomial 9, [13, 56, 50, 68, 11, 2, 34], ⟨46, true, (13787/100000)⟩⟩, ⟨.polynomial 43, [64, 57, 51, 28, 11, 3, 35], ⟨246, true, (134817/1000000)⟩⟩, ⟨.polynomial 10, [30, 56, 9, 26, 69, 60, 36], ⟨47, true, (187159/1000000)⟩⟩, ⟨.polynomial 12, [30, 53, 59, 66, 65, 61, 34], ⟨236, true, (51833/250000)⟩⟩, ⟨.polynomial 44, [51, 29, 30, 11, 59, 53, 38], ⟨479, true, (80983/500000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (80983/500000)⟩, ⟨236, true, (51833/250000)⟩, ⟨47, true, (187159/1000000)⟩, ⟨246, true, (134817/1000000)⟩, ⟨46, true, (13787/100000)⟩, ⟨157, true, (70113/500000)⟩, ⟨17, true, (23967/250000)⟩, ⟨345, true, (61899/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [76, 51, 19, 67, 20, 61, 43], ⟨56, true, (1037/10000)⟩⟩, ⟨.polynomial 46, [77, 28, 23, 73, 21, 26, 47], ⟨257, true, (173997/1000000)⟩⟩, ⟨.polynomial 47, [34, 51, 23, 66, 12, 29, 43], ⟨379, true, (77293/500000)⟩⟩, ⟨.polynomial 16, [7, 2, 60], ⟨45, true, (33457/100000)⟩⟩, ⟨.polynomial 17, [6, 10, 58], ⟨14, true, (376027/1000000)⟩⟩, ⟨.polynomial 48, [7, 75, 5], ⟨49, true, (3537/8000)⟩⟩, ⟨.polynomial 18, [78, 12, 11], ⟨15, true, (164547/500000)⟩⟩, ⟨.polynomial 19, [8, 74, 68], ⟨235, true, (98333/250000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (98333/250000)⟩, ⟨15, true, (164547/500000)⟩, ⟨49, true, (3537/8000)⟩, ⟨14, true, (376027/1000000)⟩, ⟨45, true, (33457/100000)⟩, ⟨379, true, (77293/500000)⟩, ⟨257, true, (173997/1000000)⟩, ⟨56, true, (1037/10000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [6, 74, 13], ⟨125, true, (407223/1000000)⟩⟩, ⟨.polynomial 22, [68, 6, 58], ⟨139, true, (170293/500000)⟩⟩, ⟨.polynomial 23, [67, 65, 18], ⟨145, true, (322641/1000000)⟩⟩, ⟨.polynomial 49, [36, 35], ⟨347, true, (101549/500000)⟩⟩, ⟨.polynomial 25, [5], ⟨13, true, (164547/500000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (677359/1000000)⟩⟩, ⟨.polynomial 27, [21], ⟨135, false, (438101/500000)⟩⟩, ⟨.polynomial 27, [36], ⟨345, false, (150059/500000)⟩⟩]
def state23 : List Endpoint := [⟨345, false, (150059/500000)⟩, ⟨135, false, (438101/500000)⟩, ⟨134, false, (677359/1000000)⟩, ⟨13, true, (164547/500000)⟩, ⟨347, true, (101549/500000)⟩, ⟨145, true, (322641/1000000)⟩, ⟨139, true, (170293/500000)⟩, ⟨125, true, (407223/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 21, 22, 88, 27, 83, 31], ⟨267, true, (139267/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [51, 67, 43, 23, 34, 69, 68], ⟨579, true, (25557/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [62, 79, 85, 19, 9, 39], ⟨156, true, (4273/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [61, 76, 86, 22, 42, 21, 91], ⟨67, true, (54793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [62, 77, 87, 23, 40, 14, 37], ⟨69, true, (4089/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [61, 70, 85, 87, 13, 42, 81], ⟨357, true, (365477/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [62, 71, 86, 88, 23, 36, 80], ⟨367, true, (37713/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [63, 72, 87, 89, 90, 4, 74], ⟨567, true, (50033/500000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (50033/500000)⟩, ⟨367, true, (37713/250000)⟩, ⟨357, true, (365477/1000000)⟩, ⟨69, true, (4089/12500)⟩, ⟨67, true, (54793/500000)⟩, ⟨156, true, (4273/31250)⟩, ⟨579, true, (25557/200000)⟩, ⟨267, true, (139267/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨567, true, (50033/500000)⟩, ⟨367, true, (37713/250000)⟩, ⟨357, true, (365477/1000000)⟩, ⟨69, true, (4089/12500)⟩, ⟨67, true, (54793/500000)⟩, ⟨156, true, (4273/31250)⟩, ⟨579, true, (25557/200000)⟩, ⟨267, true, (139267/1000000)⟩, ⟨345, false, (150059/500000)⟩, ⟨135, false, (438101/500000)⟩, ⟨134, false, (677359/1000000)⟩, ⟨13, true, (164547/500000)⟩, ⟨347, true, (101549/500000)⟩, ⟨145, true, (322641/1000000)⟩, ⟨139, true, (170293/500000)⟩, ⟨235, true, (98333/250000)⟩, ⟨14, true, (376027/1000000)⟩, ⟨45, true, (33457/100000)⟩, ⟨379, true, (77293/500000)⟩, ⟨257, true, (173997/1000000)⟩, ⟨47, true, (187159/1000000)⟩, ⟨345, true, (61899/500000)⟩, ⟨358, true, (58987/500000)⟩, ⟨136, true, (336719/1000000)⟩, ⟨29, true, (307903/1000000)⟩, ⟨135, true, (349941/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 26, 31, 33, 38, 44, 45, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [10, 44, 48, 12, 11, 16], ⟨17, true, (96811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 45, 49, 13, 9, 28], ⟨457, false, (227113/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 46, 50, 14, 27, 15], ⟨157, true, (14039/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [12, 8, 26, 53, 40, 38], ⟨16, false, (589939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [13, 1, 52, 6, 66, 15], ⟨37, true, (193489/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [33, 44, 23, 53, 70, 69, 29], ⟨27, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [33, 11, 51, 53, 69, 68, 17], ⟨36, true, (165373/500000)⟩⟩, ⟨.polynomial 28, [22, 36], ⟨239, true, (233203/1000000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (233203/1000000)⟩, ⟨36, true, (165373/500000)⟩, ⟨27, true, (24393/200000)⟩, ⟨37, true, (193489/1000000)⟩, ⟨16, false, (589939/1000000)⟩, ⟨157, true, (14039/100000)⟩, ⟨457, false, (227113/500000)⟩, ⟨17, true, (96811/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [8, 48], ⟨135, true, (174979/250000)⟩⟩, ⟨.polynomial 30, [3, 68, 62], ⟨29, true, (61593/200000)⟩⟩, ⟨.polynomial 31, [5, 69, 28], ⟨39, true, (17643/40000)⟩⟩, ⟨.polynomial 50, [31, 10, 55], ⟨14, true, (37697/100000)⟩⟩, ⟨.polynomial 32, [73, 71, 18], ⟨59, true, (62757/200000)⟩⟩, ⟨.polynomial 33, [12, 17, 53], ⟨16, true, (299397/1000000)⟩⟩, ⟨.polynomial 35, [33, 69, 11], ⟨125, true, (407387/1000000)⟩⟩, ⟨.polynomial 36, [70, 22, 55], ⟨126, true, (325267/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (325267/1000000)⟩, ⟨125, true, (407387/1000000)⟩, ⟨16, true, (299397/1000000)⟩, ⟨59, true, (62757/200000)⟩, ⟨14, true, (37697/100000)⟩, ⟨39, true, (17643/40000)⟩, ⟨29, true, (61593/200000)⟩, ⟨135, true, (174979/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [64, 17, 56], ⟨136, true, (84213/250000)⟩⟩, ⟨.polynomial 37, [64, 62, 22], ⟨145, true, (20171/62500)⟩⟩, ⟨.polynomial 38, [65, 61, 18], ⟨457, true, (143033/500000)⟩⟩, ⟨.polynomial 39, [84, 22, 9, 12, 55], ⟨26, true, (78801/500000)⟩⟩, ⟨.polynomial 2, [85, 11, 31, 35, 58], ⟨123, true, (221947/1000000)⟩⟩, ⟨.polynomial 40, [0, 43, 79, 12, 55], ⟨138, true, (60609/500000)⟩⟩, ⟨.polynomial 41, [43, 0, 73, 13, 32], ⟨358, true, (118251/1000000)⟩⟩, ⟨.polynomial 4, [8, 73, 79, 14, 57], ⟨156, true, (3419/25000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (3419/25000)⟩, ⟨358, true, (118251/1000000)⟩, ⟨138, true, (60609/500000)⟩, ⟨123, true, (221947/1000000)⟩, ⟨26, true, (78801/500000)⟩, ⟨457, true, (143033/500000)⟩, ⟨145, true, (20171/62500)⟩, ⟨136, true, (84213/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [15, 70, 1, 6, 50], ⟨345, true, (6197/50000)⟩⟩, ⟨.polynomial 51, [36, 69, 13, 73, 35], ⟨17, true, (96941/1000000)⟩⟩, ⟨.polynomial 42, [17, 70, 74, 8, 36], ⟨157, true, (17551/125000)⟩⟩, ⟨.polynomial 9, [15, 77, 72, 89, 13, 2, 36], ⟨46, true, (6929/50000)⟩⟩, ⟨.polynomial 43, [85, 78, 73, 43, 12, 3, 37], ⟨246, true, (135073/1000000)⟩⟩, ⟨.polynomial 10, [46, 77, 10, 40, 90, 81, 38], ⟨47, true, (94331/500000)⟩⟩, ⟨.polynomial 12, [45, 75, 80, 87, 86, 82, 57], ⟨236, true, (1037/5000)⟩⟩, ⟨.polynomial 44, [73, 43, 45, 12, 80, 75, 40], ⟨479, true, (32473/200000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (32473/200000)⟩, ⟨236, true, (1037/5000)⟩, ⟨47, true, (94331/500000)⟩, ⟨246, true, (135073/1000000)⟩, ⟨46, true, (6929/50000)⟩, ⟨157, true, (17551/125000)⟩, ⟨17, true, (96941/1000000)⟩, ⟨345, true, (6197/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨479, true, (32473/200000)⟩, ⟨236, true, (1037/5000)⟩, ⟨47, true, (94331/500000)⟩, ⟨246, true, (135073/1000000)⟩, ⟨46, true, (6929/50000)⟩, ⟨157, true, (17551/125000)⟩, ⟨17, true, (96941/1000000)⟩, ⟨345, true, (6197/50000)⟩, ⟨156, true, (3419/25000)⟩, ⟨358, true, (118251/1000000)⟩, ⟨123, true, (221947/1000000)⟩, ⟨26, true, (78801/500000)⟩, ⟨136, true, (84213/250000)⟩, ⟨126, true, (325267/1000000)⟩, ⟨59, true, (62757/200000)⟩, ⟨39, true, (17643/40000)⟩, ⟨29, true, (61593/200000)⟩, ⟨135, true, (174979/250000)⟩, ⟨239, true, (233203/1000000)⟩, ⟨27, true, (24393/200000)⟩, ⟨16, false, (589939/1000000)⟩, ⟨457, false, (227113/500000)⟩, ⟨357, true, (365477/1000000)⟩, ⟨67, true, (54793/500000)⟩, ⟨579, true, (25557/200000)⟩, ⟨235, true, (98333/250000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 19, 21, 22, 23, 24, 26, 28, 30, 34, 36, 38, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 45, [65, 41, 15, 56, 16, 50, 33], ⟨56, true, (51999/500000)⟩⟩, ⟨.polynomial 46, [66, 25, 19, 62, 17, 23, 37], ⟨257, true, (87049/500000)⟩⟩, ⟨.polynomial 47, [27, 41, 19, 55, 12, 26, 33], ⟨379, true, (6197/40000)⟩⟩, ⟨.polynomial 16, [7, 2, 50], ⟨45, true, (167789/500000)⟩⟩, ⟨.polynomial 17, [6, 10, 48], ⟨14, true, (378603/1000000)⟩⟩, ⟨.polynomial 48, [7, 64, 5], ⟨49, true, (444027/1000000)⟩⟩, ⟨.polynomial 18, [67, 12, 11], ⟨15, true, (330349/1000000)⟩⟩, ⟨.polynomial 19, [8, 63, 57], ⟨235, true, (1967/5000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (1967/5000)⟩, ⟨15, true, (330349/1000000)⟩, ⟨49, true, (444027/1000000)⟩, ⟨14, true, (378603/1000000)⟩, ⟨45, true, (167789/500000)⟩, ⟨379, true, (6197/40000)⟩, ⟨257, true, (87049/500000)⟩, ⟨56, true, (51999/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [6, 63, 13], ⟨125, true, (203753/500000)⟩⟩, ⟨.polynomial 22, [57, 6, 48], ⟨139, true, (13637/40000)⟩⟩, ⟨.polynomial 23, [57, 55, 18], ⟨145, true, (8069/25000)⟩⟩, ⟨.polynomial 49, [33, 32], ⟨347, true, (127/625)⟩⟩, ⟨.polynomial 25, [5], ⟨13, true, (330349/1000000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (16931/25000)⟩⟩, ⟨.polynomial 27, [21], ⟨135, false, (43803/50000)⟩⟩, ⟨.polynomial 27, [32], ⟨345, false, (75021/250000)⟩⟩]
def state30 : List Endpoint := [⟨345, false, (75021/250000)⟩, ⟨135, false, (43803/50000)⟩, ⟨134, false, (16931/25000)⟩, ⟨13, true, (330349/1000000)⟩, ⟨347, true, (127/625)⟩, ⟨145, true, (8069/25000)⟩, ⟨139, true, (13637/40000)⟩, ⟨125, true, (203753/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 21, 22, 77, 27, 72, 29], ⟨267, true, (8717/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [37, 57, 40, 23, 31, 59, 58], ⟨579, true, (25561/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [52, 68, 74, 19, 9, 35], ⟨156, true, (5471/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [51, 66, 75, 22, 38, 21, 80], ⟨67, true, (109797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [52, 67, 76, 23, 36, 14, 34], ⟨69, true, (327443/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [51, 60, 74, 76, 13, 38, 70], ⟨357, true, (182747/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [52, 61, 75, 77, 78, 3, 63], ⟨567, true, (12509/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [9, 67, 71, 11, 10, 18], ⟨17, true, (48677/500000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (48677/500000)⟩, ⟨567, true, (12509/125000)⟩, ⟨357, true, (182747/500000)⟩, ⟨69, true, (327443/1000000)⟩, ⟨67, true, (109797/1000000)⟩, ⟨156, true, (5471/40000)⟩, ⟨579, true, (25561/200000)⟩, ⟨267, true, (8717/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 68, 72, 12, 8, 51], ⟨457, false, (454201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 69, 73, 13, 42, 14], ⟨157, true, (28087/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [11, 7, 38, 76, 63, 61], ⟨16, false, (589927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [12, 1, 75, 5, 89, 14], ⟨37, true, (3881/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [56, 67, 25, 76, 93, 92, 44], ⟨27, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [56, 10, 74, 76, 92, 91, 16], ⟨36, true, (330951/1000000)⟩⟩, ⟨.polynomial 28, [22, 59], ⟨239, true, (233243/1000000)⟩⟩, ⟨.polynomial 29, [8, 71], ⟨135, true, (349961/500000)⟩⟩]
def state32 : List Endpoint := [⟨135, true, (349961/500000)⟩, ⟨239, true, (233243/1000000)⟩, ⟨36, true, (330951/1000000)⟩, ⟨27, true, (121973/1000000)⟩, ⟨37, true, (3881/20000)⟩, ⟨16, false, (589927/1000000)⟩, ⟨157, true, (28087/200000)⟩, ⟨457, false, (454201/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 30, [3, 91, 85], ⟨29, true, (307973/1000000)⟩⟩, ⟨.polynomial 31, [5, 92, 30], ⟨39, true, (17679/40000)⟩⟩, ⟨.polynomial 50, [36, 10, 78], ⟨14, true, (47377/125000)⟩⟩, ⟨.polynomial 32, [96, 94, 17], ⟨59, true, (62761/200000)⟩⟩, ⟨.polynomial 33, [12, 16, 76], ⟨16, true, (300151/1000000)⟩⟩, ⟨.polynomial 35, [35, 92, 11], ⟨125, true, (407533/1000000)⟩⟩, ⟨.polynomial 36, [93, 21, 78], ⟨126, true, (10171/31250)⟩⟩, ⟨.polynomial 37, [86, 84, 20], ⟨145, true, (12911/40000)⟩⟩]
def state33 : List Endpoint := [⟨145, true, (12911/40000)⟩, ⟨126, true, (10171/31250)⟩, ⟨125, true, (407533/1000000)⟩, ⟨16, true, (300151/1000000)⟩, ⟨59, true, (62761/200000)⟩, ⟨14, true, (47377/125000)⟩, ⟨39, true, (17679/40000)⟩, ⟨29, true, (307973/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨145, true, (12911/40000)⟩, ⟨126, true, (10171/31250)⟩, ⟨125, true, (407533/1000000)⟩, ⟨16, true, (300151/1000000)⟩, ⟨59, true, (62761/200000)⟩, ⟨14, true, (47377/125000)⟩, ⟨39, true, (17679/40000)⟩, ⟨29, true, (307973/1000000)⟩, ⟨135, true, (349961/500000)⟩, ⟨239, true, (233243/1000000)⟩, ⟨36, true, (330951/1000000)⟩, ⟨27, true, (121973/1000000)⟩, ⟨16, false, (589927/1000000)⟩, ⟨457, false, (454201/1000000)⟩, ⟨567, true, (12509/125000)⟩, ⟨357, true, (182747/500000)⟩, ⟨69, true, (327443/1000000)⟩, ⟨67, true, (109797/1000000)⟩, ⟨579, true, (25561/200000)⟩, ⟨135, false, (43803/50000)⟩, ⟨134, false, (16931/25000)⟩, ⟨13, true, (330349/1000000)⟩, ⟨347, true, (127/625)⟩, ⟨139, true, (13637/40000)⟩, ⟨235, true, (1967/5000)⟩, ⟨45, true, (167789/500000)⟩, ⟨345, true, (6197/50000)⟩, ⟨358, true, (118251/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 22, 25, 26, 27, 28, 30, 32, 36, 47, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [48, 44, 14], ⟨457, true, (35759/125000)⟩⟩, ⟨.polynomial 39, [67, 17, 8, 11, 39], ⟨26, true, (39429/250000)⟩⟩, ⟨.polynomial 2, [68, 10, 23, 26, 41], ⟨123, true, (27817/125000)⟩⟩, ⟨.polynomial 40, [0, 30, 62, 11, 39], ⟨138, true, (121393/1000000)⟩⟩, ⟨.polynomial 41, [30, 0, 56, 12, 24], ⟨358, true, (11833/100000)⟩⟩, ⟨.polynomial 4, [7, 56, 62, 13, 41], ⟨156, true, (136779/1000000)⟩⟩, ⟨.polynomial 53, [14, 53, 1, 6, 34], ⟨345, true, (15497/125000)⟩⟩, ⟨.polynomial 51, [28, 52, 12, 56, 27], ⟨17, true, (97411/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (97411/1000000)⟩, ⟨345, true, (15497/125000)⟩, ⟨156, true, (136779/1000000)⟩, ⟨358, true, (11833/100000)⟩, ⟨138, true, (121393/1000000)⟩, ⟨123, true, (27817/125000)⟩, ⟨26, true, (39429/250000)⟩, ⟨457, true, (35759/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 42, [16, 53, 57, 8, 28], ⟨157, true, (70219/500000)⟩⟩, ⟨.polynomial 9, [14, 60, 55, 72, 12, 2, 28], ⟨46, true, (138939/1000000)⟩⟩, ⟨.polynomial 43, [68, 61, 56, 34, 11, 3, 29], ⟨246, true, (16893/125000)⟩⟩, ⟨.polynomial 10, [36, 60, 10, 32, 73, 64, 30], ⟨47, true, (47303/250000)⟩⟩, ⟨.polynomial 12, [36, 58, 63, 70, 69, 65, 41], ⟨236, true, (207411/1000000)⟩⟩, ⟨.polynomial 44, [56, 35, 36, 12, 63, 58, 32], ⟨479, true, (32503/200000)⟩⟩, ⟨.polynomial 45, [80, 56, 20, 71, 21, 65, 49], ⟨56, true, (10411/100000)⟩⟩, ⟨.polynomial 46, [81, 33, 24, 77, 22, 30, 53], ⟨257, true, (87057/500000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (87057/500000)⟩, ⟨56, true, (10411/100000)⟩, ⟨479, true, (32503/200000)⟩, ⟨236, true, (207411/1000000)⟩, ⟨47, true, (47303/250000)⟩, ⟨246, true, (16893/125000)⟩, ⟨46, true, (138939/1000000)⟩, ⟨157, true, (70219/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [40, 56, 24, 70, 13, 34, 49], ⟨379, true, (38757/250000)⟩⟩, ⟨.polynomial 16, [7, 2, 65], ⟨45, true, (336049/1000000)⟩⟩, ⟨.polynomial 17, [6, 10, 63], ⟨14, true, (379623/1000000)⟩⟩, ⟨.polynomial 48, [7, 79, 5], ⟨49, true, (444727/1000000)⟩⟩, ⟨.polynomial 18, [82, 12, 11], ⟨15, true, (330849/1000000)⟩⟩, ⟨.polynomial 19, [8, 78, 72], ⟨235, true, (393411/1000000)⟩⟩, ⟨.polynomial 20, [6, 78, 13], ⟨125, true, (6368/15625)⟩⟩, ⟨.polynomial 22, [72, 6, 63], ⟨139, true, (85257/250000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (85257/250000)⟩, ⟨125, true, (6368/15625)⟩, ⟨235, true, (393411/1000000)⟩, ⟨15, true, (330849/1000000)⟩, ⟨49, true, (444727/1000000)⟩, ⟨14, true, (379623/1000000)⟩, ⟨45, true, (336049/1000000)⟩, ⟨379, true, (38757/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 23, [72, 70, 18], ⟨145, true, (322779/1000000)⟩⟩, ⟨.polynomial 49, [40, 38], ⟨347, true, (101609/500000)⟩⟩, ⟨.polynomial 25, [5], ⟨13, true, (330849/1000000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (677221/1000000)⟩⟩, ⟨.polynomial 27, [21], ⟨135, false, (109503/125000)⟩⟩, ⟨.polynomial 27, [37], ⟨345, false, (150039/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 21, 22, 92, 28, 87, 31], ⟨267, true, (17441/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [43, 72, 48, 23, 35, 74, 73], ⟨579, true, (127809/1000000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (127809/1000000)⟩, ⟨267, true, (17441/125000)⟩, ⟨345, false, (150039/500000)⟩, ⟨135, false, (109503/125000)⟩, ⟨134, false, (677221/1000000)⟩, ⟨13, true, (330849/1000000)⟩, ⟨347, true, (101609/500000)⟩, ⟨145, true, (322779/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨579, true, (127809/1000000)⟩, ⟨267, true, (17441/125000)⟩, ⟨345, false, (150039/500000)⟩, ⟨135, false, (109503/125000)⟩, ⟨134, false, (677221/1000000)⟩, ⟨13, true, (330849/1000000)⟩, ⟨347, true, (101609/500000)⟩, ⟨145, true, (322779/1000000)⟩, ⟨139, true, (85257/250000)⟩, ⟨125, true, (6368/15625)⟩, ⟨235, true, (393411/1000000)⟩, ⟨49, true, (444727/1000000)⟩, ⟨14, true, (379623/1000000)⟩, ⟨45, true, (336049/1000000)⟩, ⟨379, true, (38757/250000)⟩, ⟨257, true, (87057/500000)⟩, ⟨236, true, (207411/1000000)⟩, ⟨47, true, (47303/250000)⟩, ⟨246, true, (16893/125000)⟩, ⟨345, true, (15497/125000)⟩, ⟨358, true, (11833/100000)⟩, ⟨59, true, (62761/200000)⟩, ⟨29, true, (307973/1000000)⟩, ⟨135, true, (349961/500000)⟩, ⟨27, true, (121973/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21, 25, 27, 36, 39, 40, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [33, 48, 54, 16, 9, 23], ⟨156, true, (136781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [32, 46, 55, 19, 25, 18, 60], ⟨67, true, (6867/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [33, 47, 56, 20, 24, 13, 23], ⟨69, true, (327547/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [32, 40, 54, 56, 13, 26, 50], ⟨357, true, (45687/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [33, 41, 55, 57, 58, 3, 43], ⟨567, true, (100073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [9, 47, 51, 11, 10, 17], ⟨17, true, (48783/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 48, 52, 12, 8, 32], ⟨457, false, (454197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 49, 53, 13, 30, 14], ⟨157, true, (140443/1000000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (140443/1000000)⟩, ⟨457, false, (454197/1000000)⟩, ⟨17, true, (48783/500000)⟩, ⟨567, true, (100073/1000000)⟩, ⟨357, true, (45687/125000)⟩, ⟨69, true, (327547/1000000)⟩, ⟨67, true, (6867/62500)⟩, ⟨156, true, (136781/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [11, 0, 54, 4, 68, 13], ⟨37, true, (194267/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [36, 46, 23, 55, 72, 71, 31], ⟨27, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [36, 9, 53, 55, 71, 70, 15], ⟨36, true, (331033/1000000)⟩⟩, ⟨.polynomial 28, [21, 39], ⟨239, true, (933/4000)⟩⟩, ⟨.polynomial 29, [7, 50], ⟨135, true, (699923/1000000)⟩⟩, ⟨.polynomial 30, [3, 70, 64], ⟨29, true, (153987/500000)⟩⟩, ⟨.polynomial 31, [5, 71, 28], ⟨39, true, (88459/200000)⟩⟩, ⟨.polynomial 50, [32, 9, 57], ⟨14, true, (189889/500000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (189889/500000)⟩, ⟨39, true, (88459/200000)⟩, ⟨29, true, (153987/500000)⟩, ⟨135, true, (699923/1000000)⟩, ⟨239, true, (933/4000)⟩, ⟨36, true, (331033/1000000)⟩, ⟨27, true, (60987/500000)⟩, ⟨37, true, (194267/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [75, 73, 16], ⟨59, true, (313809/1000000)⟩⟩, ⟨.polynomial 33, [11, 15, 55], ⟨16, true, (150219/500000)⟩⟩, ⟨.polynomial 35, [33, 71, 10], ⟨125, true, (407557/1000000)⟩⟩, ⟨.polynomial 36, [72, 20, 57], ⟨126, true, (40691/125000)⟩⟩, ⟨.polynomial 37, [65, 63, 19], ⟨145, true, (322781/1000000)⟩⟩, ⟨.polynomial 38, [66, 62, 16], ⟨457, true, (286073/1000000)⟩⟩, ⟨.polynomial 39, [85, 19, 8, 11, 57], ⟨26, true, (78879/500000)⟩⟩, ⟨.polynomial 2, [86, 10, 28, 33, 59], ⟨123, true, (44553/200000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (44553/200000)⟩, ⟨26, true, (78879/500000)⟩, ⟨457, true, (286073/1000000)⟩, ⟨145, true, (322781/1000000)⟩, ⟨126, true, (40691/125000)⟩, ⟨125, true, (407557/1000000)⟩, ⟨16, true, (150219/500000)⟩, ⟨59, true, (313809/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [0, 44, 80, 11, 57], ⟨138, true, (30363/250000)⟩⟩, ⟨.polynomial 41, [44, 0, 74, 12, 29], ⟨358, true, (118351/1000000)⟩⟩, ⟨.polynomial 4, [7, 74, 80, 13, 59], ⟨156, true, (68391/500000)⟩⟩, ⟨.polynomial 53, [14, 71, 1, 6, 52], ⟨345, true, (61993/500000)⟩⟩, ⟨.polynomial 51, [33, 70, 12, 74, 32], ⟨17, true, (97587/1000000)⟩⟩, ⟨.polynomial 9, [13, 77, 72, 89, 11, 1, 32], ⟨46, true, (13907/100000)⟩⟩, ⟨.polynomial 43, [85, 78, 73, 40, 10, 2, 33], ⟨246, true, (67581/500000)⟩⟩, ⟨.polynomial 10, [44, 77, 9, 36, 90, 81, 34], ⟨47, true, (189433/1000000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (189433/1000000)⟩, ⟨246, true, (67581/500000)⟩, ⟨46, true, (13907/100000)⟩, ⟨17, true, (97587/1000000)⟩, ⟨345, true, (61993/500000)⟩, ⟨156, true, (68391/500000)⟩, ⟨358, true, (118351/1000000)⟩, ⟨138, true, (30363/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨47, true, (189433/1000000)⟩, ⟨246, true, (67581/500000)⟩, ⟨46, true, (13907/100000)⟩, ⟨17, true, (97587/1000000)⟩, ⟨345, true, (61993/500000)⟩, ⟨156, true, (68391/500000)⟩, ⟨358, true, (118351/1000000)⟩, ⟨123, true, (44553/200000)⟩, ⟨26, true, (78879/500000)⟩, ⟨457, true, (286073/1000000)⟩, ⟨126, true, (40691/125000)⟩, ⟨59, true, (313809/1000000)⟩, ⟨39, true, (88459/200000)⟩, ⟨29, true, (153987/500000)⟩, ⟨135, true, (699923/1000000)⟩, ⟨239, true, (933/4000)⟩, ⟨27, true, (60987/500000)⟩, ⟨157, true, (140443/1000000)⟩, ⟨457, false, (454197/1000000)⟩, ⟨357, true, (45687/125000)⟩, ⟨579, true, (127809/1000000)⟩, ⟨135, false, (109503/125000)⟩, ⟨347, true, (101609/500000)⟩, ⟨139, true, (85257/250000)⟩, ⟨235, true, (393411/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 17, 18, 19, 20, 22, 24, 25, 28, 32, 35, 38, 40, 42, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [24, 41, 46, 53, 52, 48, 26], ⟨236, true, (207413/1000000)⟩⟩, ⟨.polynomial 44, [39, 23, 24, 10, 46, 41, 22], ⟨479, true, (81279/500000)⟩⟩, ⟨.polynomial 45, [62, 39, 14, 54, 15, 48, 32], ⟨56, true, (2083/20000)⟩⟩, ⟨.polynomial 46, [63, 23, 18, 60, 16, 22, 36], ⟨257, true, (174117/1000000)⟩⟩, ⟨.polynomial 47, [28, 39, 18, 53, 11, 24, 32], ⟨379, true, (31013/200000)⟩⟩, ⟨.polynomial 16, [7, 2, 48], ⟨45, true, (16811/50000)⟩⟩, ⟨.polynomial 17, [6, 9, 46], ⟨14, true, (19001/50000)⟩⟩, ⟨.polynomial 48, [7, 62, 5], ⟨49, true, (444991/1000000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (444991/1000000)⟩, ⟨14, true, (19001/50000)⟩, ⟨45, true, (16811/50000)⟩, ⟨379, true, (31013/200000)⟩, ⟨257, true, (174117/1000000)⟩, ⟨56, true, (2083/20000)⟩, ⟨479, true, (81279/500000)⟩, ⟨236, true, (207413/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [65, 11, 25], ⟨15, true, (33103/100000)⟩⟩, ⟨.polynomial 19, [8, 61, 55], ⟨235, true, (393413/1000000)⟩⟩, ⟨.polynomial 23, [53, 51, 15], ⟨145, true, (161391/500000)⟩⟩, ⟨.polynomial 49, [30, 29], ⟨347, true, (203221/1000000)⟩⟩, ⟨.polynomial 25, [3], ⟨13, true, (33103/100000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (338609/500000)⟩⟩, ⟨.polynomial 27, [18], ⟨135, false, (438007/500000)⟩⟩, ⟨.polynomial 27, [29], ⟨345, false, (300077/1000000)⟩⟩]
def state43 : List Endpoint := [⟨345, false, (300077/1000000)⟩, ⟨135, false, (438007/500000)⟩, ⟨134, false, (338609/500000)⟩, ⟨13, true, (33103/100000)⟩, ⟨347, true, (203221/1000000)⟩, ⟨145, true, (161391/500000)⟩, ⟨235, true, (393413/1000000)⟩, ⟨15, true, (33103/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 33, 19, 73, 24, 68, 26], ⟨267, true, (69773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [46, 60, 69, 18, 33, 17, 74], ⟨67, true, (54951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [47, 61, 70, 19, 31, 10, 29], ⟨69, true, (10237/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [46, 54, 68, 70, 9, 33, 64], ⟨357, true, (365497/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [47, 55, 69, 71, 72, 25, 57], ⟨567, true, (50037/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [7, 61, 65, 9, 8, 14], ⟨17, true, (48823/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 62, 66, 10, 6, 48], ⟨457, false, (113549/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 63, 67, 11, 37, 12], ⟨157, true, (35111/250000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (35111/250000)⟩, ⟨457, false, (113549/250000)⟩, ⟨17, true, (48823/500000)⟩, ⟨567, true, (50037/500000)⟩, ⟨357, true, (365497/1000000)⟩, ⟨69, true, (10237/31250)⟩, ⟨67, true, (54951/500000)⟩, ⟨267, true, (69773/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [9, 0, 68, 4, 82, 11], ⟨37, true, (97173/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [51, 30, 66, 68, 84, 83, 12], ⟨36, true, (165531/500000)⟩⟩, ⟨.polynomial 29, [5, 62], ⟨135, true, (174981/250000)⟩⟩, ⟨.polynomial 31, [2, 82, 22], ⟨39, true, (442411/1000000)⟩⟩, ⟨.polynomial 50, [28, 6, 68], ⟨14, true, (380079/1000000)⟩⟩, ⟨.polynomial 33, [7, 11, 65], ⟨16, true, (75137/250000)⟩⟩, ⟨.polynomial 35, [26, 81, 6], ⟨125, true, (407561/1000000)⟩⟩, ⟨.polynomial 36, [82, 14, 67], ⟨126, true, (162773/500000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (162773/500000)⟩, ⟨125, true, (407561/1000000)⟩, ⟨16, true, (75137/250000)⟩, ⟨14, true, (380079/1000000)⟩, ⟨39, true, (442411/1000000)⟩, ⟨135, true, (174981/250000)⟩, ⟨36, true, (165531/500000)⟩, ⟨37, true, (97173/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨126, true, (162773/500000)⟩, ⟨125, true, (407561/1000000)⟩, ⟨16, true, (75137/250000)⟩, ⟨14, true, (380079/1000000)⟩, ⟨39, true, (442411/1000000)⟩, ⟨135, true, (174981/250000)⟩, ⟨36, true, (165531/500000)⟩, ⟨157, true, (35111/250000)⟩, ⟨457, false, (113549/250000)⟩, ⟨567, true, (50037/500000)⟩, ⟨357, true, (365497/1000000)⟩, ⟨69, true, (10237/31250)⟩, ⟨135, false, (438007/500000)⟩, ⟨134, false, (338609/500000)⟩, ⟨13, true, (33103/100000)⟩, ⟨145, true, (161391/500000)⟩, ⟨235, true, (393413/1000000)⟩, ⟨45, true, (16811/50000)⟩, ⟨345, true, (61993/500000)⟩, ⟨358, true, (118351/1000000)⟩, ⟨59, true, (313809/1000000)⟩, ⟨29, true, (153987/500000)⟩, ⟨27, true, (60987/500000)⟩, ⟨579, true, (127809/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 17, 18, 19, 21, 22, 26, 36, 38, 43, 45, 48, 52, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [41, 37, 9], ⟨457, true, (143037/500000)⟩⟩, ⟨.polynomial 39, [57, 12, 22, 7, 32], ⟨26, true, (157773/1000000)⟩⟩, ⟨.polynomial 2, [58, 7, 16, 18, 34], ⟨123, true, (222847/1000000)⟩⟩, ⟨.polynomial 40, [0, 22, 54, 8, 32], ⟨138, true, (1898/15625)⟩⟩, ⟨.polynomial 41, [22, 0, 48, 9, 17], ⟨358, true, (118357/1000000)⟩⟩, ⟨.polynomial 4, [6, 48, 54, 10, 34], ⟨156, true, (136783/1000000)⟩⟩, ⟨.polynomial 53, [11, 46, 1, 21, 30], ⟨345, true, (30997/250000)⟩⟩, ⟨.polynomial 51, [21, 45, 10, 49, 20], ⟨17, true, (48827/500000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (48827/500000)⟩, ⟨345, true, (30997/250000)⟩, ⟨156, true, (136783/1000000)⟩, ⟨358, true, (118357/1000000)⟩, ⟨138, true, (1898/15625)⟩, ⟨123, true, (222847/1000000)⟩, ⟨26, true, (157773/1000000)⟩, ⟨457, true, (143037/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 9, [11, 51, 47, 63, 10, 1, 20], ⟨46, true, (1739/12500)⟩⟩, ⟨.polynomial 43, [59, 52, 48, 25, 9, 2, 21], ⟨246, true, (135167/1000000)⟩⟩, ⟨.polynomial 10, [27, 52, 9, 24, 64, 55, 22], ⟨47, true, (189513/1000000)⟩⟩, ⟨.polynomial 12, [27, 50, 54, 61, 60, 56, 36], ⟨236, true, (103707/500000)⟩⟩, ⟨.polynomial 45, [68, 47, 16, 61, 33, 55, 40], ⟨56, true, (26041/250000)⟩⟩, ⟨.polynomial 47, [29, 46, 18, 59, 10, 36, 39], ⟨379, true, (77539/500000)⟩⟩, ⟨.polynomial 16, [5, 1, 55], ⟨45, true, (84071/250000)⟩⟩, ⟨.polynomial 17, [4, 7, 53], ⟨14, true, (380167/1000000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (380167/1000000)⟩, ⟨45, true, (84071/250000)⟩, ⟨379, true, (77539/500000)⟩, ⟨56, true, (26041/250000)⟩, ⟨236, true, (103707/500000)⟩, ⟨47, true, (189513/1000000)⟩, ⟨246, true, (135167/1000000)⟩, ⟨46, true, (1739/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [70, 8, 23], ⟨15, true, (165549/500000)⟩⟩, ⟨.polynomial 19, [5, 66, 60], ⟨235, true, (196707/500000)⟩⟩, ⟨.polynomial 22, [60, 4, 51], ⟨139, true, (170539/500000)⟩⟩, ⟨.polynomial 23, [60, 58, 13], ⟨145, true, (322783/1000000)⟩⟩, ⟨.polynomial 49, [30, 28], ⟨347, true, (101611/500000)⟩⟩, ⟨.polynomial 25, [4], ⟨13, true, (165549/500000)⟩⟩, ⟨.polynomial 26, [2], ⟨134, false, (677217/1000000)⟩⟩, ⟨.polynomial 27, [16], ⟨135, false, (219003/250000)⟩⟩]
def state48 : List Endpoint := [⟨135, false, (219003/250000)⟩, ⟨134, false, (677217/1000000)⟩, ⟨13, true, (165549/500000)⟩, ⟨347, true, (101611/500000)⟩, ⟨145, true, (322783/1000000)⟩, ⟨139, true, (170539/500000)⟩, ⟨235, true, (196707/500000)⟩, ⟨15, true, (165549/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 31, 16, 78, 22, 73, 24], ⟨267, true, (139551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [54, 68, 74, 13, 72, 6, 61], ⟨169, true, (36653/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [53, 67, 75, 16, 48, 15, 80], ⟨67, true, (109913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [4, 65, 69, 6, 5, 11], ⟨17, true, (3907/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 66, 70, 7, 33, 8], ⟨157, true, (28089/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [5, 0, 71, 39, 84, 7], ⟨37, true, (97187/500000)⟩⟩, ⟨.polynomial 31, [0, 82, 16], ⟨39, true, (110613/250000)⟩⟩, ⟨.polynomial 50, [20, 3, 69], ⟨14, true, (95047/250000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (95047/250000)⟩, ⟨39, true, (110613/250000)⟩, ⟨37, true, (97187/500000)⟩, ⟨157, true, (28089/200000)⟩, ⟨17, true, (3907/40000)⟩, ⟨67, true, (109913/1000000)⟩, ⟨169, true, (36653/250000)⟩, ⟨267, true, (139551/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨14, true, (95047/250000)⟩, ⟨39, true, (110613/250000)⟩, ⟨157, true, (28089/200000)⟩, ⟨17, true, (3907/40000)⟩, ⟨67, true, (109913/1000000)⟩, ⟨169, true, (36653/250000)⟩, ⟨267, true, (139551/1000000)⟩, ⟨135, false, (219003/250000)⟩, ⟨134, false, (677217/1000000)⟩, ⟨13, true, (165549/500000)⟩, ⟨347, true, (101611/500000)⟩, ⟨145, true, (322783/1000000)⟩, ⟨235, true, (196707/500000)⟩, ⟨45, true, (84071/250000)⟩, ⟨345, true, (30997/250000)⟩, ⟨358, true, (118357/1000000)⟩, ⟨457, true, (143037/500000)⟩, ⟨135, true, (174981/250000)⟩, ⟨59, true, (313809/1000000)⟩, ⟨29, true, (153987/500000)⟩, ⟨27, true, (60987/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 25, 27, 31, 37, 52, 53, 54, 56, 59, 60, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [3, 4, 26], ⟨16, true, (75147/250000)⟩⟩, ⟨.polynomial 36, [40, 7, 27], ⟨126, true, (325551/1000000)⟩⟩, ⟨.polynomial 2, [48, 19, 11, 14, 27], ⟨123, true, (111439/500000)⟩⟩, ⟨.polynomial 40, [0, 18, 45, 20, 27], ⟨138, true, (60739/500000)⟩⟩, ⟨.polynomial 41, [18, 0, 40, 21, 12], ⟨358, true, (118359/1000000)⟩⟩, ⟨.polynomial 53, [22, 37, 0, 16, 26], ⟨345, true, (123989/1000000)⟩⟩, ⟨.polynomial 51, [15, 36, 6, 40, 14], ⟨17, true, (48839/500000)⟩⟩, ⟨.polynomial 9, [7, 42, 38, 52, 6, 1, 14], ⟨46, true, (139137/1000000)⟩⟩]
def state50 : List Endpoint := [⟨46, true, (139137/1000000)⟩, ⟨17, true, (48839/500000)⟩, ⟨345, true, (123989/1000000)⟩, ⟨358, true, (118359/1000000)⟩, ⟨138, true, (60739/500000)⟩, ⟨123, true, (111439/500000)⟩, ⟨126, true, (325551/1000000)⟩, ⟨16, true, (75147/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 43, [49, 43, 39, 20, 6, 2, 15], ⟨246, true, (135169/1000000)⟩⟩, ⟨.polynomial 10, [22, 43, 25, 18, 53, 46, 16], ⟨47, true, (189543/1000000)⟩⟩, ⟨.polynomial 45, [56, 37, 11, 50, 29, 45, 33], ⟨56, true, (104169/1000000)⟩⟩, ⟨.polynomial 16, [3, 0, 44], ⟨45, true, (168153/500000)⟩⟩, ⟨.polynomial 17, [2, 5, 42], ⟨14, true, (380221/1000000)⟩⟩, ⟨.polynomial 18, [57, 6, 15], ⟨15, true, (331123/1000000)⟩⟩, ⟨.polynomial 25, [0], ⟨13, true, (331123/1000000)⟩⟩, ⟨.polynomial 27, [9], ⟨135, false, (876011/1000000)⟩⟩]
def state51 : List Endpoint := [⟨135, false, (876011/1000000)⟩, ⟨13, true, (331123/1000000)⟩, ⟨15, true, (331123/1000000)⟩, ⟨14, true, (380221/1000000)⟩, ⟨45, true, (168153/500000)⟩, ⟨56, true, (104169/1000000)⟩, ⟨47, true, (189543/1000000)⟩, ⟨246, true, (135169/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 49, 56, 7, 36, 6, 60], ⟨67, true, (109917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [25, 47, 51, 27, 2, 4], ⟨17, true, (48843/500000)⟩⟩, ⟨.polynomial 50, [8, 0, 48], ⟨14, true, (380229/1000000)⟩⟩, ⟨.polynomial 51, [4, 49, 0, 53, 27], ⟨17, true, (97687/1000000)⟩⟩, ⟨.polynomial 10, [8, 54, 36, 5, 64, 57, 4], ⟨47, true, (189553/1000000)⟩⟩, ⟨.polynomial 17, [0, 1, 51], ⟨14, true, (4753/12500)⟩⟩, ⟨.polynomial 18, [66, 2, 24], ⟨15, true, (82783/250000)⟩⟩, ⟨.polynomial 54, [3, 6, 49], ⟨16, true, (75151/250000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (75151/250000)⟩, ⟨15, true, (82783/250000)⟩, ⟨14, true, (4753/12500)⟩, ⟨47, true, (189553/1000000)⟩, ⟨17, true, (97687/1000000)⟩, ⟨14, true, (380229/1000000)⟩, ⟨17, true, (48843/500000)⟩, ⟨67, true, (109917/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨16, true, (75151/250000)⟩, ⟨15, true, (82783/250000)⟩, ⟨14, true, (4753/12500)⟩, ⟨157, true, (28089/200000)⟩, ⟨169, true, (36653/250000)⟩, ⟨134, false, (677217/1000000)⟩, ⟨347, true, (101611/500000)⟩, ⟨145, true, (322783/1000000)⟩, ⟨235, true, (196707/500000)⟩, ⟨135, true, (174981/250000)⟩, ⟨59, true, (313809/1000000)⟩, ⟨29, true, (153987/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 26, 29, 32, 34, 35, 36, 41, 42, 43, 50, 52, 53, 54, 55, 58, 59, 60, 62, 64, 66, 67, 68, 70] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 25, [1], ⟨13, true, (82783/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [6, 16, 18, 7, 0, 3], ⟨17, true, (9769/100000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (9769/100000)⟩, ⟨13, true, (82783/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-82783/250000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-4753/12500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-313809/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-196707/500000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((677217/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-75151/250000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-9769/100000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-153987/500000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-174981/250000),[])]
def factor29 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((677217/1000000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-36653/250000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-28089/200000),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (82783/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((82783/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (4753/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((4753/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (313809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((313809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (196707/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((196707/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (677217/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((677217/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (75151/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((75151/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (9769/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((9769/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (174981/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((174981/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (322783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((322783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (36653/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((36653/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (28089/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((28089/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((126677/1000000),(28979/62500)), ((33201/250000),(473831/1000000)), ((269247/500000),(86621/100000)), ((53621/125000),(821793/1000000)), ((269247/500000),(86621/100000)), ((64107/125000),(874689/1000000)), ((88793/200000),(774209/1000000)), ((268877/500000),(220/251)), ((65161/500000),(203517/500000)), ((181973/500000),(755813/1000000)), ((14389/20000),1), ((126677/1000000),(31657/55000)), ((124329/1000000),(508499/1000000)), ((701911/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(483081/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(415627/500000)), ((529671/1000000),(220/251)), ((100749/200000),(220/251)), ((199607/500000),(220/251)), ((346463/1000000),(220/251)), ((16217/125000),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(518467/1000000)), ((21243/31250),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(501297/1000000)⟩, ⟨1,5,true,(100749/200000)⟩, ⟨2,12,false,(518467/1000000)⟩, ⟨3,1,false,(483081/1000000)⟩, ⟨4,3,false,(415627/500000)⟩, ⟨5,13,true,(21243/31250)⟩, ⟨6,6,true,(199607/500000)⟩, ⟨7,8,true,(16217/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(483081/1000000)), ((529671/1000000),(434299/500000)), ((23343/55000),(415627/500000)), ((529671/1000000),(220/251)), ((100749/200000),(220/251)), ((215321/500000),(156699/200000)), ((105443/200000),(220/251)), ((16217/125000),(1381/3125)), ((179673/500000),(6221/8000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(518467/1000000)), ((21243/31250),1)]
def cutGroup1 : List Cut := [⟨8,7,true,(12369/31250)⟩, ⟨9,7,true,(105443/200000)⟩, ⟨10,6,true,(215321/500000)⟩, ⟨11,8,false,(1381/3125)⟩, ⟨12,6,false,(156699/200000)⟩, ⟨13,9,false,(6221/8000)⟩, ⟨14,9,true,(179673/500000)⟩, ⟨15,2,false,(434299/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(465297/1000000)), ((123723/1000000),(483081/1000000)), ((264943/500000),(434299/500000)), ((424523/1000000),(415627/500000)), ((264943/500000),(434299/500000)), ((100749/200000),(54699/62500)), ((215321/500000),(156699/200000)), ((105443/200000),(220/251)), ((16217/125000),(1381/3125)), ((179673/500000),(6221/8000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((123723/1000000),(518467/1000000)), ((21243/31250),1)]
def cutGroup2 : List Cut := [⟨16,4,false,(434299/500000)⟩, ⟨17,5,false,(54699/62500)⟩, ⟨18,12,true,(123723/1000000)⟩, ⟨19,1,true,(123723/1000000)⟩, ⟨20,3,true,(424523/1000000)⟩, ⟨21,0,false,(465297/1000000)⟩, ⟨21,4,true,(264943/500000)⟩, ⟨22,2,true,(264943/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124853/1000000),(465297/1000000)), ((124803/1000000),(29699/62500)), ((264943/500000),(868313/1000000)), ((424523/1000000),(415627/500000)), ((264943/500000),(434299/500000)), ((253039/500000),(54699/62500)), ((215321/500000),(156699/200000)), ((105443/200000),(220/251)), ((16217/125000),(1381/3125)), ((179673/500000),(6221/8000)), ((702049/1000000),1), ((62517/500000),(31657/55000)), ((24789/200000),(25501/50000)), ((21243/31250),1)]
def cutGroup3 : List Cut := [⟨23,0,true,(124853/1000000)⟩, ⟨24,1,true,(124803/1000000)⟩, ⟨0,5,true,(253039/500000)⟩, ⟨2,12,false,(25501/50000)⟩, ⟨25,12,true,(24789/200000)⟩, ⟨26,11,true,(62517/500000)⟩, ⟨3,1,false,(29699/62500)⟩, ⟨27,2,false,(868313/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124853/1000000),(465297/1000000)), ((124803/1000000),(29699/62500)), ((264943/500000),(868313/1000000)), ((424523/1000000),(825619/1000000)), ((535579/1000000),(434299/500000)), ((508523/1000000),(87511/100000)), ((215321/500000),(156699/200000)), ((105443/200000),(220/251)), ((16217/125000),(1381/3125)), ((179673/500000),(6221/8000)), ((712477/1000000),1), ((62517/500000),(31657/55000)), ((24789/200000),(25501/50000)), ((696547/1000000),1)]
def cutGroup4 : List Cut := [⟨27,10,true,(712477/1000000)⟩, ⟨4,3,false,(207263/250000)⟩, ⟨28,4,true,(535579/1000000)⟩, ⟨29,3,false,(825619/1000000)⟩, ⟨5,5,false,(87511/100000)⟩, ⟨5,13,true,(683627/1000000)⟩, ⟨30,13,true,(696547/1000000)⟩, ⟨6,5,true,(508523/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124853/1000000),(465297/1000000)), ((124803/1000000),(29699/62500)), ((264943/500000),(868313/1000000)), ((424523/1000000),(825619/1000000)), ((535579/1000000),(434299/500000)), ((508523/1000000),(87511/100000)), ((437859/1000000),(775563/1000000)), ((535709/1000000),(220/251)), ((4069/31250),(102511/250000)), ((363111/1000000),(94649/125000)), ((712477/1000000),1), ((62517/500000),(31657/55000)), ((24789/200000),(25501/50000)), ((696547/1000000),1)]
def cutGroup5 : List Cut := [⟨7,8,true,(4069/31250)⟩, ⟨31,9,false,(2428/3125)⟩, ⟨32,9,false,(94649/125000)⟩, ⟨9,7,true,(535709/1000000)⟩, ⟨10,6,true,(437859/1000000)⟩, ⟨11,8,false,(102511/250000)⟩, ⟨12,6,false,(775563/1000000)⟩, ⟨14,9,true,(363111/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62541/500000),(465297/1000000)), ((124803/1000000),(29699/62500)), ((535579/1000000),(173449/200000)), ((424523/1000000),(825619/1000000)), ((535579/1000000),(173449/200000)), ((508523/1000000),(874883/1000000)), ((437859/1000000),(775563/1000000)), ((535709/1000000),(220/251)), ((4069/31250),(102511/250000)), ((363111/1000000),(94649/125000)), ((712477/1000000),1), ((62541/500000),(31657/55000)), ((1938/15625),(25501/50000)), ((696547/1000000),1)]
def cutGroup6 : List Cut := [⟨33,2,true,(535579/1000000)⟩, ⟨33,4,false,(868313/1000000)⟩, ⟨34,0,true,(62541/500000)⟩, ⟨35,11,true,(62541/500000)⟩, ⟨15,2,false,(173449/200000)⟩, ⟨16,4,false,(173449/200000)⟩, ⟨17,5,false,(874883/1000000)⟩, ⟨18,12,true,(1938/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62631/500000),(743/1600)), ((33201/250000),(473831/1000000)), ((535579/1000000),(173449/200000)), ((425047/1000000),(825619/1000000)), ((535579/1000000),(173449/200000)), ((508523/1000000),(874883/1000000)), ((437859/1000000),(775563/1000000)), ((535709/1000000),(220/251)), ((4069/31250),(102511/250000)), ((363111/1000000),(94649/125000)), ((712477/1000000),1), ((63313/500000),(31657/55000)), ((62031/500000),(508499/1000000)), ((696547/1000000),1)]
def cutGroup7 : List Cut := [⟨20,3,true,(425047/1000000)⟩, ⟨21,0,false,(743/1600)⟩, ⟨23,0,true,(62631/500000)⟩, ⟨24,1,true,(33201/250000)⟩, ⟨2,12,false,(508499/1000000)⟩, ⟨25,12,true,(62031/500000)⟩, ⟨26,11,true,(63313/500000)⟩, ⟨3,1,false,(473831/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62631/500000),(743/1600)), ((33201/250000),(473831/1000000)), ((535579/1000000),(108369/125000)), ((425047/1000000),(821793/1000000)), ((269247/500000),(173449/200000)), ((64107/125000),(874863/1000000)), ((437859/1000000),(775563/1000000)), ((535709/1000000),(220/251)), ((4069/31250),(102511/250000)), ((363111/1000000),(94649/125000)), ((14389/20000),1), ((63313/500000),(31657/55000)), ((62031/500000),(508499/1000000)), ((701911/1000000),1)]
def cutGroup8 : List Cut := [⟨27,2,false,(108369/125000)⟩, ⟨27,10,true,(14389/20000)⟩, ⟨4,3,false,(823499/1000000)⟩, ⟨28,4,true,(269247/500000)⟩, ⟨29,3,false,(821793/1000000)⟩, ⟨5,5,false,(874863/1000000)⟩, ⟨30,13,true,(701911/1000000)⟩, ⟨6,5,true,(64107/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62631/500000),(743/1600)), ((33201/250000),(473831/1000000)), ((269247/500000),(108369/125000)), ((425047/1000000),(821793/1000000)), ((269247/500000),(173449/200000)), ((64107/125000),(874863/1000000)), ((88793/200000),(774209/1000000)), ((268877/500000),(220/251)), ((65161/500000),(203517/500000)), ((181973/500000),(755813/1000000)), ((14389/20000),1), ((63313/500000),(31657/55000)), ((62031/500000),(508499/1000000)), ((701911/1000000),1)]
def cutGroup9 : List Cut := [⟨7,8,true,(65161/500000)⟩, ⟨32,9,false,(755813/1000000)⟩, ⟨9,7,true,(268877/500000)⟩, ⟨10,6,true,(88793/200000)⟩, ⟨11,8,false,(203517/500000)⟩, ⟨12,6,false,(774209/1000000)⟩, ⟨14,9,true,(181973/500000)⟩, ⟨33,2,true,(269247/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((126677/1000000),(743/1600)), ((33201/250000),(473831/1000000)), ((269247/500000),(86621/100000)), ((53621/125000),(821793/1000000)), ((269247/500000),(86621/100000)), ((64107/125000),(874689/1000000)), ((88793/200000),(774209/1000000)), ((268877/500000),(220/251)), ((65161/500000),(203517/500000)), ((181973/500000),(755813/1000000)), ((14389/20000),1), ((126677/1000000),(31657/55000)), ((124329/1000000),(508499/1000000)), ((701911/1000000),1)]
def cutGroup10 : List Cut := [⟨33,4,false,(108369/125000)⟩, ⟨34,0,true,(126677/1000000)⟩, ⟨35,11,true,(126677/1000000)⟩, ⟨15,2,false,(86621/100000)⟩, ⟨16,4,false,(86621/100000)⟩, ⟨17,5,false,(874689/1000000)⟩, ⟨18,12,true,(124329/1000000)⟩, ⟨20,3,true,(53621/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,0,false,(28979/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-12287380411/50000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((6487777243/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((569764830027/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((60764021381/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-45126110513/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2286810539/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((147702013269/2750000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13916415779/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-6573/50000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-274948071623/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb11 := (Bracket.fact (6,0,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb12 := (Bracket.fact (3,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb13 := (Bracket.fact (7,2,1) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,5) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb17 := (Bracket.fact (6,8,1) false) :: tb16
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
  have hf18 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (6,9,0) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (6,9,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (5,7,2) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (4,1,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb23 := (Bracket.fact (5,0,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb23
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht23⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((85344470923/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb24 := (Bracket.fact (9,3,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨359, false, (741881/1000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨59, false, (647901740563/1000000000000)⟩, ⟨15, false, (16198386863/25000000000)⟩, ⟨14, false, (187003/250000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨13, false, (16198386863/25000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨25, false, (40985188541/62500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4260806883/12500000000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (12287380411/50000000000)⟩, ⟨35, true, (269247/500000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (3498803903/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((3498803903/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (85344470923/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((85344470923/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (741881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((741881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (86621/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((86621/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (126038679563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((126038679563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (817040595131/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((817040595131/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (366703/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((366703/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (366703/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((366703/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (647901740563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((647901740563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (16198386863/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((16198386863/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (187003/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((187003/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (820896243653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((820896243653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16198386863/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16198386863/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (86621/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86621/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (40985188541/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((40985188541/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (56088848989/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-56088848989/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (2751196097/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2751196097/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (13379/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-13379/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4260806883/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4260806883/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (29569204067/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-29569204067/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (12287380411/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-12287380411/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (269247/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-269247/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (144729444877/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-144729444877/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(-1,[23, 69]), (1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (3,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (1,[239, 56]), (-1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (-1,[239, 57]), (1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 2 0 9 5 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 34, 22], ⟨136, false, (68021/100000)⟩⟩, ⟨.polynomial 1, [67, 59, 66, 62, 16], ⟨13, true, (3623/31250)⟩⟩, ⟨.polynomial 2, [68, 58, 65, 63, 14], ⟨25, true, (214627/1000000)⟩⟩, ⟨.polynomial 3, [69, 54, 66, 63, 15], ⟨26, true, (11513/100000)⟩⟩, ⟨.polynomial 4, [70, 39, 2, 53, 18], ⟨123, true, (27963/250000)⟩⟩, ⟨.polynomial 5, [2, 39, 66, 48, 13], ⟨56, true, (95499/1000000)⟩⟩, ⟨.polynomial 6, [50, 40, 49, 41, 14], ⟨156, true, (65613/500000)⟩⟩, ⟨.polynomial 7, [42, 24, 38, 0, 6], ⟨157, true, (56413/500000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (56413/500000)⟩, ⟨156, true, (65613/500000)⟩, ⟨56, true, (95499/1000000)⟩, ⟨123, true, (27963/250000)⟩, ⟨26, true, (11513/100000)⟩, ⟨25, true, (214627/1000000)⟩, ⟨13, true, (3623/31250)⟩, ⟨136, false, (68021/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 62, 43, 72, 3, 65, 13], ⟨37, true, (123483/1000000)⟩⟩, ⟨.polynomial 9, [55, 63, 38, 73, 54, 66, 14], ⟨47, true, (58683/500000)⟩⟩, ⟨.polynomial 10, [45, 50, 31, 58, 42, 51, 11], ⟨257, true, (72601/500000)⟩⟩, ⟨.polynomial 11, [70, 45, 36, 72, 66, 50, 14], ⟨46, true, (65431/500000)⟩⟩, ⟨.polynomial 12, [61, 37, 46, 57, 55, 50, 12], ⟨236, true, (99037/500000)⟩⟩, ⟨.polynomial 13, [47, 37, 33, 51, 46, 38, 13], ⟨367, true, (134927/1000000)⟩⟩, ⟨.polynomial 14, [80, 32, 63, 64, 75, 54, 29], ⟨379, true, (1033/8000)⟩⟩, ⟨.polynomial 15, [6, 65, 0], ⟨39, true, (43201/125000)⟩⟩]
def state1 : List Endpoint := [⟨39, true, (43201/125000)⟩, ⟨379, true, (1033/8000)⟩, ⟨367, true, (134927/1000000)⟩, ⟨236, true, (99037/500000)⟩, ⟨46, true, (65431/500000)⟩, ⟨257, true, (72601/500000)⟩, ⟨47, true, (58683/500000)⟩, ⟨37, true, (123483/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 10, 44], ⟨45, true, (319361/1000000)⟩⟩, ⟨.polynomial 17, [7, 71, 41], ⟨14, true, (151683/500000)⟩⟩, ⟨.polynomial 18, [75, 72, 10], ⟨15, true, (149413/500000)⟩⟩, ⟨.polynomial 19, [6, 62, 53], ⟨235, true, (192037/500000)⟩⟩, ⟨.polynomial 20, [9, 61, 12], ⟨125, true, (87757/250000)⟩⟩, ⟨.polynomial 21, [52, 7, 38], ⟨136, true, (320927/1000000)⟩⟩, ⟨.polynomial 22, [50, 47, 15], ⟨145, true, (158613/500000)⟩⟩, ⟨.polynomial 23, [4], ⟨13, true, (149413/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (149413/500000)⟩, ⟨145, true, (158613/500000)⟩, ⟨136, true, (320927/1000000)⟩, ⟨125, true, (87757/250000)⟩, ⟨235, true, (192037/500000)⟩, ⟨15, true, (149413/500000)⟩, ⟨14, true, (151683/500000)⟩, ⟨45, true, (319361/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1], ⟨134, false, (341387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [39, 59, 19, 85, 38, 35], ⟨16, false, (578371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [37, 50, 80, 16, 82, 52, 47], ⟨579, true, (929/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [37, 19, 81, 84, 23, 70, 69], ⟨267, true, (2471/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [37, 1, 78, 85, 89, 12], ⟨37, true, (15863/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [3, 46, 81, 83, 85, 50, 48], ⟨579, true, (30727/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [38, 64, 73, 17, 94, 1, 87], ⟨67, true, (97299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [39, 65, 74, 18, 10, 66], ⟨156, true, (26503/200000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (26503/200000)⟩, ⟨67, true, (97299/1000000)⟩, ⟨579, true, (30727/250000)⟩, ⟨37, true, (15863/125000)⟩, ⟨267, true, (2471/20000)⟩, ⟨579, true, (929/8000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨134, false, (341387/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨156, true, (26503/200000)⟩, ⟨67, true, (97299/1000000)⟩, ⟨579, true, (30727/250000)⟩, ⟨267, true, (2471/20000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨134, false, (341387/500000)⟩, ⟨13, true, (149413/500000)⟩, ⟨145, true, (158613/500000)⟩, ⟨136, true, (320927/1000000)⟩, ⟨235, true, (192037/500000)⟩, ⟨14, true, (151683/500000)⟩, ⟨45, true, (319361/1000000)⟩, ⟨379, true, (1033/8000)⟩, ⟨236, true, (99037/500000)⟩, ⟨257, true, (72601/500000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨359, false, (741881/1000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (269247/500000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 14, 15, 17, 19, 21, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 46, 48, 49, 51, 53, 55, 56, 57, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 79, 82, 85, 86, 89, 93, 94, 95, 97, 98] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [19, 26, 44, 45, 9, 39, 37], ⟨357, true, (46867/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [20, 27, 45, 46, 14, 9, 36], ⟨367, true, (154427/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [21, 28, 46, 47, 48, 2, 30], ⟨567, true, (100289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [8, 34, 39, 44, 46, 21], ⟨357, false, (38251/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 35, 40, 45, 43, 11], ⟨157, true, (68869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [23, 0, 41, 4, 58, 11], ⟨37, true, (4679/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [2, 3, 4, 44, 45, 1], ⟨156, true, (134653/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [23, 33, 19, 43, 64, 63, 62], ⟨27, true, (23667/200000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (23667/200000)⟩, ⟨156, true, (134653/1000000)⟩, ⟨37, true, (4679/25000)⟩, ⟨157, true, (68869/500000)⟩, ⟨357, false, (38251/62500)⟩, ⟨567, true, (100289/1000000)⟩, ⟨367, true, (154427/1000000)⟩, ⟨357, true, (46867/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [17, 25], ⟨239, true, (11501/50000)⟩⟩, ⟨.polynomial 26, [6, 36], ⟨135, true, (700139/1000000)⟩⟩, ⟨.polynomial 27, [2, 59, 54], ⟨29, true, (60867/200000)⟩⟩, ⟨.polynomial 28, [5, 60, 23], ⟨39, true, (81857/200000)⟩⟩, ⟨.polynomial 29, [64, 61, 14], ⟨59, true, (77227/250000)⟩⟩, ⟨.polynomial 30, [64, 14, 40], ⟨16, true, (283299/1000000)⟩⟩, ⟨.polynomial 31, [28, 59, 9], ⟨125, true, (18797/50000)⟩⟩, ⟨.polynomial 32, [60, 18, 42], ⟨126, true, (6191/20000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (6191/20000)⟩, ⟨125, true, (18797/50000)⟩, ⟨16, true, (283299/1000000)⟩, ⟨59, true, (77227/250000)⟩, ⟨39, true, (81857/200000)⟩, ⟨29, true, (60867/200000)⟩, ⟨135, true, (700139/1000000)⟩, ⟨239, true, (11501/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [50, 48, 9], ⟨145, true, (320653/1000000)⟩⟩, ⟨.polynomial 34, [51, 47, 14], ⟨457, true, (286289/1000000)⟩⟩, ⟨.polynomial 4, [75, 8, 24, 27, 43], ⟨123, true, (51917/250000)⟩⟩, ⟨.polynomial 6, [4, 57, 65, 9, 42], ⟨156, true, (34113/250000)⟩⟩, ⟨.polynomial 35, [10, 51, 56, 3, 25], ⟨157, true, (139041/1000000)⟩⟩, ⟨.polynomial 11, [31, 59, 53, 74, 7, 64, 39], ⟨46, true, (67071/500000)⟩⟩, ⟨.polynomial 36, [69, 60, 54, 31, 6, 65, 40], ⟨246, true, (69921/500000)⟩⟩, ⟨.polynomial 37, [34, 59, 5, 29, 75, 65, 41], ⟨47, true, (180313/1000000)⟩⟩]
def state6 : List Endpoint := [⟨47, true, (180313/1000000)⟩, ⟨246, true, (69921/500000)⟩, ⟨46, true, (67071/500000)⟩, ⟨157, true, (139041/1000000)⟩, ⟨156, true, (34113/250000)⟩, ⟨123, true, (51917/250000)⟩, ⟨457, true, (286289/1000000)⟩, ⟨145, true, (320653/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 12, [33, 56, 62, 71, 70, 66, 39], ⟨236, true, (21553/100000)⟩⟩, ⟨.polynomial 38, [82, 53, 13, 71, 14, 63, 47], ⟨56, true, (102283/1000000)⟩⟩, ⟨.polynomial 39, [83, 28, 17, 78, 15, 25, 50], ⟨257, true, (35797/200000)⟩⟩, ⟨.polynomial 40, [36, 53, 17, 71, 8, 29, 47], ⟨379, true, (3093/20000)⟩⟩, ⟨.polynomial 16, [6, 2, 62], ⟨45, true, (13177/40000)⟩⟩, ⟨.polynomial 17, [5, 80, 60], ⟨14, true, (366313/1000000)⟩⟩, ⟨.polynomial 18, [82, 81, 9], ⟨15, true, (325041/1000000)⟩⟩, ⟨.polynomial 19, [6, 77, 69], ⟨235, true, (40153/100000)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (40153/100000)⟩, ⟨15, true, (325041/1000000)⟩, ⟨14, true, (366313/1000000)⟩, ⟨45, true, (13177/40000)⟩, ⟨379, true, (3093/20000)⟩, ⟨257, true, (35797/200000)⟩, ⟨56, true, (102283/1000000)⟩, ⟨236, true, (21553/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨235, true, (40153/100000)⟩, ⟨15, true, (325041/1000000)⟩, ⟨14, true, (366313/1000000)⟩, ⟨45, true, (13177/40000)⟩, ⟨379, true, (3093/20000)⟩, ⟨257, true, (35797/200000)⟩, ⟨236, true, (21553/100000)⟩, ⟨47, true, (180313/1000000)⟩, ⟨246, true, (69921/500000)⟩, ⟨157, true, (139041/1000000)⟩, ⟨156, true, (34113/250000)⟩, ⟨123, true, (51917/250000)⟩, ⟨59, true, (77227/250000)⟩, ⟨29, true, (60867/200000)⟩, ⟨135, true, (700139/1000000)⟩, ⟨27, true, (23667/200000)⟩, ⟨67, true, (97299/1000000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨359, false, (741881/1000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (269247/500000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 19, 21, 22, 24, 33, 36, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [5, 46, 9], ⟨125, true, (205513/500000)⟩⟩, ⟨.polynomial 22, [38, 36, 11], ⟨145, true, (80613/250000)⟩⟩, ⟨.polynomial 23, [3], ⟨13, true, (325041/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (169387/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [21, 34, 20, 56, 16, 36, 35], ⟨579, true, (127717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [31, 45, 52, 11, 4, 19], ⟨156, true, (140901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [30, 43, 53, 14, 21, 13, 59], ⟨67, true, (54091/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [29, 36, 52, 53, 7, 21, 46], ⟨357, true, (379289/1000000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (379289/1000000)⟩, ⟨67, true, (54091/500000)⟩, ⟨156, true, (140901/1000000)⟩, ⟨579, true, (127717/1000000)⟩, ⟨134, false, (169387/250000)⟩, ⟨13, true, (325041/1000000)⟩, ⟨145, true, (80613/250000)⟩, ⟨125, true, (205513/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [30, 37, 53, 54, 55, 2, 39], ⟨567, true, (25459/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [5, 43, 47, 51, 6, 11], ⟨17, true, (18979/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [6, 44, 48, 52, 21, 58], ⟨127, true, (46721/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 45, 49, 53, 25, 9], ⟨157, true, (3509/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [33, 0, 50, 4, 66, 9], ⟨37, true, (200141/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [32, 42, 17, 51, 70, 69, 26], ⟨27, true, (60893/500000)⟩⟩, ⟨.polynomial 25, [14, 34], ⟨239, true, (120237/500000)⟩⟩, ⟨.polynomial 26, [6, 45], ⟨135, true, (350843/500000)⟩⟩]
def state9 : List Endpoint := [⟨135, true, (350843/500000)⟩, ⟨239, true, (120237/500000)⟩, ⟨27, true, (60893/500000)⟩, ⟨37, true, (200141/1000000)⟩, ⟨157, true, (3509/25000)⟩, ⟨127, true, (46721/500000)⟩, ⟨17, true, (18979/200000)⟩, ⟨567, true, (25459/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [2, 66, 61], ⟨29, true, (153893/500000)⟩⟩, ⟨.polynomial 28, [4, 67, 21], ⟨39, true, (447791/1000000)⟩⟩, ⟨.polynomial 41, [25, 8, 52], ⟨14, true, (23013/62500)⟩⟩, ⟨.polynomial 29, [72, 69, 14], ⟨59, true, (313717/1000000)⟩⟩, ⟨.polynomial 30, [10, 13, 50], ⟨16, true, (296077/1000000)⟩⟩, ⟨.polynomial 31, [26, 10, 9], ⟨125, true, (412787/1000000)⟩⟩, ⟨.polynomial 33, [59, 57, 16], ⟨145, true, (326901/1000000)⟩⟩, ⟨.polynomial 34, [60, 56, 14], ⟨457, true, (71959/250000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (71959/250000)⟩, ⟨145, true, (326901/1000000)⟩, ⟨125, true, (412787/1000000)⟩, ⟨16, true, (296077/1000000)⟩, ⟨59, true, (313717/1000000)⟩, ⟨14, true, (23013/62500)⟩, ⟨39, true, (447791/1000000)⟩, ⟨29, true, (153893/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [81, 8, 21, 24, 52], ⟨123, true, (28251/125000)⟩⟩, ⟨.polynomial 6, [3, 65, 72, 9, 51], ⟨156, true, (141321/1000000)⟩⟩, ⟨.polynomial 42, [23, 60, 7, 64, 22], ⟨17, true, (19031/200000)⟩⟩, ⟨.polynomial 43, [2, 61, 75, 65, 23], ⟨127, true, (2399/25000)⟩⟩, ⟨.polynomial 35, [12, 62, 66, 5, 24], ⟨157, true, (141183/1000000)⟩⟩, ⟨.polynomial 11, [10, 69, 64, 83, 8, 73, 50], ⟨46, true, (143077/1000000)⟩⟩, ⟨.polynomial 37, [33, 68, 6, 27, 83, 73, 51], ⟨47, true, (95319/500000)⟩⟩, ⟨.polynomial 12, [31, 66, 71, 79, 78, 74, 49], ⟨236, true, (21843/100000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (21843/100000)⟩, ⟨47, true, (95319/500000)⟩, ⟨46, true, (143077/1000000)⟩, ⟨157, true, (141183/1000000)⟩, ⟨127, true, (2399/25000)⟩, ⟨17, true, (19031/200000)⟩, ⟨156, true, (141321/1000000)⟩, ⟨123, true, (28251/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨236, true, (21843/100000)⟩, ⟨47, true, (95319/500000)⟩, ⟨46, true, (143077/1000000)⟩, ⟨157, true, (141183/1000000)⟩, ⟨127, true, (2399/25000)⟩, ⟨17, true, (19031/200000)⟩, ⟨156, true, (141321/1000000)⟩, ⟨123, true, (28251/125000)⟩, ⟨59, true, (313717/1000000)⟩, ⟨39, true, (447791/1000000)⟩, ⟨29, true, (153893/500000)⟩, ⟨135, true, (350843/500000)⟩, ⟨239, true, (120237/500000)⟩, ⟨27, true, (60893/500000)⟩, ⟨37, true, (200141/1000000)⟩, ⟨357, true, (379289/1000000)⟩, ⟨67, true, (54091/500000)⟩, ⟨579, true, (127717/1000000)⟩, ⟨235, true, (40153/100000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (269247/500000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 15, 16, 17, 18, 19, 24, 25, 27, 32, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [55, 31, 9, 46, 10, 40, 25], ⟨56, true, (26901/250000)⟩⟩, ⟨.polynomial 39, [56, 18, 13, 52, 11, 16, 28], ⟨257, true, (91961/500000)⟩⟩, ⟨.polynomial 40, [20, 31, 13, 47, 9, 19, 26], ⟨379, true, (80451/500000)⟩⟩, ⟨.polynomial 16, [5, 2, 40], ⟨45, true, (343681/1000000)⟩⟩, ⟨.polynomial 17, [5, 9, 38], ⟨14, true, (378793/1000000)⟩⟩, ⟨.polynomial 18, [56, 10, 8], ⟨15, true, (164669/500000)⟩⟩, ⟨.polynomial 19, [6, 52, 46], ⟨235, true, (40443/100000)⟩⟩, ⟨.polynomial 20, [5, 11, 10], ⟨125, true, (84213/200000)⟩⟩]
def state12 : List Endpoint := [⟨125, true, (84213/200000)⟩, ⟨235, true, (40443/100000)⟩, ⟨15, true, (164669/500000)⟩, ⟨14, true, (378793/1000000)⟩, ⟨45, true, (343681/1000000)⟩, ⟨379, true, (80451/500000)⟩, ⟨257, true, (91961/500000)⟩, ⟨56, true, (26901/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [45, 43, 14], ⟨145, true, (327321/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨13, true, (164669/500000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (672679/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [30, 41, 27, 16, 19, 43, 42], ⟨579, true, (12849/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [38, 52, 58, 12, 25, 26, 63], ⟨67, true, (27559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [39, 53, 59, 13, 5, 24], ⟨156, true, (142371/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [37, 43, 59, 18, 7, 25, 53], ⟨357, true, (380109/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [38, 44, 60, 19, 61, 1, 46], ⟨567, true, (102107/1000000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (102107/1000000)⟩, ⟨357, true, (380109/1000000)⟩, ⟨156, true, (142371/1000000)⟩, ⟨67, true, (27559/250000)⟩, ⟨579, true, (12849/100000)⟩, ⟨134, false, (672679/1000000)⟩, ⟨13, true, (164669/500000)⟩, ⟨145, true, (327321/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [5, 50, 54, 58, 6, 11], ⟨17, true, (97901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [6, 51, 55, 59, 24, 64], ⟨127, true, (48327/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 52, 56, 60, 29, 9], ⟨157, true, (142263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [41, 0, 57, 4, 71, 9], ⟨37, true, (101167/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [41, 49, 17, 58, 75, 74, 30], ⟨27, true, (7641/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [41, 7, 56, 58, 74, 73, 11], ⟨36, true, (67491/200000)⟩⟩, ⟨.polynomial 26, [6, 52], ⟨135, true, (701957/1000000)⟩⟩, ⟨.polynomial 27, [2, 72, 68], ⟨29, true, (9633/31250)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (9633/31250)⟩, ⟨135, true, (701957/1000000)⟩, ⟨36, true, (67491/200000)⟩, ⟨27, true, (7641/62500)⟩, ⟨37, true, (101167/500000)⟩, ⟨157, true, (142263/1000000)⟩, ⟨127, true, (48327/500000)⟩, ⟨17, true, (97901/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [4, 73, 21], ⟨39, true, (114059/250000)⟩⟩, ⟨.polynomial 41, [26, 8, 59], ⟨14, true, (381539/1000000)⟩⟩, ⟨.polynomial 29, [77, 75, 14], ⟨59, true, (31449/100000)⟩⟩, ⟨.polynomial 30, [10, 14, 57], ⟨16, true, (301137/1000000)⟩⟩, ⟨.polynomial 31, [26, 10, 9], ⟨125, true, (422839/1000000)⟩⟩, ⟨.polynomial 33, [66, 64, 15], ⟨145, true, (328371/1000000)⟩⟩, ⟨.polynomial 34, [67, 63, 14], ⟨457, true, (288107/1000000)⟩⟩, ⟨.polynomial 4, [86, 8, 21, 24, 59], ⟨123, true, (229131/1000000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (229131/1000000)⟩, ⟨457, true, (288107/1000000)⟩, ⟨145, true, (328371/1000000)⟩, ⟨125, true, (422839/1000000)⟩, ⟨16, true, (301137/1000000)⟩, ⟨59, true, (31449/100000)⟩, ⟨14, true, (381539/1000000)⟩, ⟨39, true, (114059/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [87, 71, 7, 25, 60], ⟨239, true, (242969/1000000)⟩⟩, ⟨.polynomial 6, [4, 73, 79, 10, 59], ⟨156, true, (14263/100000)⟩⟩, ⟨.polynomial 42, [24, 68, 8, 72, 23], ⟨17, true, (2457/25000)⟩⟩, ⟨.polynomial 43, [3, 69, 82, 73, 24], ⟨127, true, (48543/500000)⟩⟩, ⟨.polynomial 35, [13, 70, 74, 6, 25], ⟨157, true, (71223/500000)⟩⟩, ⟨.polynomial 11, [11, 77, 72, 89, 9, 81, 59], ⟨46, true, (14529/100000)⟩⟩, ⟨.polynomial 37, [34, 76, 7, 28, 89, 81, 60], ⟨47, true, (193699/1000000)⟩⟩, ⟨.polynomial 12, [32, 74, 79, 86, 85, 82, 59], ⟨236, true, (218911/1000000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (218911/1000000)⟩, ⟨47, true, (193699/1000000)⟩, ⟨46, true, (14529/100000)⟩, ⟨157, true, (71223/500000)⟩, ⟨127, true, (48543/500000)⟩, ⟨17, true, (2457/25000)⟩, ⟨156, true, (14263/100000)⟩, ⟨239, true, (242969/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨236, true, (218911/1000000)⟩, ⟨47, true, (193699/1000000)⟩, ⟨46, true, (14529/100000)⟩, ⟨157, true, (71223/500000)⟩, ⟨127, true, (48543/500000)⟩, ⟨17, true, (2457/25000)⟩, ⟨156, true, (14263/100000)⟩, ⟨239, true, (242969/1000000)⟩, ⟨123, true, (229131/1000000)⟩, ⟨59, true, (31449/100000)⟩, ⟨39, true, (114059/250000)⟩, ⟨29, true, (9633/31250)⟩, ⟨135, true, (701957/1000000)⟩, ⟨36, true, (67491/200000)⟩, ⟨27, true, (7641/62500)⟩, ⟨37, true, (101167/500000)⟩, ⟨357, true, (380109/1000000)⟩, ⟨67, true, (27559/250000)⟩, ⟨579, true, (12849/100000)⟩, ⟨235, true, (40443/100000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15, 16, 17, 18, 19, 20, 25, 27, 28, 33, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [55, 32, 10, 47, 11, 41, 26], ⟨56, true, (54367/500000)⟩⟩, ⟨.polynomial 39, [56, 19, 8, 53, 12, 17, 29], ⟨257, true, (92409/500000)⟩⟩, ⟨.polynomial 40, [21, 32, 14, 48, 10, 20, 27], ⟨379, true, (10123/62500)⟩⟩, ⟨.polynomial 45, [16, 2, 44], ⟨35, true, (539189/1000000)⟩⟩, ⟨.polynomial 16, [6, 3, 42], ⟨45, true, (21689/62500)⟩⟩, ⟨.polynomial 17, [6, 10, 40], ⟨14, true, (384979/1000000)⟩⟩, ⟨.polynomial 18, [58, 11, 9], ⟨15, true, (166863/500000)⟩⟩, ⟨.polynomial 19, [7, 54, 48], ⟨235, true, (404911/1000000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (404911/1000000)⟩, ⟨15, true, (166863/500000)⟩, ⟨14, true, (384979/1000000)⟩, ⟨45, true, (21689/62500)⟩, ⟨35, true, (539189/1000000)⟩, ⟨379, true, (10123/62500)⟩, ⟨257, true, (92409/500000)⟩, ⟨56, true, (54367/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [6, 12, 11], ⟨125, true, (8487/20000)⟩⟩, ⟨.polynomial 22, [47, 45, 15], ⟨145, true, (32863/100000)⟩⟩, ⟨.polynomial 23, [3], ⟨13, true, (166863/500000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (67137/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [32, 43, 29, 17, 21, 45, 44], ⟨579, true, (64307/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [40, 54, 60, 13, 27, 28, 65], ⟨67, true, (110573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 55, 61, 14, 5, 26], ⟨156, true, (71411/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [39, 45, 61, 19, 7, 27, 55], ⟨357, true, (47531/125000)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (47531/125000)⟩, ⟨156, true, (71411/500000)⟩, ⟨67, true, (110573/1000000)⟩, ⟨579, true, (64307/500000)⟩, ⟨134, false, (67137/100000)⟩, ⟨13, true, (166863/500000)⟩, ⟨145, true, (32863/100000)⟩, ⟨125, true, (8487/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [40, 46, 62, 20, 63, 1, 48], ⟨567, true, (10219/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [5, 52, 56, 60, 6, 11], ⟨17, true, (24889/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [6, 53, 57, 61, 26, 66], ⟨127, true, (3891/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 54, 58, 62, 31, 9], ⟨157, true, (142759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [43, 0, 59, 4, 16, 9], ⟨37, true, (51097/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [43, 51, 18, 60, 76, 75, 32], ⟨27, true, (1529/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [43, 7, 58, 60, 75, 18, 11], ⟨36, true, (3383/10000)⟩⟩, ⟨.polynomial 26, [6, 54], ⟨135, true, (17551/25000)⟩⟩]
def state19 : List Endpoint := [⟨135, true, (17551/25000)⟩, ⟨36, true, (3383/10000)⟩, ⟨27, true, (1529/12500)⟩, ⟨37, true, (51097/250000)⟩, ⟨157, true, (142759/1000000)⟩, ⟨127, true, (3891/40000)⟩, ⟨17, true, (24889/250000)⟩, ⟨567, true, (10219/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [2, 74, 70], ⟨29, true, (1927/6250)⟩⟩, ⟨.polynomial 46, [2, 24, 66], ⟨35, true, (270017/500000)⟩⟩, ⟨.polynomial 28, [5, 76, 23], ⟨39, true, (114839/250000)⟩⟩, ⟨.polynomial 41, [28, 9, 62], ⟨14, true, (77251/200000)⟩⟩, ⟨.polynomial 29, [80, 78, 15], ⟨59, true, (157307/500000)⟩⟩, ⟨.polynomial 30, [11, 15, 60], ⟨16, true, (303129/1000000)⟩⟩, ⟨.polynomial 31, [28, 11, 10], ⟨125, true, (106213/250000)⟩⟩, ⟨.polynomial 33, [69, 67, 16], ⟨145, true, (164411/500000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (164411/500000)⟩, ⟨125, true, (106213/250000)⟩, ⟨16, true, (303129/1000000)⟩, ⟨59, true, (157307/500000)⟩, ⟨14, true, (77251/200000)⟩, ⟨39, true, (114839/250000)⟩, ⟨35, true, (270017/500000)⟩, ⟨29, true, (1927/6250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨145, true, (164411/500000)⟩, ⟨125, true, (106213/250000)⟩, ⟨16, true, (303129/1000000)⟩, ⟨59, true, (157307/500000)⟩, ⟨14, true, (77251/200000)⟩, ⟨39, true, (114839/250000)⟩, ⟨35, true, (270017/500000)⟩, ⟨29, true, (1927/6250)⟩, ⟨135, true, (17551/25000)⟩, ⟨36, true, (3383/10000)⟩, ⟨27, true, (1529/12500)⟩, ⟨567, true, (10219/100000)⟩, ⟨357, true, (47531/125000)⟩, ⟨67, true, (110573/1000000)⟩, ⟨579, true, (64307/500000)⟩, ⟨134, false, (67137/100000)⟩, ⟨13, true, (166863/500000)⟩, ⟨235, true, (404911/1000000)⟩, ⟨45, true, (21689/62500)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 18, 19, 20, 21, 24, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [37, 33, 11], ⟨457, true, (28819/100000)⟩⟩, ⟨.polynomial 4, [55, 9, 17, 18, 29], ⟨123, true, (115687/500000)⟩⟩, ⟨.polynomial 44, [56, 41, 7, 19, 30], ⟨239, true, (244681/1000000)⟩⟩, ⟨.polynomial 47, [9, 41, 19, 15, 25], ⟨37, true, (204479/1000000)⟩⟩, ⟨.polynomial 6, [5, 44, 50, 12, 30], ⟨156, true, (8931/62500)⟩⟩, ⟨.polynomial 42, [21, 39, 9, 43, 20], ⟨17, true, (99733/1000000)⟩⟩, ⟨.polynomial 43, [4, 40, 53, 44, 21], ⟨127, true, (48793/500000)⟩⟩, ⟨.polynomial 35, [15, 41, 45, 7, 22], ⟨157, true, (142797/1000000)⟩⟩]
def state21 : List Endpoint := [⟨157, true, (142797/1000000)⟩, ⟨127, true, (48793/500000)⟩, ⟨17, true, (99733/1000000)⟩, ⟨156, true, (8931/62500)⟩, ⟨37, true, (204479/1000000)⟩, ⟨239, true, (244681/1000000)⟩, ⟨123, true, (115687/500000)⟩, ⟨457, true, (28819/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [12, 48, 43, 14, 10, 52, 30], ⟨46, true, (146269/1000000)⟩⟩, ⟨.polynomial 37, [27, 47, 8, 25, 60, 52, 31], ⟨47, true, (3911/20000)⟩⟩, ⟨.polynomial 12, [27, 45, 50, 57, 56, 53, 30], ⟨236, true, (218991/1000000)⟩⟩, ⟨.polynomial 38, [65, 42, 16, 57, 18, 51, 36], ⟨56, true, (54569/500000)⟩⟩, ⟨.polynomial 39, [66, 26, 9, 63, 19, 24, 39], ⟨257, true, (46277/250000)⟩⟩, ⟨.polynomial 40, [30, 42, 21, 58, 11, 27, 37], ⟨379, true, (8121/50000)⟩⟩, ⟨.polynomial 45, [23, 2, 54], ⟨35, true, (270219/500000)⟩⟩, ⟨.polynomial 16, [6, 3, 52], ⟨45, true, (348407/1000000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (348407/1000000)⟩, ⟨35, true, (270219/500000)⟩, ⟨379, true, (8121/50000)⟩, ⟨257, true, (46277/250000)⟩, ⟨56, true, (54569/500000)⟩, ⟨236, true, (218991/1000000)⟩, ⟨47, true, (3911/20000)⟩, ⟨46, true, (146269/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [6, 10, 50], ⟨14, true, (388283/1000000)⟩⟩, ⟨.polynomial 18, [68, 11, 9], ⟨15, true, (33553/100000)⟩⟩, ⟨.polynomial 19, [7, 64, 58], ⟨235, true, (404991/1000000)⟩⟩, ⟨.polynomial 20, [6, 12, 11], ⟨125, true, (425491/1000000)⟩⟩, ⟨.polynomial 22, [57, 55, 15], ⟨145, true, (5139/15625)⟩⟩, ⟨.polynomial 23, [3], ⟨13, true, (33553/100000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (10486/15625)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [42, 53, 36, 17, 26, 55, 54], ⟨579, true, (64317/500000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (64317/500000)⟩, ⟨134, false, (10486/15625)⟩, ⟨13, true, (33553/100000)⟩, ⟨145, true, (5139/15625)⟩, ⟨125, true, (425491/1000000)⟩, ⟨235, true, (404991/1000000)⟩, ⟨15, true, (33553/100000)⟩, ⟨14, true, (388283/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 64, 70, 13, 34, 20, 75], ⟨67, true, (55427/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [51, 65, 71, 14, 5, 33], ⟨156, true, (142977/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [49, 55, 71, 19, 7, 34, 65], ⟨357, true, (190139/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [50, 56, 72, 20, 73, 1, 58], ⟨567, true, (102219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [5, 62, 66, 70, 6, 11], ⟨17, true, (6269/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [6, 63, 67, 71, 27, 76], ⟨127, true, (781/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 64, 68, 72, 38, 9], ⟨157, true, (8929/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [53, 0, 69, 4, 16, 9], ⟨37, true, (8213/40000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (8213/40000)⟩, ⟨157, true, (8929/62500)⟩, ⟨127, true, (781/8000)⟩, ⟨17, true, (6269/62500)⟩, ⟨567, true, (102219/1000000)⟩, ⟨357, true, (190139/500000)⟩, ⟨156, true, (142977/1000000)⟩, ⟨67, true, (55427/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨37, true, (8213/40000)⟩, ⟨157, true, (8929/62500)⟩, ⟨127, true, (781/8000)⟩, ⟨17, true, (6269/62500)⟩, ⟨567, true, (102219/1000000)⟩, ⟨357, true, (190139/500000)⟩, ⟨156, true, (142977/1000000)⟩, ⟨67, true, (55427/500000)⟩, ⟨579, true, (64317/500000)⟩, ⟨134, false, (10486/15625)⟩, ⟨13, true, (33553/100000)⟩, ⟨235, true, (404991/1000000)⟩, ⟨45, true, (348407/1000000)⟩, ⟨35, true, (270219/500000)⟩, ⟨379, true, (8121/50000)⟩, ⟨257, true, (46277/250000)⟩, ⟨56, true, (54569/500000)⟩, ⟨47, true, (3911/20000)⟩, ⟨29, true, (1927/6250)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 19, 20, 22, 39, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [21, 29, 14, 38, 54, 53, 18], ⟨27, true, (122329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [21, 7, 36, 38, 53, 14, 11], ⟨36, true, (338807/1000000)⟩⟩, ⟨.polynomial 26, [6, 32], ⟨135, true, (702069/1000000)⟩⟩, ⟨.polynomial 27, [2, 52, 48], ⟨29, true, (308329/1000000)⟩⟩, ⟨.polynomial 46, [2, 20, 44], ⟨35, true, (108189/200000)⟩⟩, ⟨.polynomial 28, [5, 54, 19], ⟨39, true, (92149/200000)⟩⟩, ⟨.polynomial 41, [23, 9, 40], ⟨14, true, (194427/500000)⟩⟩, ⟨.polynomial 29, [58, 56, 15], ⟨59, true, (157317/500000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (157317/500000)⟩, ⟨14, true, (194427/500000)⟩, ⟨39, true, (92149/200000)⟩, ⟨35, true, (108189/200000)⟩, ⟨29, true, (308329/1000000)⟩, ⟨135, true, (702069/1000000)⟩, ⟨36, true, (338807/1000000)⟩, ⟨27, true, (122329/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [11, 15, 38], ⟨16, true, (152079/500000)⟩⟩, ⟨.polynomial 31, [24, 11, 10], ⟨125, true, (425597/1000000)⟩⟩, ⟨.polynomial 33, [47, 45, 16], ⟨145, true, (328977/1000000)⟩⟩, ⟨.polynomial 34, [48, 44, 15], ⟨457, true, (288219/1000000)⟩⟩, ⟨.polynomial 4, [66, 9, 22, 23, 40], ⟨123, true, (58063/250000)⟩⟩, ⟨.polynomial 44, [67, 52, 7, 24, 41], ⟨239, true, (245373/1000000)⟩⟩, ⟨.polynomial 47, [9, 52, 24, 19, 36], ⟨37, true, (10269/50000)⟩⟩, ⟨.polynomial 6, [5, 55, 61, 12, 41], ⟨156, true, (71497/500000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (71497/500000)⟩, ⟨37, true, (10269/50000)⟩, ⟨239, true, (245373/1000000)⟩, ⟨123, true, (58063/250000)⟩, ⟨457, true, (288219/1000000)⟩, ⟨145, true, (328977/1000000)⟩, ⟨125, true, (425597/1000000)⟩, ⟨16, true, (152079/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [26, 50, 9, 54, 25], ⟨17, true, (100383/1000000)⟩⟩, ⟨.polynomial 43, [4, 51, 64, 55, 26], ⟨127, true, (97747/1000000)⟩⟩, ⟨.polynomial 35, [15, 52, 56, 7, 27], ⟨157, true, (142879/1000000)⟩⟩, ⟨.polynomial 11, [12, 59, 54, 14, 10, 63, 41], ⟨46, true, (29361/200000)⟩⟩, ⟨.polynomial 37, [32, 58, 8, 30, 71, 63, 42], ⟨47, true, (19631/100000)⟩⟩, ⟨.polynomial 12, [32, 56, 61, 68, 67, 64, 41], ⟨236, true, (43801/200000)⟩⟩, ⟨.polynomial 38, [76, 53, 16, 68, 18, 62, 47], ⟨56, true, (21863/200000)⟩⟩, ⟨.polynomial 39, [77, 31, 9, 74, 19, 28, 50], ⟨257, true, (46301/250000)⟩⟩]
def state27 : List Endpoint := [⟨257, true, (46301/250000)⟩, ⟨56, true, (21863/200000)⟩, ⟨236, true, (43801/200000)⟩, ⟨47, true, (19631/100000)⟩, ⟨46, true, (29361/200000)⟩, ⟨157, true, (142879/1000000)⟩, ⟨127, true, (97747/1000000)⟩, ⟨17, true, (100383/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [35, 53, 21, 69, 11, 32, 48], ⟨379, true, (162577/1000000)⟩⟩, ⟨.polynomial 45, [23, 2, 65], ⟨35, true, (270561/500000)⟩⟩, ⟨.polynomial 16, [6, 3, 63], ⟨45, true, (1091/3125)⟩⟩, ⟨.polynomial 17, [6, 10, 61], ⟨14, true, (389693/1000000)⟩⟩, ⟨.polynomial 18, [79, 11, 9], ⟨15, true, (168131/500000)⟩⟩, ⟨.polynomial 19, [7, 75, 69], ⟨235, true, (81001/200000)⟩⟩, ⟨.polynomial 20, [6, 12, 11], ⟨125, true, (42583/100000)⟩⟩, ⟨.polynomial 22, [68, 66, 15], ⟨145, true, (164497/500000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (164497/500000)⟩, ⟨125, true, (42583/100000)⟩, ⟨235, true, (81001/200000)⟩, ⟨15, true, (168131/500000)⟩, ⟨14, true, (389693/1000000)⟩, ⟨45, true, (1091/3125)⟩, ⟨35, true, (270561/500000)⟩, ⟨379, true, (162577/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [3], ⟨13, true, (168131/500000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (335503/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [53, 64, 41, 17, 26, 66, 65], ⟨579, true, (128637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [61, 75, 81, 13, 34, 20, 86], ⟨67, true, (110969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [62, 76, 82, 14, 5, 33], ⟨156, true, (143023/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [60, 66, 82, 19, 7, 34, 76], ⟨357, true, (190143/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [61, 67, 83, 20, 84, 1, 69], ⟨567, true, (102227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [5, 73, 77, 81, 6, 11], ⟨17, true, (20123/200000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (20123/200000)⟩, ⟨567, true, (102227/1000000)⟩, ⟨357, true, (190143/500000)⟩, ⟨156, true, (143023/1000000)⟩, ⟨67, true, (110969/1000000)⟩, ⟨579, true, (128637/1000000)⟩, ⟨134, false, (335503/500000)⟩, ⟨13, true, (168131/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨17, true, (20123/200000)⟩, ⟨567, true, (102227/1000000)⟩, ⟨357, true, (190143/500000)⟩, ⟨156, true, (143023/1000000)⟩, ⟨67, true, (110969/1000000)⟩, ⟨579, true, (128637/1000000)⟩, ⟨134, false, (335503/500000)⟩, ⟨13, true, (168131/500000)⟩, ⟨145, true, (164497/500000)⟩, ⟨235, true, (81001/200000)⟩, ⟨45, true, (1091/3125)⟩, ⟨35, true, (270561/500000)⟩, ⟨379, true, (162577/1000000)⟩, ⟨257, true, (46301/250000)⟩, ⟨56, true, (21863/200000)⟩, ⟨47, true, (19631/100000)⟩, ⟨123, true, (58063/250000)⟩, ⟨29, true, (308329/1000000)⟩, ⟨135, true, (702069/1000000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨139, false, (85344470923/125000000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 17, 19, 27, 36, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [6, 34, 38, 42, 16, 47], ⟨127, true, (97761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 35, 39, 43, 19, 9], ⟨157, true, (142903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [24, 0, 40, 4, 13, 9], ⟨37, true, (205723/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [24, 32, 15, 41, 57, 56, 20], ⟨27, true, (12233/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [24, 7, 39, 41, 56, 15, 11], ⟨36, true, (169521/500000)⟩⟩, ⟨.polynomial 26, [6, 35], ⟨135, true, (702077/1000000)⟩⟩, ⟨.polynomial 27, [2, 55, 51], ⟨29, true, (30833/100000)⟩⟩, ⟨.polynomial 46, [2, 21, 47], ⟨35, true, (541357/1000000)⟩⟩]
def state30 : List Endpoint := [⟨35, true, (541357/1000000)⟩, ⟨29, true, (30833/100000)⟩, ⟨135, true, (702077/1000000)⟩, ⟨36, true, (169521/500000)⟩, ⟨27, true, (12233/100000)⟩, ⟨37, true, (205723/1000000)⟩, ⟨157, true, (142903/1000000)⟩, ⟨127, true, (97761/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [5, 57, 20], ⟨39, true, (4613/10000)⟩⟩, ⟨.polynomial 41, [24, 9, 43], ⟨14, true, (15597/40000)⟩⟩, ⟨.polynomial 29, [61, 59, 15], ⟨59, true, (314637/1000000)⟩⟩, ⟨.polynomial 30, [11, 15, 41], ⟨16, true, (38073/125000)⟩⟩, ⟨.polynomial 31, [25, 11, 10], ⟨125, true, (106467/250000)⟩⟩, ⟨.polynomial 33, [50, 48, 16], ⟨145, true, (329023/1000000)⟩⟩, ⟨.polynomial 34, [51, 47, 15], ⟨457, true, (288227/1000000)⟩⟩, ⟨.polynomial 4, [69, 9, 22, 24, 43], ⟨123, true, (1163/5000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (1163/5000)⟩, ⟨457, true, (288227/1000000)⟩, ⟨145, true, (329023/1000000)⟩, ⟨125, true, (106467/250000)⟩, ⟨16, true, (38073/125000)⟩, ⟨59, true, (314637/1000000)⟩, ⟨14, true, (15597/40000)⟩, ⟨39, true, (4613/10000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 44, [70, 55, 7, 25, 44], ⟨239, true, (245639/1000000)⟩⟩, ⟨.polynomial 47, [9, 55, 24, 19, 39], ⟨37, true, (205749/1000000)⟩⟩, ⟨.polynomial 6, [5, 58, 64, 12, 44], ⟨156, true, (143029/1000000)⟩⟩, ⟨.polynomial 42, [26, 53, 9, 57, 25], ⟨17, true, (100647/1000000)⟩⟩, ⟨.polynomial 43, [4, 54, 67, 58, 26], ⟨127, true, (97809/1000000)⟩⟩, ⟨.polynomial 35, [15, 55, 59, 7, 27], ⟨157, true, (35727/250000)⟩⟩, ⟨.polynomial 11, [12, 62, 57, 14, 10, 66, 44], ⟨46, true, (14703/100000)⟩⟩, ⟨.polynomial 37, [33, 61, 8, 30, 74, 66, 45], ⟨47, true, (196633/1000000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (196633/1000000)⟩, ⟨46, true, (14703/100000)⟩, ⟨157, true, (35727/250000)⟩, ⟨127, true, (97809/1000000)⟩, ⟨17, true, (100647/1000000)⟩, ⟨156, true, (143029/1000000)⟩, ⟨37, true, (205749/1000000)⟩, ⟨239, true, (245639/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 12, [33, 59, 64, 71, 70, 67, 44], ⟨236, true, (219007/1000000)⟩⟩, ⟨.polynomial 38, [79, 56, 16, 71, 18, 65, 50], ⟨56, true, (54693/500000)⟩⟩, ⟨.polynomial 39, [80, 31, 9, 77, 19, 28, 53], ⟨257, true, (92619/500000)⟩⟩, ⟨.polynomial 40, [36, 56, 21, 72, 11, 32, 51], ⟨379, true, (32527/200000)⟩⟩, ⟨.polynomial 45, [23, 2, 68], ⟨35, true, (135357/250000)⟩⟩, ⟨.polynomial 16, [6, 3, 66], ⟨45, true, (43677/125000)⟩⟩, ⟨.polynomial 17, [6, 10, 64], ⟨14, true, (9757/25000)⟩⟩, ⟨.polynomial 18, [82, 11, 9], ⟨15, true, (67311/200000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (67311/200000)⟩, ⟨14, true, (9757/25000)⟩, ⟨45, true, (43677/125000)⟩, ⟨35, true, (135357/250000)⟩, ⟨379, true, (32527/200000)⟩, ⟨257, true, (92619/500000)⟩, ⟨56, true, (54693/500000)⟩, ⟨236, true, (219007/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨15, true, (67311/200000)⟩, ⟨14, true, (9757/25000)⟩, ⟨45, true, (43677/125000)⟩, ⟨35, true, (135357/250000)⟩, ⟨379, true, (32527/200000)⟩, ⟨257, true, (92619/500000)⟩, ⟨56, true, (54693/500000)⟩, ⟨236, true, (219007/1000000)⟩, ⟨47, true, (196633/1000000)⟩, ⟨157, true, (35727/250000)⟩, ⟨127, true, (97809/1000000)⟩, ⟨17, true, (100647/1000000)⟩, ⟨156, true, (143029/1000000)⟩, ⟨37, true, (205749/1000000)⟩, ⟨123, true, (1163/5000)⟩, ⟨59, true, (314637/1000000)⟩, ⟨29, true, (30833/100000)⟩, ⟨135, true, (702077/1000000)⟩, ⟨27, true, (12233/100000)⟩, ⟨67, true, (110969/1000000)⟩, ⟨16, false, (578371/1000000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 21, 25, 26, 28, 36, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 19, [7, 46, 40], ⟨235, true, (405007/1000000)⟩⟩, ⟨.polynomial 20, [6, 11, 10], ⟨125, true, (85191/200000)⟩⟩, ⟨.polynomial 22, [39, 37, 14], ⟨145, true, (329029/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨13, true, (67311/200000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (670971/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [25, 35, 24, 16, 20, 37, 36], ⟨579, true, (64319/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [32, 46, 52, 13, 24, 19, 57], ⟨67, true, (13877/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [33, 47, 53, 14, 5, 24], ⟨156, true, (447/3125)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (447/3125)⟩, ⟨67, true, (13877/125000)⟩, ⟨579, true, (64319/500000)⟩, ⟨134, false, (670971/1000000)⟩, ⟨13, true, (67311/200000)⟩, ⟨145, true, (329029/1000000)⟩, ⟨125, true, (85191/200000)⟩, ⟨235, true, (405007/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [31, 37, 53, 18, 7, 25, 47], ⟨357, true, (380287/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [32, 38, 54, 19, 55, 1, 40], ⟨567, true, (10223/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [5, 44, 48, 52, 6, 11], ⟨17, true, (100743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [6, 45, 49, 53, 25, 58], ⟨127, true, (48907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 46, 50, 54, 29, 9], ⟨157, true, (35729/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [35, 0, 51, 4, 16, 9], ⟨37, true, (41177/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [35, 6, 49, 51, 66, 17, 10], ⟨36, true, (169571/500000)⟩⟩, ⟨.polynomial 26, [5, 45], ⟨135, true, (2194/3125)⟩⟩]
def state35 : List Endpoint := [⟨135, true, (2194/3125)⟩, ⟨36, true, (169571/500000)⟩, ⟨37, true, (41177/200000)⟩, ⟨157, true, (35729/250000)⟩, ⟨127, true, (48907/500000)⟩, ⟨17, true, (100743/1000000)⟩, ⟨567, true, (10223/100000)⟩, ⟨357, true, (380287/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [1, 22, 56], ⟨35, true, (67691/125000)⟩⟩, ⟨.polynomial 28, [3, 66, 21], ⟨39, true, (5769/12500)⟩⟩, ⟨.polynomial 41, [26, 7, 52], ⟨14, true, (48797/125000)⟩⟩, ⟨.polynomial 29, [70, 68, 13], ⟨59, true, (157319/500000)⟩⟩, ⟨.polynomial 30, [9, 13, 50], ⟨16, true, (304759/1000000)⟩⟩, ⟨.polynomial 31, [26, 9, 8], ⟨125, true, (26623/62500)⟩⟩, ⟨.polynomial 33, [59, 57, 14], ⟨145, true, (4113/12500)⟩⟩, ⟨.polynomial 34, [60, 56, 13], ⟨457, true, (28823/100000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (28823/100000)⟩, ⟨145, true, (4113/12500)⟩, ⟨125, true, (26623/62500)⟩, ⟨16, true, (304759/1000000)⟩, ⟨59, true, (157319/500000)⟩, ⟨14, true, (48797/125000)⟩, ⟨39, true, (5769/12500)⟩, ⟨35, true, (67691/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [77, 8, 20, 23, 52], ⟨123, true, (116369/500000)⟩⟩, ⟨.polynomial 44, [78, 64, 7, 24, 53], ⟨239, true, (245743/1000000)⟩⟩, ⟨.polynomial 47, [9, 64, 22, 17, 48], ⟨37, true, (25737/125000)⟩⟩, ⟨.polynomial 6, [5, 67, 73, 11, 53], ⟨156, true, (71521/500000)⟩⟩, ⟨.polynomial 42, [24, 62, 9, 66, 23], ⟨17, true, (25189/250000)⟩⟩, ⟨.polynomial 43, [4, 63, 76, 67, 24], ⟨127, true, (97833/1000000)⟩⟩, ⟨.polynomial 35, [14, 64, 68, 7, 25], ⟨157, true, (71459/500000)⟩⟩, ⟨.polynomial 11, [12, 71, 66, 14, 10, 75, 53], ⟨46, true, (36781/250000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (36781/250000)⟩, ⟨157, true, (71459/500000)⟩, ⟨127, true, (97833/1000000)⟩, ⟨17, true, (25189/250000)⟩, ⟨156, true, (71521/500000)⟩, ⟨37, true, (25737/125000)⟩, ⟨239, true, (245743/1000000)⟩, ⟨123, true, (116369/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨46, true, (36781/250000)⟩, ⟨157, true, (71459/500000)⟩, ⟨127, true, (97833/1000000)⟩, ⟨17, true, (25189/250000)⟩, ⟨156, true, (71521/500000)⟩, ⟨37, true, (25737/125000)⟩, ⟨239, true, (245743/1000000)⟩, ⟨123, true, (116369/500000)⟩, ⟨457, true, (28823/100000)⟩, ⟨59, true, (157319/500000)⟩, ⟨39, true, (5769/12500)⟩, ⟨135, true, (2194/3125)⟩, ⟨36, true, (169571/500000)⟩, ⟨357, true, (380287/1000000)⟩, ⟨579, true, (64319/500000)⟩, ⟨13, true, (67311/200000)⟩, ⟨235, true, (405007/1000000)⟩, ⟨45, true, (43677/125000)⟩, ⟨236, true, (219007/1000000)⟩, ⟨29, true, (30833/100000)⟩, ⟨27, true, (12233/100000)⟩, ⟨145, false, (3498803903/6250000000)⟩, ⟨135, false, (86621/100000)⟩, ⟨129, false, (126038679563/250000000000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (144729444877/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 16, 17, 23, 26, 28, 31, 34, 39, 48, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [17, 38, 8, 15, 51, 43, 22], ⟨47, true, (196763/1000000)⟩⟩, ⟨.polynomial 38, [54, 32, 11, 47, 20, 41, 26], ⟨56, true, (54707/500000)⟩⟩, ⟨.polynomial 39, [55, 16, 8, 53, 21, 15, 29], ⟨257, true, (741/4000)⟩⟩, ⟨.polynomial 40, [19, 32, 14, 48, 10, 17, 27], ⟨379, true, (162657/1000000)⟩⟩, ⟨.polynomial 45, [16, 2, 44], ⟨35, true, (135389/250000)⟩⟩, ⟨.polynomial 16, [5, 3, 42], ⟨45, true, (174769/500000)⟩⟩, ⟨.polynomial 17, [5, 9, 40], ⟨14, true, (390519/1000000)⟩⟩, ⟨.polynomial 18, [58, 10, 8], ⟨15, true, (168337/500000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (168337/500000)⟩, ⟨14, true, (390519/1000000)⟩, ⟨45, true, (174769/500000)⟩, ⟨35, true, (135389/250000)⟩, ⟨379, true, (162657/1000000)⟩, ⟨257, true, (741/4000)⟩, ⟨56, true, (54707/500000)⟩, ⟨47, true, (196763/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 20, [5, 10, 9], ⟨125, true, (426001/1000000)⟩⟩, ⟨.polynomial 22, [46, 44, 13], ⟨145, true, (164521/500000)⟩⟩, ⟨.polynomial 23, [2], ⟨13, true, (168337/500000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (335479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [38, 52, 58, 30, 32, 17, 63], ⟨67, true, (22207/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [39, 53, 59, 31, 4, 24], ⟨156, true, (143047/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [37, 43, 59, 16, 30, 25, 53], ⟨357, true, (5942/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [38, 44, 60, 17, 61, 1, 46], ⟨567, true, (12779/125000)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (12779/125000)⟩, ⟨357, true, (5942/15625)⟩, ⟨156, true, (143047/1000000)⟩, ⟨67, true, (22207/200000)⟩, ⟨134, false, (335479/500000)⟩, ⟨13, true, (168337/500000)⟩, ⟨145, true, (164521/500000)⟩, ⟨125, true, (426001/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [4, 50, 54, 58, 5, 9], ⟨17, true, (50397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 51, 55, 59, 28, 7], ⟨157, true, (142921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [40, 0, 56, 3, 13, 7], ⟨37, true, (3218/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [40, 5, 54, 56, 71, 14, 8], ⟨36, true, (339183/1000000)⟩⟩, ⟨.polynomial 26, [4, 50], ⟨135, true, (351041/500000)⟩⟩, ⟨.polynomial 46, [1, 19, 61], ⟨35, true, (541597/1000000)⟩⟩, ⟨.polynomial 28, [3, 71, 18], ⟨39, true, (461609/1000000)⟩⟩, ⟨.polynomial 41, [22, 6, 57], ⟨14, true, (390557/1000000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (390557/1000000)⟩, ⟨39, true, (461609/1000000)⟩, ⟨35, true, (541597/1000000)⟩, ⟨135, true, (351041/500000)⟩, ⟨36, true, (339183/1000000)⟩, ⟨37, true, (3218/15625)⟩, ⟨157, true, (142921/1000000)⟩, ⟨17, true, (50397/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 30, [7, 11, 54], ⟨16, true, (304829/1000000)⟩⟩, ⟨.polynomial 33, [62, 60, 11], ⟨145, true, (329047/1000000)⟩⟩, ⟨.polynomial 34, [63, 59, 10], ⟨457, true, (36029/125000)⟩⟩, ⟨.polynomial 4, [80, 6, 16, 43, 55], ⟨123, true, (116397/500000)⟩⟩, ⟨.polynomial 44, [81, 67, 5, 44, 56], ⟨239, true, (49157/200000)⟩⟩, ⟨.polynomial 47, [7, 67, 18, 14, 51], ⟨37, true, (51489/250000)⟩⟩, ⟨.polynomial 42, [19, 64, 6, 68, 18], ⟨17, true, (100799/1000000)⟩⟩, ⟨.polynomial 43, [3, 65, 78, 69, 19], ⟨127, true, (97843/1000000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (97843/1000000)⟩, ⟨17, true, (100799/1000000)⟩, ⟨37, true, (51489/250000)⟩, ⟨239, true, (49157/200000)⟩, ⟨123, true, (116397/500000)⟩, ⟨457, true, (36029/125000)⟩, ⟨145, true, (329047/1000000)⟩, ⟨16, true, (304829/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, true, (97843/1000000)⟩, ⟨17, true, (100799/1000000)⟩, ⟨37, true, (51489/250000)⟩, ⟨239, true, (49157/200000)⟩, ⟨457, true, (36029/125000)⟩, ⟨145, true, (329047/1000000)⟩, ⟨16, true, (304829/1000000)⟩, ⟨14, true, (390557/1000000)⟩, ⟨39, true, (461609/1000000)⟩, ⟨35, true, (541597/1000000)⟩, ⟨135, true, (351041/500000)⟩, ⟨357, true, (5942/15625)⟩, ⟨134, false, (335479/500000)⟩, ⟨13, true, (168337/500000)⟩, ⟨45, true, (174769/500000)⟩, ⟨59, true, (157319/500000)⟩, ⟨579, true, (64319/500000)⟩, ⟨235, true, (405007/1000000)⟩, ⟨236, true, (219007/1000000)⟩, ⟨29, true, (30833/100000)⟩, ⟨27, true, (12233/100000)⟩, ⟨135, false, (86621/100000)⟩, ⟨125, false, (817040595131/1000000000000)⟩, ⟨239, false, (366703/500000)⟩, ⟨235, false, (366703/500000)⟩, ⟨39, false, (820896243653/1000000000000)⟩, ⟨35, false, (86621/100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨134, true, (2751196097/6250000000)⟩, ⟨345, true, (13379/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29569204067/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 17, 20, 21, 26, 41, 46, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 35, [10, 31, 35, 5, 12], ⟨157, true, (71461/500000)⟩⟩, ⟨.polynomial 11, [8, 37, 33, 10, 7, 41, 22], ⟨46, true, (73581/500000)⟩⟩, ⟨.polynomial 37, [16, 37, 6, 15, 48, 41, 23], ⟨47, true, (196817/1000000)⟩⟩, ⟨.polynomial 38, [50, 32, 11, 45, 22, 39, 26], ⟨56, true, (4377/40000)⟩⟩, ⟨.polynomial 39, [51, 20, 7, 50, 23, 15, 29], ⟨257, true, (37051/200000)⟩⟩, ⟨.polynomial 16, [3, 1, 39], ⟨45, true, (349587/1000000)⟩⟩, ⟨.polynomial 17, [3, 7, 37], ⟨14, true, (48827/125000)⟩⟩, ⟨.polynomial 18, [53, 8, 6], ⟨15, true, (336721/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (336721/1000000)⟩, ⟨14, true, (48827/125000)⟩, ⟨45, true, (349587/1000000)⟩, ⟨257, true, (37051/200000)⟩, ⟨56, true, (4377/40000)⟩, ⟨47, true, (196817/1000000)⟩, ⟨46, true, (73581/500000)⟩, ⟨157, true, (71461/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [3, 8, 7], ⟨125, true, (21301/50000)⟩⟩, ⟨.polynomial 23, [1], ⟨13, true, (336721/1000000)⟩⟩, ⟨.polynomial 24, [15], ⟨134, false, (670953/1000000)⟩⟩, ⟨.polynomial 48, [21], ⟨345, false, (148959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [36, 48, 54, 30, 32, 14, 58], ⟨67, true, (55521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [37, 49, 55, 31, 4, 23], ⟨156, true, (143049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [3, 45, 49, 52, 4, 7], ⟨17, true, (20163/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [4, 46, 50, 53, 25, 20], ⟨157, true, (142923/1000000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (142923/1000000)⟩, ⟨17, true, (20163/200000)⟩, ⟨156, true, (143049/1000000)⟩, ⟨67, true, (55521/500000)⟩, ⟨345, false, (148959/500000)⟩, ⟨134, false, (670953/1000000)⟩, ⟨13, true, (336721/1000000)⟩, ⟨125, true, (21301/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [13, 1, 47], ⟨14, true, (48829/125000)⟩⟩, ⟨.polynomial 33, [51, 49, 3], ⟨145, true, (329049/1000000)⟩⟩, ⟨.polynomial 4, [65, 28, 8, 35, 44], ⟨123, true, (14551/62500)⟩⟩, ⟨.polynomial 49, [58, 52, 56, 1, 7], ⟨148, true, (240131/1000000)⟩⟩, ⟨.polynomial 42, [10, 51, 3, 55, 9], ⟨17, true, (100817/1000000)⟩⟩, ⟨.polynomial 43, [2, 52, 64, 56, 10], ⟨127, true, (97847/1000000)⟩⟩, ⟨.polynomial 37, [16, 57, 26, 12, 68, 61, 43], ⟨47, true, (98419/500000)⟩⟩, ⟨.polynomial 40, [40, 50, 33, 64, 4, 39, 45], ⟨379, true, (16267/100000)⟩⟩]
def state44 : List Endpoint := [⟨379, true, (16267/100000)⟩, ⟨47, true, (98419/500000)⟩, ⟨127, true, (97847/1000000)⟩, ⟨17, true, (100817/1000000)⟩, ⟨148, true, (240131/1000000)⟩, ⟨123, true, (14551/62500)⟩, ⟨145, true, (329049/1000000)⟩, ⟨14, true, (48829/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨379, true, (16267/100000)⟩, ⟨47, true, (98419/500000)⟩, ⟨127, true, (97847/1000000)⟩, ⟨17, true, (100817/1000000)⟩, ⟨148, true, (240131/1000000)⟩, ⟨145, true, (329049/1000000)⟩, ⟨157, true, (142923/1000000)⟩, ⟨67, true, (55521/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨59, true, (157319/500000)⟩, ⟨235, true, (405007/1000000)⟩, ⟨236, true, (219007/1000000)⟩, ⟨29, true, (30833/100000)⟩, ⟨235, false, (366703/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (56088848989/250000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 8, 11, 34, 39, 41, 42, 43, 48, 51, 52, 54, 55, 56, 59, 60, 61, 62, 65, 66, 68, 69, 70, 71] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 17, [1, 3, 17], ⟨14, true, (78131/200000)⟩⟩, ⟨.polynomial 18, [28, 4, 7], ⟨15, true, (16837/50000)⟩⟩, ⟨.polynomial 50, [5, 9, 17], ⟨16, true, (304859/1000000)⟩⟩, ⟨.polynomial 51, [5, 26, 17], ⟨129, true, (283847/1000000)⟩⟩, ⟨.polynomial 52, [23, 4, 18], ⟨139, true, (34867/100000)⟩⟩, ⟨.polynomial 23, [3], ⟨13, true, (16837/50000)⟩⟩, ⟨.polynomial 24, [11], ⟨134, false, (670951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [20, 27, 31, 18, 3, 2, 23], ⟨169, true, (7481/50000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (7481/50000)⟩, ⟨134, false, (670951/1000000)⟩, ⟨13, true, (16837/50000)⟩, ⟨139, true, (34867/100000)⟩, ⟨129, true, (283847/1000000)⟩, ⟨16, true, (304859/1000000)⟩, ⟨15, true, (16837/50000)⟩, ⟨14, true, (78131/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [1, 25, 27, 30, 2, 7], ⟨17, true, (100823/1000000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (100823/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-30833/100000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-16837/50000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-78131/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-157319/500000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-405007/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((670951/1000000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-351041/500000),[])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((670951/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-7481/50000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-304859/1000000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-100823/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-98419/500000),[])]
def factor18 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor32 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-283847/1000000),[])]
def factor33 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-240131/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (30833/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((30833/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (16837/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((16837/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (78131/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((78131/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (157319/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((157319/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (405007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((405007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (670951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((670951/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (351041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((351041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (329049/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((329049/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (7481/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((7481/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (304859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((304859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (100823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((100823/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (98419/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((98419/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨129, true, (283847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((283847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (240131/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((240131/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((130269/1000000),(229089/500000)), ((145369/1000000),(7102/15625)), ((279187/500000),(858699/1000000)), ((17411/40000),(788437/1000000)), ((279187/500000),(858699/1000000)), ((526119/1000000),(872759/1000000)), ((232179/500000),(766503/1000000)), ((34199/62500),(220/251)), ((135571/1000000),(394449/1000000)), ((9369/25000),(753679/1000000)), ((746581/1000000),1), ((130269/1000000),(114141/200000)), ((127807/1000000),(15569/31250)), ((180203/250000),1)]

def box0 : Box := [((25361/200000),(28979/62500)), ((135283/1000000),(461203/1000000)), ((269247/500000),(86621/100000)), ((53621/125000),(821793/1000000)), ((269247/500000),(86621/100000)), ((25873/50000),(874689/1000000)), ((88793/200000),(774209/1000000)), ((268877/500000),(220/251)), ((65161/500000),(203517/500000)), ((181973/500000),(755813/1000000)), ((14389/20000),1), ((25447/200000),(31657/55000)), ((2487/20000),(505881/1000000)), ((701911/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(25361/200000)⟩, ⟨1,1,true,(135283/1000000)⟩, ⟨2,5,true,(103111/200000)⟩, ⟨3,5,true,(25873/50000)⟩, ⟨4,12,false,(505881/1000000)⟩, ⟨5,12,true,(2487/20000)⟩, ⟨6,11,true,(25447/200000)⟩, ⟨7,1,false,(461203/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((25361/200000),(28979/62500)), ((135283/1000000),(461203/1000000)), ((54029/100000),(433051/500000)), ((53621/125000),(796977/1000000)), ((54913/100000),(86621/100000)), ((25873/50000),(10933/12500)), ((88793/200000),(774209/1000000)), ((268877/500000),(220/251)), ((65161/500000),(203517/500000)), ((181973/500000),(755813/1000000)), ((90579/125000),1), ((25447/200000),(31657/55000)), ((2487/20000),(505881/1000000)), ((356987/500000),1)]
def cutGroup1 : List Cut := [⟨7,2,true,(54029/100000)⟩, ⟨8,2,false,(433051/500000)⟩, ⟨8,10,true,(90579/125000)⟩, ⟨9,3,false,(801551/1000000)⟩, ⟨10,4,true,(54913/100000)⟩, ⟨11,3,false,(796977/1000000)⟩, ⟨12,5,false,(10933/12500)⟩, ⟨13,13,true,(356987/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((25361/200000),(28979/62500)), ((135283/1000000),(461203/1000000)), ((54029/100000),(433051/500000)), ((53621/125000),(796977/1000000)), ((54913/100000),(86621/100000)), ((520573/1000000),(10933/12500)), ((452857/1000000),(773197/1000000)), ((542651/1000000),(220/251)), ((134819/1000000),(401957/1000000)), ((18219/50000),(755493/1000000)), ((90579/125000),1), ((25447/200000),(31657/55000)), ((2487/20000),(505881/1000000)), ((356987/500000),1)]
def cutGroup2 : List Cut := [⟨14,5,true,(520573/1000000)⟩, ⟨15,8,true,(134819/1000000)⟩, ⟨16,9,false,(755493/1000000)⟩, ⟨17,9,true,(18219/50000)⟩, ⟨18,7,true,(542651/1000000)⟩, ⟨19,6,true,(452857/1000000)⟩, ⟨20,8,false,(401957/1000000)⟩, ⟨21,6,false,(773197/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63627/500000),(28979/62500)), ((135283/1000000),(461203/1000000)), ((54913/100000),(861137/1000000)), ((53621/125000),(796977/1000000)), ((54913/100000),(861137/1000000)), ((520573/1000000),(873777/1000000)), ((452857/1000000),(773197/1000000)), ((542651/1000000),(220/251)), ((134819/1000000),(401957/1000000)), ((14803/40000),(755493/1000000)), ((90579/125000),1), ((63627/500000),(31657/55000)), ((2487/20000),(505881/1000000)), ((356987/500000),1)]
def cutGroup3 : List Cut := [⟨22,9,true,(14803/40000)⟩, ⟨23,2,true,(54913/100000)⟩, ⟨23,4,false,(433051/500000)⟩, ⟨24,0,true,(63627/500000)⟩, ⟨25,11,true,(63627/500000)⟩, ⟨26,2,false,(861137/1000000)⟩, ⟨27,4,false,(861137/1000000)⟩, ⟨28,5,false,(873777/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32031/250000),(460337/1000000)), ((139817/1000000),(461203/1000000)), ((54913/100000),(861137/1000000)), ((215099/500000),(796977/1000000)), ((54913/100000),(861137/1000000)), ((520573/1000000),(873777/1000000)), ((452857/1000000),(773197/1000000)), ((542651/1000000),(220/251)), ((134819/1000000),(401957/1000000)), ((14803/40000),(755493/1000000)), ((90579/125000),1), ((12893/100000),(31657/55000)), ((62361/500000),(500263/1000000)), ((356987/500000),1)]
def cutGroup4 : List Cut := [⟨29,12,true,(124577/1000000)⟩, ⟨30,3,true,(215099/500000)⟩, ⟨31,0,false,(460337/1000000)⟩, ⟨0,0,true,(32031/250000)⟩, ⟨1,1,true,(139817/1000000)⟩, ⟨4,12,false,(500263/1000000)⟩, ⟨5,12,true,(62361/500000)⟩, ⟨6,11,true,(12893/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32031/250000),(460337/1000000)), ((139817/1000000),(45613/100000)), ((54913/100000),(860789/1000000)), ((215099/500000),(791077/1000000)), ((555919/1000000),(861137/1000000)), ((520573/1000000),(873777/1000000)), ((452857/1000000),(773197/1000000)), ((542651/1000000),(220/251)), ((134819/1000000),(401957/1000000)), ((14803/40000),(755493/1000000)), ((738759/1000000),1), ((12893/100000),(287511/500000)), ((125181/1000000),(500263/1000000)), ((356987/500000),1)]
def cutGroup5 : List Cut := [⟨7,1,false,(45613/100000)⟩, ⟨32,12,true,(125181/1000000)⟩, ⟨8,2,false,(860789/1000000)⟩, ⟨8,10,true,(738759/1000000)⟩, ⟨9,3,false,(794421/1000000)⟩, ⟨10,4,true,(555919/1000000)⟩, ⟨33,11,false,(287511/500000)⟩, ⟨11,3,false,(791077/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((32031/250000),(460337/1000000)), ((139817/1000000),(45613/100000)), ((54913/100000),(860789/1000000)), ((215099/500000),(791077/1000000)), ((555919/1000000),(861137/1000000)), ((522407/1000000),(436817/500000)), ((229611/500000),(773197/1000000)), ((544111/1000000),(220/251)), ((3381/25000),(99111/250000)), ((14803/40000),(754841/1000000)), ((738759/1000000),1), ((12893/100000),(287511/500000)), ((125181/1000000),(500263/1000000)), ((143531/200000),1)]
def cutGroup6 : List Cut := [⟨12,5,false,(436817/500000)⟩, ⟨13,13,true,(143531/200000)⟩, ⟨14,5,true,(522407/1000000)⟩, ⟨15,8,true,(3381/25000)⟩, ⟨16,9,false,(754841/1000000)⟩, ⟨18,7,true,(544111/1000000)⟩, ⟨19,6,true,(229611/500000)⟩, ⟨20,8,false,(99111/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4031/31250),(460337/1000000)), ((139817/1000000),(45613/100000)), ((555919/1000000),(171907/200000)), ((215099/500000),(791077/1000000)), ((555919/1000000),(171907/200000)), ((522407/1000000),(436817/500000)), ((229611/500000),(153619/200000)), ((544111/1000000),(220/251)), ((3381/25000),(99111/250000)), ((373047/1000000),(754841/1000000)), ((738759/1000000),1), ((4031/31250),(287511/500000)), ((125181/1000000),(500263/1000000)), ((143531/200000),1)]
def cutGroup7 : List Cut := [⟨21,6,false,(153619/200000)⟩, ⟨22,9,true,(373047/1000000)⟩, ⟨23,2,true,(555919/1000000)⟩, ⟨23,4,false,(860789/1000000)⟩, ⟨24,0,true,(4031/31250)⟩, ⟨25,11,true,(4031/31250)⟩, ⟨26,2,false,(171907/200000)⟩, ⟨27,4,false,(171907/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((129217/1000000),(459181/1000000)), ((145369/1000000),(7102/15625)), ((555919/1000000),(171907/200000)), ((216233/500000),(791077/1000000)), ((555919/1000000),(171907/200000)), ((522407/1000000),(873359/1000000)), ((229611/500000),(153619/200000)), ((544111/1000000),(220/251)), ((3381/25000),(99111/250000)), ((373047/1000000),(754841/1000000)), ((738759/1000000),1), ((130221/1000000),(287511/500000)), ((125181/1000000),(15569/31250)), ((143531/200000),1)]
def cutGroup8 : List Cut := [⟨28,5,false,(873359/1000000)⟩, ⟨30,3,true,(216233/500000)⟩, ⟨31,0,false,(459181/1000000)⟩, ⟨0,0,true,(129217/1000000)⟩, ⟨1,1,true,(145369/1000000)⟩, ⟨4,12,false,(15569/31250)⟩, ⟨6,11,true,(130221/1000000)⟩, ⟨7,1,false,(7102/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((129217/1000000),(459181/1000000)), ((145369/1000000),(7102/15625)), ((555919/1000000),(429637/500000)), ((216233/500000),(788437/1000000)), ((279187/500000),(171907/200000)), ((522407/1000000),(109113/125000)), ((229611/500000),(153619/200000)), ((544111/1000000),(220/251)), ((3381/25000),(99111/250000)), ((373047/1000000),(754841/1000000)), ((746581/1000000),1), ((130221/1000000),(114141/200000)), ((127807/1000000),(15569/31250)), ((143531/200000),1)]
def cutGroup9 : List Cut := [⟨32,12,true,(127807/1000000)⟩, ⟨8,2,false,(429637/500000)⟩, ⟨8,10,true,(746581/1000000)⟩, ⟨9,3,false,(197403/250000)⟩, ⟨10,4,true,(279187/500000)⟩, ⟨33,11,false,(114141/200000)⟩, ⟨11,3,false,(788437/1000000)⟩, ⟨12,5,false,(109113/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((129217/1000000),(459181/1000000)), ((145369/1000000),(7102/15625)), ((555919/1000000),(429637/500000)), ((216233/500000),(788437/1000000)), ((279187/500000),(171907/200000)), ((526119/1000000),(109113/125000)), ((232179/500000),(766503/1000000)), ((34199/62500),(220/251)), ((135571/1000000),(394449/1000000)), ((373047/1000000),(753679/1000000)), ((746581/1000000),1), ((130221/1000000),(114141/200000)), ((127807/1000000),(15569/31250)), ((180203/250000),1)]
def cutGroup10 : List Cut := [⟨13,13,true,(180203/250000)⟩, ⟨14,5,true,(526119/1000000)⟩, ⟨15,8,true,(135571/1000000)⟩, ⟨16,9,false,(753679/1000000)⟩, ⟨18,7,true,(34199/62500)⟩, ⟨19,6,true,(232179/500000)⟩, ⟨20,8,false,(394449/1000000)⟩, ⟨21,6,false,(766503/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((130269/1000000),(459181/1000000)), ((145369/1000000),(7102/15625)), ((279187/500000),(858699/1000000)), ((216233/500000),(788437/1000000)), ((279187/500000),(858699/1000000)), ((526119/1000000),(872759/1000000)), ((232179/500000),(766503/1000000)), ((34199/62500),(220/251)), ((135571/1000000),(394449/1000000)), ((9369/25000),(753679/1000000)), ((746581/1000000),1), ((130269/1000000),(114141/200000)), ((127807/1000000),(15569/31250)), ((180203/250000),1)]
def cutGroup11 : List Cut := [⟨22,9,true,(9369/25000)⟩, ⟨23,2,true,(279187/500000)⟩, ⟨23,4,false,(429637/500000)⟩, ⟨24,0,true,(130269/1000000)⟩, ⟨25,11,true,(130269/1000000)⟩, ⟨26,2,false,(858699/1000000)⟩, ⟨27,4,false,(858699/1000000)⟩, ⟨28,5,false,(872759/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨30,3,true,(17411/40000)⟩, ⟨31,0,false,(229089/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  exact coordinate_bounds p hbox hs hstate46


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.BoundsRmpmmp
