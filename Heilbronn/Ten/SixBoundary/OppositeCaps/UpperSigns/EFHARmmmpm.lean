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

/-! The scalar contradiction of the EF/HA route Rmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmmmpm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (5,7,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) true :: Bracket.fact (4,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,2,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (2,7,9) false
    exact h
  let tb10 := (Bracket.fact (2,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (0,3,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb11 := (Bracket.fact (3,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (0,4,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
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
  have hf13 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 7) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) ((hQ 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,7,8)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (7,2,8)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb14 := (Bracket.fact (2,6,8) false) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb17 := (Bracket.fact (6,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb18 := (Bracket.fact (6,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb19 := (Bracket.fact (7,8,0) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (6,9,0) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (6,9,2) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,7,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 5) (p.vertex_edge_nonneg 0 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,0)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,7,0)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,7,0) true
    change 0 < sarea (W 5) (W 7) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (5,7,0) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (5,7,2) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb24 := (Bracket.fact (4,1,7) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht24 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht24 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht24 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb25 := (Bracket.fact (9,3,6) true) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (19850037451069/62750000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,9) false (83825401853/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((83825401853/151250000000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (67424598147/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67424598147/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(-1,[134, 469]), (1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 9 3 1 6 7
def clause : Clause := [[(-1,[136, 79]), (-1,[167, 39]), (1,[367, 19]), (-1,[137, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 6
def clause : Clause := [[(-1,[35, 146]), (-1,[356, 14]), (-1,[56, 134]), (1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (-1,[569, 124]), (1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (7,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,7,9) 6
def clause : Clause := [[(1,[479]), (-1,[467]), (-1,[679]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(1,[134, 179]), (-1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [[(1,[47, 139]), (-1,[479, 13]), (-1,[79, 134]), (-1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(-1,[35, 146]), (1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (-1,[134, 79]), (1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (-1,[124, 456]), (1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (1,[139, 46]), (-1,[19, 346]), (-1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (1,[123, 56]), (-1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 3 0 1 7 9
def clause : Clause := [[(-1,[17, 239]), (-1,[179, 23]), (-1,[79, 123]), (1,[19, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 6 2 3 7 9
def clause : Clause := [[(-1,[237, 469]), (1,[379, 246]), (-1,[279, 346]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 6 0 3 1 9
def clause : Clause := [[(-1,[13, 569]), (-1,[139, 56]), (-1,[19, 356]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [[(1,[34]), (1,[14]), (-1,[13]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (-1,[137, 49]), (1,[347, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 6 0 3 7 9
def clause : Clause := [[(-1,[37, 469]), (1,[379, 46]), (-1,[79, 346]), (-1,[39, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (1,[479]), (-1,[149]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,0,6,7,9⟩
def clause : Clause := [[(1,[16, 179]), (-1,[17, 169]), (-1,[19, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(1,[47, 179]), (-1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 1 0 5 6 9
def clause : Clause := [[(-1,[56, 149]), (-1,[569, 14]), (1,[69, 145]), (-1,[59, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(1,[47]), (-1,[79]), (-1,[49]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 19], ⟨567, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [6, 39, 24], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [72, 61, 69, 65, 19], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [72, 56, 70, 63, 16], ⟨29, true, (9399/100000)⟩⟩, ⟨.polynomial 4, [67, 57, 1, 60, 15], ⟨39, true, (59817/250000)⟩⟩, ⟨.polynomial 5, [75, 44, 2, 56, 21], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 6, [69, 41, 3, 44, 11], ⟨36, true, (90083/500000)⟩⟩, ⟨.polynomial 7, [56, 32, 55, 36, 8], ⟨246, true, (121621/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (121621/1000000)⟩, ⟨36, true, (90083/500000)⟩, ⟨123, true, (10833/100000)⟩, ⟨39, true, (59817/250000)⟩, ⟨29, true, (9399/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨136, false, (138099/200000)⟩, ⟨567, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 33, 48, 37, 9], ⟨346, true, (119079/1000000)⟩⟩, ⟨.polynomial 9, [56, 47, 55, 48, 18], ⟨156, true, (7799/62500)⟩⟩, ⟨.polynomial 10, [61, 32, 57, 46, 15], ⟨259, true, (16287/125000)⟩⟩, ⟨.polynomial 11, [78, 50, 70, 5, 17], ⟨13, true, (56453/500000)⟩⟩, ⟨.polynomial 12, [0, 34, 65, 51, 23], ⟨139, true, (309287/1000000)⟩⟩, ⟨.polynomial 13, [52, 32, 47, 3, 11], ⟨157, true, (55139/500000)⟩⟩, ⟨.polynomial 14, [9, 36, 67, 50, 17], ⟨59, true, (72531/500000)⟩⟩, ⟨.polynomial 15, [37, 8, 2, 73, 51, 70, 20], ⟨69, true, (70371/500000)⟩⟩]
def state1 : List Endpoint := [⟨69, true, (70371/500000)⟩, ⟨59, true, (72531/500000)⟩, ⟨157, true, (55139/500000)⟩, ⟨139, true, (309287/1000000)⟩, ⟨13, true, (56453/500000)⟩, ⟨259, true, (16287/125000)⟩, ⟨156, true, (7799/62500)⟩, ⟨346, true, (119079/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 70, 55, 81, 10, 73, 22], ⟨37, true, (59907/500000)⟩⟩, ⟨.polynomial 17, [56, 69, 39, 0, 53, 71, 20], ⟨57, true, (36823/250000)⟩⟩, ⟨.polynomial 18, [63, 70, 37, 14, 62, 2, 28], ⟨267, true, (27559/250000)⟩⟩, ⟨.polynomial 19, [54, 71, 38, 14, 53, 3, 29], ⟨367, true, (141409/1000000)⟩⟩, ⟨.polynomial 20, [81, 58, 49, 83, 75, 63, 25], ⟨46, true, (125117/1000000)⟩⟩, ⟨.polynomial 21, [84, 50, 59, 82, 79, 63, 23], ⟨36, true, (50607/250000)⟩⟩, ⟨.polynomial 22, [73, 51, 60, 71, 68, 64, 24], ⟨236, true, (7549/40000)⟩⟩, ⟨.polynomial 23, [69, 50, 44, 72, 12, 52, 25], ⟨269, true, (34917/250000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (34917/250000)⟩, ⟨236, true, (7549/40000)⟩, ⟨36, true, (50607/250000)⟩, ⟨46, true, (125117/1000000)⟩, ⟨367, true, (141409/1000000)⟩, ⟨267, true, (27559/250000)⟩, ⟨57, true, (36823/250000)⟩, ⟨37, true, (59907/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 10, 73, 6, 91, 55, 37], ⟨257, true, (145189/1000000)⟩⟩, ⟨.polynomial 25, [94, 43, 74, 77, 92, 49, 38], ⟨279, true, (1367/12500)⟩⟩, ⟨.polynomial 26, [89, 44, 65, 78, 14, 46, 37], ⟨379, true, (94169/500000)⟩⟩, ⟨.polynomial 27, [9, 81, 13], ⟨15, true, (35057/100000)⟩⟩, ⟨.polynomial 28, [5, 74, 66], ⟨235, true, (14989/40000)⟩⟩, ⟨.polynomial 29, [21, 5, 54], ⟨249, true, (354289/1000000)⟩⟩, ⟨.polynomial 30, [5, 74, 16], ⟨125, true, (348467/1000000)⟩⟩, ⟨.polynomial 31, [75, 12, 50], ⟨126, true, (74059/250000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (74059/250000)⟩, ⟨125, true, (348467/1000000)⟩, ⟨249, true, (354289/1000000)⟩, ⟨235, true, (14989/40000)⟩, ⟨15, true, (35057/100000)⟩, ⟨379, true, (94169/500000)⟩, ⟨279, true, (1367/12500)⟩, ⟨257, true, (145189/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [76, 6, 50], ⟨129, true, (923/3125)⟩⟩, ⟨.polynomial 33, [24, 66, 58], ⟨349, true, (305079/1000000)⟩⟩, ⟨.polynomial 34, [68, 14, 53], ⟨136, true, (327409/1000000)⟩⟩, ⟨.polynomial 35, [69, 8, 53], ⟨139, true, (187169/500000)⟩⟩, ⟨.polynomial 36, [68, 65, 26], ⟨145, true, (4856/15625)⟩⟩, ⟨.polynomial 37, [19, 36], ⟨67, true, (5373/50000)⟩⟩, ⟨.polynomial 38, [93, 48], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 39, [11], ⟨13, true, (35057/100000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (35057/100000)⟩, ⟨69, true, (80399/500000)⟩, ⟨67, true, (5373/50000)⟩, ⟨145, true, (4856/15625)⟩, ⟨139, true, (187169/500000)⟩, ⟨136, true, (327409/1000000)⟩, ⟨349, true, (305079/1000000)⟩, ⟨129, true, (923/3125)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (35057/100000)⟩, ⟨69, true, (80399/500000)⟩, ⟨67, true, (5373/50000)⟩, ⟨145, true, (4856/15625)⟩, ⟨139, true, (187169/500000)⟩, ⟨136, true, (327409/1000000)⟩, ⟨349, true, (305079/1000000)⟩, ⟨129, true, (923/3125)⟩, ⟨126, true, (74059/250000)⟩, ⟨125, true, (348467/1000000)⟩, ⟨249, true, (354289/1000000)⟩, ⟨235, true, (14989/40000)⟩, ⟨15, true, (35057/100000)⟩, ⟨279, true, (1367/12500)⟩, ⟨269, true, (34917/250000)⟩, ⟨236, true, (7549/40000)⟩, ⟨36, true, (50607/250000)⟩, ⟨46, true, (125117/1000000)⟩, ⟨57, true, (36823/250000)⟩, ⟨59, true, (72531/500000)⟩, ⟨259, true, (16287/125000)⟩, ⟨156, true, (7799/62500)⟩, ⟨246, true, (121621/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 22, 25, 29, 30, 32, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 86, 89, 90, 92, 93, 94, 98, 102, 103, 104, 106, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [3], ⟨134, false, (10769/15625)⟩⟩, ⟨.polynomial 41, [56], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [40, 56, 68, 18, 39, 35], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [37, 47, 4, 20, 3, 2, 29], ⟨136, false, (71819/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [1, 44, 6, 69, 23, 46, 45], ⟨579, true, (50603/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [37, 44, 68, 70, 78, 66, 15], ⟨247, true, (65849/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [38, 45, 69, 71, 78, 15, 26], ⟨257, true, (93209/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [39, 46, 70, 72, 77, 15, 21], ⟨267, true, (2291/15625)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (2291/15625)⟩, ⟨257, true, (93209/500000)⟩, ⟨247, true, (65849/250000)⟩, ⟨579, true, (50603/500000)⟩, ⟨136, false, (71819/125000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10769/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [40, 47, 71, 73, 77, 65, 14], ⟨347, true, (159677/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [41, 48, 72, 74, 77, 64, 61], ⟨357, true, (421839/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [42, 49, 73, 75, 26, 15, 60], ⟨367, true, (8339/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [43, 50, 74, 76, 77, 32, 52], ⟨567, true, (4991/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,3, true⟩, [43, 66, 72, 27, 86, 50], ⟨36, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [44, 67, 73, 28, 20, 17, 55], ⟨169, true, (7637/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [43, 63, 74, 36, 27, 57, 9], ⟨679, true, (31567/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [14, 61, 66, 6, 89, 88, 86], ⟨27, true, (102131/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (102131/1000000)⟩, ⟨679, true, (31567/250000)⟩, ⟨169, true, (7637/50000)⟩, ⟨36, false, (1297/2000)⟩, ⟨567, true, (4991/50000)⟩, ⟨367, true, (8339/50000)⟩, ⟨357, true, (421839/1000000)⟩, ⟨347, true, (159677/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [15, 62, 67, 7, 74, 44], ⟨357, false, (77911/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [16, 63, 68, 8, 15, 42], ⟨457, false, (457/1000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [17, 64, 69, 9, 73, 21], ⟨157, true, (135581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [47, 0, 70, 9, 87, 19], ⟨37, true, (112461/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [3, 8, 9, 74, 75, 1], ⟨156, true, (65687/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [48, 62, 71, 75, 21, 33, 85], ⟨16, true, (148339/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,7, true⟩, [49, 63, 72, 76, 2, 40, 85], ⟨67, true, (57999/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [19, 63, 12, 74, 23, 1], ⟨17, true, (52383/500000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (52383/500000)⟩, ⟨67, true, (57999/500000)⟩, ⟨16, true, (148339/500000)⟩, ⟨156, true, (65687/500000)⟩, ⟨37, true, (112461/500000)⟩, ⟨157, true, (135581/1000000)⟩, ⟨457, false, (457/1000)⟩, ⟨357, false, (77911/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [20, 64, 13, 75, 76, 66, 65], ⟨579, true, (61553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [50, 4, 72, 74, 94, 93, 25], ⟨36, true, (167127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [8, 14, 71, 75, 99, 98, 10], ⟨26, true, (5179/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [51, 13, 71, 74, 88, 37], ⟨246, true, (26851/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [52, 14, 72, 75, 85, 34], ⟨346, true, (24691/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [53, 15, 73, 76, 28, 55], ⟨136, false, (287/500)⟩⟩, ⟨.polynomial 0, [18, 70], ⟨135, true, (69967/100000)⟩⟩, ⟨.polynomial 42, [48, 32, 75], ⟨49, true, (75783/200000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (75783/200000)⟩, ⟨135, true, (69967/100000)⟩, ⟨136, false, (287/500)⟩, ⟨346, true, (24691/200000)⟩, ⟨246, true, (26851/200000)⟩, ⟨26, true, (5179/40000)⟩, ⟨36, true, (167127/500000)⟩, ⟨579, true, (61553/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (75783/200000)⟩, ⟨135, true, (69967/100000)⟩, ⟨136, false, (287/500)⟩, ⟨346, true, (24691/200000)⟩, ⟨246, true, (26851/200000)⟩, ⟨26, true, (5179/40000)⟩, ⟨36, true, (167127/500000)⟩, ⟨579, true, (61553/500000)⟩, ⟨17, true, (52383/500000)⟩, ⟨67, true, (57999/500000)⟩, ⟨156, true, (65687/500000)⟩, ⟨37, true, (112461/500000)⟩, ⟨157, true, (135581/1000000)⟩, ⟨357, false, (77911/125000)⟩, ⟨27, true, (102131/1000000)⟩, ⟨679, true, (31567/250000)⟩, ⟨169, true, (7637/50000)⟩, ⟨36, false, (1297/2000)⟩, ⟨367, true, (8339/50000)⟩, ⟨347, true, (159677/500000)⟩, ⟨267, true, (2291/15625)⟩, ⟨257, true, (93209/500000)⟩, ⟨247, true, (65849/250000)⟩, ⟨134, false, (10769/15625)⟩, ⟨13, true, (35057/100000)⟩, ⟨139, true, (187169/500000)⟩, ⟨235, true, (14989/40000)⟩, ⟨269, true, (34917/250000)⟩, ⟨236, true, (7549/40000)⟩, ⟨57, true, (36823/250000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 31, 32, 36, 43, 46, 47, 50, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95, 98, 99, 100, 101, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [29, 8, 12], ⟨15, true, (387639/1000000)⟩⟩, ⟨.polynomial 44, [9, 10, 46], ⟨16, true, (78441/250000)⟩⟩, ⟨.polynomial 45, [10, 66, 46], ⟨19, true, (145383/500000)⟩⟩, ⟨.polynomial 46, [25, 64, 53], ⟨124, true, (112349/250000)⟩⟩, ⟨.polynomial 47, [8, 31, 52], ⟨249, true, (366923/1000000)⟩⟩, ⟨.polynomial 48, [26, 66, 17], ⟨125, true, (414999/1000000)⟩⟩, ⟨.polynomial 49, [67, 26, 51], ⟨126, true, (20789/62500)⟩⟩, ⟨.polynomial 50, [26, 62, 57], ⟨134, true, (252677/500000)⟩⟩]
def state9 : List Endpoint := [⟨134, true, (252677/500000)⟩, ⟨126, true, (20789/62500)⟩, ⟨125, true, (414999/1000000)⟩, ⟨249, true, (366923/1000000)⟩, ⟨124, true, (112349/250000)⟩, ⟨19, true, (145383/500000)⟩, ⟨16, true, (78441/250000)⟩, ⟨15, true, (387639/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [11, 62, 56], ⟨349, true, (61891/200000)⟩⟩, ⟨.polynomial 52, [64, 27, 54], ⟨136, true, (17639/50000)⟩⟩, ⟨.polynomial 53, [63, 61, 20], ⟨145, true, (158687/500000)⟩⟩, ⟨.polynomial 54, [62, 59, 27], ⟨149, true, (16937/50000)⟩⟩, ⟨.polynomial 55, [61, 60, 27], ⟨479, true, (78067/250000)⟩⟩, ⟨.polynomial 3, [84, 10, 82, 13, 53], ⟨29, true, (108841/1000000)⟩⟩, ⟨.polynomial 5, [86, 15, 38, 40, 57], ⟨123, true, (56029/250000)⟩⟩, ⟨.polynomial 56, [82, 40, 39, 71, 49], ⟨39, true, (168903/500000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (168903/500000)⟩, ⟨123, true, (56029/250000)⟩, ⟨29, true, (108841/1000000)⟩, ⟨479, true, (78067/250000)⟩, ⟨149, true, (16937/50000)⟩, ⟨145, true, (158687/500000)⟩, ⟨136, true, (17639/50000)⟩, ⟨349, true, (61891/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [1, 73, 79, 17, 53], ⟨138, true, (57047/500000)⟩⟩, ⟨.polynomial 58, [77, 0, 76, 18, 40], ⟨358, true, (14357/125000)⟩⟩, ⟨.polynomial 7, [14, 66, 13, 69, 49], ⟨246, true, (136981/1000000)⟩⟩, ⟨.polynomial 8, [11, 67, 10, 70, 50], ⟨346, true, (17091/125000)⟩⟩, ⟨.polynomial 59, [87, 67, 19, 76, 54], ⟨59, true, (179591/1000000)⟩⟩, ⟨.polynomial 9, [15, 79, 83, 22, 58], ⟨156, true, (13767/100000)⟩⟩, ⟨.polynomial 10, [48, 69, 16, 78, 56], ⟨259, true, (171859/1000000)⟩⟩, ⟨.polynomial 60, [47, 68, 21, 78, 25], ⟨17, true, (21527/200000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (21527/200000)⟩, ⟨259, true, (171859/1000000)⟩, ⟨156, true, (13767/100000)⟩, ⟨59, true, (179591/1000000)⟩, ⟨346, true, (17091/125000)⟩, ⟨246, true, (136981/1000000)⟩, ⟨358, true, (14357/125000)⟩, ⟨138, true, (57047/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [25, 74, 79, 13, 47], ⟨157, true, (27447/200000)⟩⟩, ⟨.polynomial 62, [80, 13, 50, 75, 48], ⟨179, true, (96219/1000000)⟩⟩, ⟨.polynomial 15, [73, 32, 51, 91, 82, 24, 60], ⟨69, true, (8753/50000)⟩⟩, ⟨.polynomial 63, [19, 91, 15, 38, 18, 3, 60], ⟨47, true, (113403/500000)⟩⟩, ⟨.polynomial 19, [18, 92, 73, 12, 83, 1, 66], ⟨367, true, (185749/1000000)⟩⟩, ⟨.polynomial 64, [76, 57, 54, 91, 85, 22, 63], ⟨269, true, (82811/500000)⟩⟩, ⟨.polynomial 65, [2, 86, 17, 97, 94, 90, 43], ⟨49, true, (192659/500000)⟩⟩, ⟨.polynomial 66, [18, 55, 95, 23, 0, 86, 64], ⟨47, true, (278701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (278701/1000000)⟩, ⟨49, true, (192659/500000)⟩, ⟨269, true, (82811/500000)⟩, ⟨367, true, (185749/1000000)⟩, ⟨47, true, (113403/500000)⟩, ⟨69, true, (8753/50000)⟩, ⟨179, true, (96219/1000000)⟩, ⟨157, true, (27447/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (278701/1000000)⟩, ⟨269, true, (82811/500000)⟩, ⟨367, true, (185749/1000000)⟩, ⟨69, true, (8753/50000)⟩, ⟨179, true, (96219/1000000)⟩, ⟨157, true, (27447/200000)⟩, ⟨17, true, (21527/200000)⟩, ⟨259, true, (171859/1000000)⟩, ⟨156, true, (13767/100000)⟩, ⟨59, true, (179591/1000000)⟩, ⟨346, true, (17091/125000)⟩, ⟨246, true, (136981/1000000)⟩, ⟨358, true, (14357/125000)⟩, ⟨29, true, (108841/1000000)⟩, ⟨479, true, (78067/250000)⟩, ⟨149, true, (16937/50000)⟩, ⟨136, true, (17639/50000)⟩, ⟨134, true, (252677/500000)⟩, ⟨126, true, (20789/62500)⟩, ⟨124, true, (112349/250000)⟩, ⟨15, true, (387639/1000000)⟩, ⟨135, true, (69967/100000)⟩, ⟨26, true, (5179/40000)⟩, ⟨36, true, (167127/500000)⟩, ⟨579, true, (61553/500000)⟩, ⟨27, true, (102131/1000000)⟩, ⟨679, true, (31567/250000)⟩, ⟨36, false, (1297/2000)⟩, ⟨257, true, (93209/500000)⟩, ⟨13, true, (35057/100000)⟩, ⟨235, true, (14989/40000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 25, 28, 31, 33, 37, 38, 39, 46, 47, 49, 53, 56, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [24, 29, 63, 21, 9, 55, 34], ⟨57, true, (36211/200000)⟩⟩, ⟨.polynomial 68, [27, 30, 64, 17, 4, 56, 35], ⟨67, true, (2114/15625)⟩⟩, ⟨.polynomial 69, [27, 17, 65, 21, 15, 52, 43], ⟨279, true, (114891/1000000)⟩⟩, ⟨.polynomial 22, [33, 54, 60, 22, 64, 20, 36], ⟨236, true, (54289/250000)⟩⟩, ⟨.polynomial 70, [70, 55, 24, 14, 33, 57, 39], ⟨46, true, (153867/1000000)⟩⟩, ⟨.polynomial 71, [72, 9, 22, 68, 34, 19, 46], ⟨379, true, (121973/500000)⟩⟩, ⟨.polynomial 72, [1, 70, 59], ⟨45, true, (339867/1000000)⟩⟩, ⟨.polynomial 73, [7, 13, 57], ⟨14, true, (59917/125000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (59917/125000)⟩, ⟨45, true, (339867/1000000)⟩, ⟨379, true, (121973/500000)⟩, ⟨46, true, (153867/1000000)⟩, ⟨236, true, (54289/250000)⟩, ⟨279, true, (114891/1000000)⟩, ⟨67, true, (2114/15625)⟩, ⟨57, true, (36211/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [7, 14, 13], ⟨15, true, (17037/40000)⟩⟩, ⟨.polynomial 74, [15, 7, 54], ⟨16, true, (335931/1000000)⟩⟩, ⟨.polynomial 28, [6, 71, 67], ⟨235, true, (100789/250000)⟩⟩, ⟨.polynomial 75, [22, 72, 64], ⟨245, true, (322981/1000000)⟩⟩, ⟨.polynomial 29, [23, 13, 60], ⟨249, true, (395603/1000000)⟩⟩, ⟨.polynomial 30, [41, 73, 18], ⟨125, true, (416653/1000000)⟩⟩, ⟨.polynomial 32, [74, 11, 18], ⟨129, true, (30411/100000)⟩⟩, ⟨.polynomial 33, [25, 69, 63], ⟨349, true, (40341/125000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (40341/125000)⟩, ⟨129, true, (30411/100000)⟩, ⟨125, true, (416653/1000000)⟩, ⟨249, true, (395603/1000000)⟩, ⟨245, true, (322981/1000000)⟩, ⟨235, true, (100789/250000)⟩, ⟨16, true, (335931/1000000)⟩, ⟨15, true, (17037/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [71, 18, 61], ⟨136, true, (371749/1000000)⟩⟩, ⟨.polynomial 35, [72, 11, 21], ⟨139, true, (86633/200000)⟩⟩, ⟨.polynomial 36, [71, 69, 26], ⟨145, true, (32367/100000)⟩⟩, ⟨.polynomial 38, [9, 58], ⟨69, true, (193609/1000000)⟩⟩, ⟨.polynomial 39, [11], ⟨13, true, (17037/40000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (67633/100000)⟩⟩, ⟨.polynomial 40, [39], ⟨145, false, (247323/500000)⟩⟩, ⟨.polynomial 41, [44], ⟨345, false, (30033/100000)⟩⟩]
def state15 : List Endpoint := [⟨345, false, (30033/100000)⟩, ⟨145, false, (247323/500000)⟩, ⟨134, false, (67633/100000)⟩, ⟨13, true, (17037/40000)⟩, ⟨69, true, (193609/1000000)⟩, ⟨145, true, (32367/100000)⟩, ⟨139, true, (86633/200000)⟩, ⟨136, true, (371749/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [64, 72, 4, 19, 3, 2, 58], ⟨136, false, (352/625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [64, 29, 88, 31, 95, 44, 12], ⟨247, true, (280969/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [65, 30, 89, 32, 95, 12, 33], ⟨257, true, (56197/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [66, 31, 90, 33, 49, 45, 28], ⟨267, true, (182043/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [67, 32, 91, 34, 95, 45, 12], ⟨347, true, (8513/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [68, 33, 92, 35, 52, 12, 83], ⟨367, true, (206373/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [69, 34, 93, 36, 94, 38, 76], ⟨567, true, (20517/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [69, 88, 92, 27, 17, 52], ⟨156, true, (68937/500000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (68937/500000)⟩, ⟨567, true, (20517/200000)⟩, ⟨367, true, (206373/1000000)⟩, ⟨347, true, (8513/25000)⟩, ⟨267, true, (182043/1000000)⟩, ⟨257, true, (56197/250000)⟩, ⟨247, true, (280969/1000000)⟩, ⟨136, false, (352/625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [70, 89, 93, 28, 17, 14, 79], ⟨169, true, (80543/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [69, 86, 94, 44, 58, 33, 32], ⟨67, true, (141597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [70, 87, 95, 45, 31, 48, 58], ⟨679, true, (35781/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [13, 85, 90, 6, 106, 105, 103], ⟨27, true, (20461/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 86, 91, 7, 14], ⟨347, false, (49033/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 87, 92, 8, 13, 14], ⟨457, false, (39991/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 88, 93, 9, 59, 19], ⟨157, true, (35179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [17, 89, 94, 10, 21, 54], ⟨179, true, (53071/500000)⟩⟩]
def state17 : List Endpoint := [⟨179, true, (53071/500000)⟩, ⟨157, true, (35179/250000)⟩, ⟨457, false, (39991/100000)⟩, ⟨347, false, (49033/100000)⟩, ⟨27, true, (20461/200000)⟩, ⟨679, true, (35781/250000)⟩, ⟨67, true, (141597/1000000)⟩, ⟨169, true, (80543/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨179, true, (53071/500000)⟩, ⟨157, true, (35179/250000)⟩, ⟨457, false, (39991/100000)⟩, ⟨347, false, (49033/100000)⟩, ⟨27, true, (20461/200000)⟩, ⟨679, true, (35781/250000)⟩, ⟨67, true, (141597/1000000)⟩, ⟨169, true, (80543/500000)⟩, ⟨156, true, (68937/500000)⟩, ⟨567, true, (20517/200000)⟩, ⟨367, true, (206373/1000000)⟩, ⟨347, true, (8513/25000)⟩, ⟨267, true, (182043/1000000)⟩, ⟨257, true, (56197/250000)⟩, ⟨247, true, (280969/1000000)⟩, ⟨136, false, (352/625)⟩, ⟨145, false, (247323/500000)⟩, ⟨134, false, (67633/100000)⟩, ⟨13, true, (17037/40000)⟩, ⟨69, true, (193609/1000000)⟩, ⟨349, true, (40341/125000)⟩, ⟨245, true, (322981/1000000)⟩, ⟨235, true, (100789/250000)⟩, ⟨16, true, (335931/1000000)⟩, ⟨14, true, (59917/125000)⟩, ⟨45, true, (339867/1000000)⟩, ⟨379, true, (121973/500000)⟩, ⟨57, true, (36211/200000)⟩, ⟨358, true, (14357/125000)⟩, ⟨134, true, (252677/500000)⟩, ⟨124, true, (112349/250000)⟩, ⟨36, false, (1297/2000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 28, 29, 30, 32, 33, 34, 39, 52, 57, 59, 67, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 45, 10, 55, 18, 23], ⟨17, true, (125803/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 46, 11, 56, 57, 48, 47], ⟨579, true, (123713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [18, 10, 53, 55, 69, 68, 20], ⟨36, true, (17809/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,4, false⟩, [19, 11, 54, 56, 28, 27], ⟨46, true, (154021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [20, 12, 55, 57, 25, 34], ⟨246, true, (145217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [7, 14, 54, 58, 75, 74, 9], ⟨26, true, (8367/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [39, 13, 54, 57, 35, 26], ⟨346, true, (27791/200000)⟩⟩, ⟨.polynomial 0, [16, 52], ⟨135, true, (140487/200000)⟩⟩]
def state18 : List Endpoint := [⟨135, true, (140487/200000)⟩, ⟨346, true, (27791/200000)⟩, ⟨26, true, (8367/62500)⟩, ⟨246, true, (145217/1000000)⟩, ⟨46, true, (154021/1000000)⟩, ⟨36, true, (17809/50000)⟩, ⟨579, true, (123713/1000000)⟩, ⟨17, true, (125803/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 76, [5, 72, 65], ⟨35, true, (27109/50000)⟩⟩, ⟨.polynomial 42, [5, 28, 57], ⟨49, true, (44063/100000)⟩⟩, ⟨.polynomial 43, [37, 9, 11], ⟨15, true, (223787/500000)⟩⟩, ⟨.polynomial 44, [10, 17, 56], ⟨16, true, (901/2500)⟩⟩, ⟨.polynomial 45, [11, 75, 12], ⟨19, true, (64989/200000)⟩⟩, ⟨.polynomial 77, [8, 74, 66], ⟨245, true, (331217/1000000)⟩⟩, ⟨.polynomial 46, [28, 74, 64], ⟨124, true, (466969/1000000)⟩⟩, ⟨.polynomial 48, [28, 75, 16], ⟨125, true, (57313/125000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (57313/125000)⟩, ⟨124, true, (466969/1000000)⟩, ⟨245, true, (331217/1000000)⟩, ⟨19, true, (64989/200000)⟩, ⟨16, true, (901/2500)⟩, ⟨15, true, (223787/500000)⟩, ⟨49, true, (44063/100000)⟩, ⟨35, true, (27109/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [76, 28, 61], ⟨126, true, (368043/1000000)⟩⟩, ⟨.polynomial 50, [28, 72, 67], ⟨134, true, (13163/25000)⟩⟩, ⟨.polynomial 51, [11, 72, 66], ⟨349, true, (64991/200000)⟩⟩, ⟨.polynomial 52, [74, 29, 64], ⟨136, true, (392373/1000000)⟩⟩, ⟨.polynomial 78, [75, 46, 20], ⟨139, true, (27693/62500)⟩⟩, ⟨.polynomial 53, [74, 72, 29], ⟨145, true, (161937/500000)⟩⟩, ⟨.polynomial 54, [73, 70, 29], ⟨149, true, (173543/500000)⟩⟩, ⟨.polynomial 55, [72, 71, 28], ⟨479, true, (82281/250000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (82281/250000)⟩, ⟨149, true, (173543/500000)⟩, ⟨145, true, (161937/500000)⟩, ⟨139, true, (27693/62500)⟩, ⟨136, true, (392373/1000000)⟩, ⟨349, true, (64991/200000)⟩, ⟨134, true, (13163/25000)⟩, ⟨126, true, (368043/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 5, [95, 16, 42, 46, 68], ⟨123, true, (270441/1000000)⟩⟩, ⟨.polynomial 79, [43, 53, 90, 17, 69], ⟨138, true, (16293/125000)⟩⟩, ⟨.polynomial 56, [17, 5, 44, 82, 61], ⟨39, true, (204831/500000)⟩⟩, ⟨.polynomial 58, [86, 1, 85, 19, 44], ⟨358, true, (120391/1000000)⟩⟩, ⟨.polynomial 80, [14, 79, 13, 81, 44], ⟨246, true, (150069/1000000)⟩⟩, ⟨.polynomial 8, [11, 77, 10, 80, 62], ⟨346, true, (142881/1000000)⟩⟩, ⟨.polynomial 59, [21, 77, 19, 86, 65], ⟨59, true, (49999/250000)⟩⟩, ⟨.polynomial 9, [15, 88, 92, 23, 69], ⟨156, true, (28677/200000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (28677/200000)⟩, ⟨59, true, (49999/250000)⟩, ⟨346, true, (142881/1000000)⟩, ⟨246, true, (150069/1000000)⟩, ⟨358, true, (120391/1000000)⟩, ⟨39, true, (204831/500000)⟩, ⟨138, true, (16293/125000)⟩, ⟨123, true, (270441/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 10, [54, 79, 16, 88, 67], ⟨259, true, (47181/250000)⟩⟩, ⟨.polynomial 81, [25, 85, 5, 11, 65], ⟨345, true, (62607/500000)⟩⟩, ⟨.polynomial 60, [52, 79, 22, 89, 49], ⟨17, true, (32461/250000)⟩⟩, ⟨.polynomial 82, [10, 80, 18, 90, 50], ⟨127, true, (105431/1000000)⟩⟩, ⟨.polynomial 61, [28, 86, 91, 14, 53], ⟨157, true, (35281/250000)⟩⟩, ⟨.polynomial 83, [92, 13, 63, 87, 40], ⟨179, true, (108693/1000000)⟩⟩, ⟨.polynomial 15, [85, 35, 17, 102, 94, 26, 73], ⟨69, true, (99763/500000)⟩⟩, ⟨.polynomial 19, [19, 102, 84, 12, 94, 0, 78], ⟨367, true, (107457/500000)⟩⟩]
def state22 : List Endpoint := [⟨367, true, (107457/500000)⟩, ⟨69, true, (99763/500000)⟩, ⟨179, true, (108693/1000000)⟩, ⟨157, true, (35281/250000)⟩, ⟨127, true, (105431/1000000)⟩, ⟨17, true, (32461/250000)⟩, ⟨345, true, (62607/500000)⟩, ⟨259, true, (47181/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨367, true, (107457/500000)⟩, ⟨69, true, (99763/500000)⟩, ⟨179, true, (108693/1000000)⟩, ⟨157, true, (35281/250000)⟩, ⟨127, true, (105431/1000000)⟩, ⟨17, true, (32461/250000)⟩, ⟨345, true, (62607/500000)⟩, ⟨259, true, (47181/250000)⟩, ⟨156, true, (28677/200000)⟩, ⟨59, true, (49999/250000)⟩, ⟨346, true, (142881/1000000)⟩, ⟨246, true, (150069/1000000)⟩, ⟨358, true, (120391/1000000)⟩, ⟨39, true, (204831/500000)⟩, ⟨123, true, (270441/1000000)⟩, ⟨479, true, (82281/250000)⟩, ⟨149, true, (173543/500000)⟩, ⟨136, true, (392373/1000000)⟩, ⟨134, true, (13163/25000)⟩, ⟨124, true, (466969/1000000)⟩, ⟨19, true, (64989/200000)⟩, ⟨49, true, (44063/100000)⟩, ⟨135, true, (140487/200000)⟩, ⟨26, true, (8367/62500)⟩, ⟨36, true, (17809/50000)⟩, ⟨579, true, (123713/1000000)⟩, ⟨347, false, (49033/100000)⟩, ⟨679, true, (35781/250000)⟩, ⟨567, true, (20517/200000)⟩, ⟨267, true, (182043/1000000)⟩, ⟨257, true, (56197/250000)⟩, ⟨247, true, (280969/1000000)⟩, ⟨145, false, (247323/500000)⟩, ⟨13, true, (17037/40000)⟩, ⟨235, true, (100789/250000)⟩, ⟨36, false, (1297/2000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 25, 27, 30, 32, 34, 37, 38, 43, 45, 49, 52, 53, 54, 56, 58, 62, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 105, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [15, 33, 64, 18, 21, 58, 38], ⟨47, true, (333517/1000000)⟩⟩, ⟨.polynomial 67, [26, 34, 65, 23, 10, 59, 39], ⟨57, true, (197997/1000000)⟩⟩, ⟨.polynomial 68, [29, 35, 66, 19, 3, 60, 40], ⟨67, true, (269/1600)⟩⟩, ⟨.polynomial 22, [37, 57, 63, 22, 65, 21, 35], ⟨236, true, (262587/1000000)⟩⟩, ⟨.polynomial 23, [66, 20, 53, 23, 11, 58, 36], ⟨269, true, (37707/200000)⟩⟩, ⟨.polynomial 84, [38, 56, 25, 15, 18, 59, 43], ⟨46, true, (17991/100000)⟩⟩, ⟨.polynomial 85, [76, 14, 39, 68, 73, 66, 46], ⟨56, true, (46663/500000)⟩⟩, ⟨.polynomial 86, [25, 35, 60, 67, 65, 63, 33], ⟨156, true, (72717/500000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (72717/500000)⟩, ⟨56, true, (46663/500000)⟩, ⟨46, true, (17991/100000)⟩, ⟨269, true, (37707/200000)⟩, ⟨236, true, (262587/1000000)⟩, ⟨67, true, (269/1600)⟩, ⟨57, true, (197997/1000000)⟩, ⟨47, true, (333517/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [77, 10, 27, 72, 75, 23, 52], ⟨279, true, (30379/250000)⟩⟩, ⟨.polynomial 71, [75, 11, 27, 73, 42, 24, 53], ⟨379, true, (4563/15625)⟩⟩, ⟨.polynomial 87, [34, 3, 70], ⟨35, true, (271253/500000)⟩⟩, ⟨.polynomial 72, [5, 4, 67], ⟨45, true, (91559/250000)⟩⟩, ⟨.polynomial 73, [11, 17, 65], ⟨14, true, (556361/1000000)⟩⟩, ⟨.polynomial 27, [11, 18, 16], ⟨15, true, (93793/200000)⟩⟩, ⟨.polynomial 74, [19, 11, 62], ⟨16, true, (390969/1000000)⟩⟩, ⟨.polynomial 28, [11, 77, 75], ⟨235, true, (448587/1000000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (448587/1000000)⟩, ⟨16, true, (390969/1000000)⟩, ⟨15, true, (93793/200000)⟩, ⟨14, true, (556361/1000000)⟩, ⟨45, true, (91559/250000)⟩, ⟨35, true, (271253/500000)⟩, ⟨379, true, (4563/15625)⟩, ⟨279, true, (30379/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [27, 78, 72], ⟨245, true, (336069/1000000)⟩⟩, ⟨.polynomial 88, [48, 21, 70], ⟨124, true, (2397/5000)⟩⟩, ⟨.polynomial 29, [29, 13, 69], ⟨249, true, (107901/250000)⟩⟩, ⟨.polynomial 30, [49, 23, 22], ⟨125, true, (471343/1000000)⟩⟩, ⟨.polynomial 31, [24, 49, 68], ⟨126, true, (190237/500000)⟩⟩, ⟨.polynomial 32, [25, 12, 23], ⟨129, true, (8391/25000)⟩⟩, ⟨.polynomial 33, [32, 79, 73], ⟨349, true, (328881/1000000)⟩⟩, ⟨.polynomial 34, [81, 23, 71], ⟨136, true, (200457/500000)⟩⟩]
def state25 : List Endpoint := [⟨136, true, (200457/500000)⟩, ⟨349, true, (328881/1000000)⟩, ⟨129, true, (8391/25000)⟩, ⟨126, true, (190237/500000)⟩, ⟨125, true, (471343/1000000)⟩, ⟨249, true, (107901/250000)⟩, ⟨124, true, (2397/5000)⟩, ⟨245, true, (336069/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [82, 14, 26], ⟨139, true, (19749/40000)⟩⟩, ⟨.polynomial 36, [81, 79, 17], ⟨145, true, (165717/500000)⟩⟩, ⟨.polynomial 38, [11, 68], ⟨69, true, (22533/100000)⟩⟩, ⟨.polynomial 39, [13], ⟨13, true, (93793/200000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (334283/500000)⟩⟩, ⟨.polynomial 40, [47], ⟨145, false, (11837/25000)⟩⟩, ⟨.polynomial 41, [36], ⟨135, false, (437393/500000)⟩⟩, ⟨.polynomial 41, [53], ⟨345, false, (59513/200000)⟩⟩]
def state26 : List Endpoint := [⟨345, false, (59513/200000)⟩, ⟨135, false, (437393/500000)⟩, ⟨145, false, (11837/25000)⟩, ⟨134, false, (334283/500000)⟩, ⟨13, true, (93793/200000)⟩, ⟨69, true, (22533/100000)⟩, ⟨145, true, (165717/500000)⟩, ⟨139, true, (19749/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [75, 83, 5, 26, 4, 3, 70], ⟨136, false, (55583/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [75, 35, 97, 38, 102, 15, 14], ⟨247, true, (38779/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [76, 36, 98, 39, 102, 14, 41], ⟨257, true, (121027/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [77, 37, 99, 40, 58, 14, 30], ⟨267, true, (50791/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [78, 38, 100, 41, 102, 54, 13], ⟨347, true, (174473/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [79, 39, 101, 42, 61, 13, 94], ⟨367, true, (112537/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [80, 40, 102, 43, 31, 30, 87], ⟨567, true, (104333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [80, 99, 101, 35, 17, 14, 89], ⟨169, true, (8623/50000)⟩⟩]
def state27 : List Endpoint := [⟨169, true, (8623/50000)⟩, ⟨567, true, (104333/1000000)⟩, ⟨367, true, (112537/500000)⟩, ⟨347, true, (174473/500000)⟩, ⟨267, true, (50791/250000)⟩, ⟨257, true, (121027/500000)⟩, ⟨247, true, (38779/125000)⟩, ⟨136, false, (55583/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨169, true, (8623/50000)⟩, ⟨567, true, (104333/1000000)⟩, ⟨367, true, (112537/500000)⟩, ⟨347, true, (174473/500000)⟩, ⟨267, true, (50791/250000)⟩, ⟨257, true, (121027/500000)⟩, ⟨247, true, (38779/125000)⟩, ⟨136, false, (55583/100000)⟩, ⟨345, false, (59513/200000)⟩, ⟨135, false, (437393/500000)⟩, ⟨145, false, (11837/25000)⟩, ⟨134, false, (334283/500000)⟩, ⟨13, true, (93793/200000)⟩, ⟨69, true, (22533/100000)⟩, ⟨145, true, (165717/500000)⟩, ⟨139, true, (19749/40000)⟩, ⟨349, true, (328881/1000000)⟩, ⟨126, true, (190237/500000)⟩, ⟨124, true, (2397/5000)⟩, ⟨245, true, (336069/1000000)⟩, ⟨235, true, (448587/1000000)⟩, ⟨16, true, (390969/1000000)⟩, ⟨14, true, (556361/1000000)⟩, ⟨45, true, (91559/250000)⟩, ⟨35, true, (271253/500000)⟩, ⟨379, true, (4563/15625)⟩, ⟨279, true, (30379/250000)⟩, ⟨156, true, (72717/500000)⟩, ⟨56, true, (46663/500000)⟩, ⟨67, true, (269/1600)⟩, ⟨57, true, (197997/1000000)⟩, ⟨345, true, (62607/500000)⟩, ⟨246, true, (150069/1000000)⟩, ⟨358, true, (120391/1000000)⟩, ⟨123, true, (270441/1000000)⟩, ⟨479, true, (82281/250000)⟩, ⟨149, true, (173543/500000)⟩, ⟨134, true, (13163/25000)⟩, ⟨135, true, (140487/200000)⟩, ⟨579, true, (123713/1000000)⟩, ⟨36, false, (1297/2000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 37, 38, 46, 51, 52, 54, 55, 56, 58, 62, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [44, 61, 67, 32, 26, 35, 39], ⟨679, true, (5999/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [12, 59, 64, 4, 76, 75, 73], ⟨27, true, (102413/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [13, 60, 65, 5, 73, 51], ⟨47, false, (504151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 61, 66, 6, 14], ⟨347, false, (241283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 62, 67, 7, 12, 14], ⟨457, false, (383147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 63, 68, 8, 43, 19], ⟨157, true, (71907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [17, 64, 69, 9, 21, 42], ⟨179, true, (116959/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [14, 60, 9, 70, 58, 47], ⟨37, false, (13691/25000)⟩⟩]
def state28 : List Endpoint := [⟨37, false, (13691/25000)⟩, ⟨179, true, (116959/1000000)⟩, ⟨157, true, (71907/500000)⟩, ⟨457, false, (383147/1000000)⟩, ⟨347, false, (241283/500000)⟩, ⟨47, false, (504151/1000000)⟩, ⟨27, true, (102413/1000000)⟩, ⟨679, true, (5999/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 61, 10, 71, 20, 29], ⟨17, true, (143881/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [16, 62, 11, 72, 43, 26], ⟨127, true, (108909/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 63, 12, 73, 74, 65, 64], ⟨579, true, (124121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [21, 38, 70, 72, 82, 35, 23], ⟨36, true, (5788/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,4, false⟩, [22, 39, 71, 73, 35, 34], ⟨46, true, (90607/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [23, 40, 72, 74, 32, 31], ⟨246, true, (40043/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [9, 15, 71, 75, 88, 87, 12], ⟨26, true, (33893/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [57, 15, 71, 74, 52, 31], ⟨346, true, (143539/1000000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (143539/1000000)⟩, ⟨26, true, (33893/250000)⟩, ⟨246, true, (40043/250000)⟩, ⟨46, true, (90607/500000)⟩, ⟨36, true, (5788/15625)⟩, ⟨579, true, (124121/1000000)⟩, ⟨127, true, (108909/1000000)⟩, ⟨17, true, (143881/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [17, 69], ⟨135, true, (704183/1000000)⟩⟩, ⟨.polynomial 76, [5, 45, 82], ⟨35, true, (278379/500000)⟩⟩, ⟨.polynomial 42, [5, 31, 74], ⟨49, true, (62443/125000)⟩⟩, ⟨.polynomial 43, [49, 10, 13], ⟨15, true, (121423/250000)⟩⟩, ⟨.polynomial 44, [11, 49, 73], ⟨16, true, (202503/500000)⟩⟩, ⟨.polynomial 45, [12, 90, 14], ⟨19, true, (4423/12500)⟩⟩, ⟨.polynomial 77, [8, 89, 83], ⟨245, true, (86543/250000)⟩⟩, ⟨.polynomial 46, [29, 13, 81], ⟨124, true, (512141/1000000)⟩⟩]
def state30 : List Endpoint := [⟨124, true, (512141/1000000)⟩, ⟨245, true, (86543/250000)⟩, ⟨19, true, (4423/12500)⟩, ⟨16, true, (202503/500000)⟩, ⟨15, true, (121423/250000)⟩, ⟨49, true, (62443/125000)⟩, ⟨35, true, (278379/500000)⟩, ⟨135, true, (704183/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [29, 14, 18], ⟨125, true, (494777/1000000)⟩⟩, ⟨.polynomial 49, [15, 29, 78], ⟨126, true, (405073/1000000)⟩⟩, ⟨.polynomial 50, [29, 89, 84], ⟨134, true, (267473/500000)⟩⟩, ⟨.polynomial 51, [11, 89, 83], ⟨349, true, (329539/1000000)⟩⟩, ⟨.polynomial 52, [91, 30, 81], ⟨136, true, (205537/500000)⟩⟩, ⟨.polynomial 78, [92, 54, 22], ⟨139, true, (501991/1000000)⟩⟩, ⟨.polynomial 54, [89, 86, 30], ⟨149, true, (17923/50000)⟩⟩, ⟨.polynomial 55, [88, 87, 30], ⟨479, true, (13439/40000)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (13439/40000)⟩, ⟨149, true, (17923/50000)⟩, ⟨139, true, (501991/1000000)⟩, ⟨136, true, (205537/500000)⟩, ⟨349, true, (329539/1000000)⟩, ⟨134, true, (267473/500000)⟩, ⟨126, true, (405073/1000000)⟩, ⟨125, true, (494777/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨479, true, (13439/40000)⟩, ⟨149, true, (17923/50000)⟩, ⟨139, true, (501991/1000000)⟩, ⟨136, true, (205537/500000)⟩, ⟨349, true, (329539/1000000)⟩, ⟨134, true, (267473/500000)⟩, ⟨126, true, (405073/1000000)⟩, ⟨125, true, (494777/1000000)⟩, ⟨124, true, (512141/1000000)⟩, ⟨245, true, (86543/250000)⟩, ⟨19, true, (4423/12500)⟩, ⟨16, true, (202503/500000)⟩, ⟨15, true, (121423/250000)⟩, ⟨49, true, (62443/125000)⟩, ⟨35, true, (278379/500000)⟩, ⟨135, true, (704183/1000000)⟩, ⟨26, true, (33893/250000)⟩, ⟨36, true, (5788/15625)⟩, ⟨579, true, (124121/1000000)⟩, ⟨37, false, (13691/25000)⟩, ⟨347, false, (241283/500000)⟩, ⟨47, false, (504151/1000000)⟩, ⟨679, true, (5999/40000)⟩, ⟨567, true, (104333/1000000)⟩, ⟨267, true, (50791/250000)⟩, ⟨257, true, (121027/500000)⟩, ⟨247, true, (38779/125000)⟩, ⟨136, false, (55583/100000)⟩, ⟨135, false, (437393/500000)⟩, ⟨145, false, (11837/25000)⟩, ⟨134, false, (334283/500000)⟩, ⟨13, true, (93793/200000)⟩, ⟨69, true, (22533/100000)⟩, ⟨145, true, (165717/500000)⟩, ⟨235, true, (448587/1000000)⟩, ⟨379, true, (4563/15625)⟩, ⟨345, true, (62607/500000)⟩, ⟨358, true, (120391/1000000)⟩, ⟨36, false, (1297/2000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28, 29, 31, 33, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 52, 57, 63, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 5, [73, 15, 31, 34, 50], ⟨123, true, (314731/1000000)⟩⟩, ⟨.polynomial 79, [32, 38, 69, 16, 51], ⟨138, true, (139131/1000000)⟩⟩, ⟨.polynomial 56, [16, 4, 33, 64, 30], ⟨39, true, (469061/1000000)⟩⟩, ⟨.polynomial 58, [39, 1, 67, 18, 33], ⟨358, true, (124011/1000000)⟩⟩, ⟨.polynomial 80, [13, 61, 12, 63, 33], ⟨246, true, (42147/250000)⟩⟩, ⟨.polynomial 8, [10, 59, 9, 62, 45], ⟨346, true, (18133/125000)⟩⟩, ⟨.polynomial 59, [20, 59, 18, 68, 34], ⟨59, true, (107047/500000)⟩⟩, ⟨.polynomial 9, [14, 70, 72, 22, 51], ⟨156, true, (148081/1000000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (148081/1000000)⟩, ⟨59, true, (107047/500000)⟩, ⟨346, true, (18133/125000)⟩, ⟨246, true, (42147/250000)⟩, ⟨358, true, (124011/1000000)⟩, ⟨39, true, (469061/1000000)⟩, ⟨138, true, (139131/1000000)⟩, ⟨123, true, (314731/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [42, 61, 15, 70, 36], ⟨259, true, (205491/1000000)⟩⟩, ⟨.polynomial 81, [24, 67, 5, 42, 48], ⟨345, true, (63971/500000)⟩⟩, ⟨.polynomial 60, [41, 61, 21, 71, 37], ⟨17, true, (14623/100000)⟩⟩, ⟨.polynomial 82, [10, 62, 17, 72, 38], ⟨127, true, (24087/200000)⟩⟩, ⟨.polynomial 61, [27, 68, 73, 45, 42], ⟨157, true, (72029/500000)⟩⟩, ⟨.polynomial 83, [74, 13, 48, 69, 33], ⟨179, true, (121029/1000000)⟩⟩, ⟨.polynomial 19, [17, 81, 65, 11, 75, 46, 59], ⟨367, true, (237209/1000000)⟩⟩, ⟨.polynomial 66, [15, 46, 82, 20, 28, 76, 56], ⟨47, true, (367779/1000000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (367779/1000000)⟩, ⟨367, true, (237209/1000000)⟩, ⟨179, true, (121029/1000000)⟩, ⟨157, true, (72029/500000)⟩, ⟨127, true, (24087/200000)⟩, ⟨17, true, (14623/100000)⟩, ⟨345, true, (63971/500000)⟩, ⟨259, true, (205491/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 66, [16, 47, 83, 21, 29, 77, 37], ⟨139, true, (503357/1000000)⟩⟩, ⟨.polynomial 67, [35, 48, 84, 32, 10, 78, 58], ⟨57, true, (208127/1000000)⟩⟩, ⟨.polynomial 68, [40, 49, 85, 21, 50, 79, 59], ⟨67, true, (46927/250000)⟩⟩, ⟨.polynomial 22, [53, 76, 82, 27, 84, 24, 48], ⟨236, true, (293777/1000000)⟩⟩, ⟨.polynomial 23, [85, 21, 72, 28, 11, 77, 49], ⟨269, true, (211363/1000000)⟩⟩, ⟨.polynomial 84, [52, 75, 31, 15, 18, 78, 62], ⟨46, true, (10041/50000)⟩⟩, ⟨.polynomial 85, [95, 14, 53, 87, 92, 85, 65], ⟨56, true, (100053/1000000)⟩⟩, ⟨.polynomial 86, [28, 46, 79, 86, 84, 82, 43], ⟨156, true, (151503/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (151503/1000000)⟩, ⟨56, true, (100053/1000000)⟩, ⟨46, true, (10041/50000)⟩, ⟨269, true, (211363/1000000)⟩, ⟨236, true, (293777/1000000)⟩, ⟨67, true, (46927/250000)⟩, ⟨57, true, (208127/1000000)⟩, ⟨139, true, (503357/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [96, 10, 32, 91, 94, 24, 71], ⟨279, true, (130573/1000000)⟩⟩, ⟨.polynomial 71, [94, 11, 30, 92, 56, 25, 72], ⟨379, true, (160393/500000)⟩⟩, ⟨.polynomial 89, [45, 10, 46], ⟨34, false, (662427/1000000)⟩⟩, ⟨.polynomial 87, [44, 4, 90], ⟨35, true, (112697/200000)⟩⟩, ⟨.polynomial 90, [59, 73, 11], ⟨39, true, (107783/200000)⟩⟩, ⟨.polynomial 27, [11, 18, 16], ⟨15, true, (99683/200000)⟩⟩, ⟨.polynomial 74, [19, 11, 81], ⟨16, true, (213469/500000)⟩⟩, ⟨.polynomial 28, [11, 96, 94], ⟨235, true, (479777/1000000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (479777/1000000)⟩, ⟨16, true, (213469/500000)⟩, ⟨15, true, (99683/200000)⟩, ⟨39, true, (107783/200000)⟩, ⟨35, true, (112697/200000)⟩, ⟨34, false, (662427/1000000)⟩, ⟨379, true, (160393/500000)⟩, ⟨279, true, (130573/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨235, true, (479777/1000000)⟩, ⟨16, true, (213469/500000)⟩, ⟨15, true, (99683/200000)⟩, ⟨39, true, (107783/200000)⟩, ⟨35, true, (112697/200000)⟩, ⟨34, false, (662427/1000000)⟩, ⟨379, true, (160393/500000)⟩, ⟨279, true, (130573/1000000)⟩, ⟨156, true, (151503/1000000)⟩, ⟨56, true, (100053/1000000)⟩, ⟨46, true, (10041/50000)⟩, ⟨269, true, (211363/1000000)⟩, ⟨236, true, (293777/1000000)⟩, ⟨67, true, (46927/250000)⟩, ⟨57, true, (208127/1000000)⟩, ⟨367, true, (237209/1000000)⟩, ⟨179, true, (121029/1000000)⟩, ⟨157, true, (72029/500000)⟩, ⟨127, true, (24087/200000)⟩, ⟨17, true, (14623/100000)⟩, ⟨345, true, (63971/500000)⟩, ⟨259, true, (205491/1000000)⟩, ⟨346, true, (18133/125000)⟩, ⟨246, true, (42147/250000)⟩, ⟨123, true, (314731/1000000)⟩, ⟨479, true, (13439/40000)⟩, ⟨149, true, (17923/50000)⟩, ⟨134, true, (267473/500000)⟩, ⟨135, true, (704183/1000000)⟩, ⟨26, true, (33893/250000)⟩, ⟨36, true, (5788/15625)⟩, ⟨579, true, (124121/1000000)⟩, ⟨267, true, (50791/250000)⟩, ⟨257, true, (121027/500000)⟩, ⟨247, true, (38779/125000)⟩, ⟨36, false, (1297/2000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 26, 27, 31, 32, 33, 37, 47, 48, 49, 50, 56, 57, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 88, [34, 18, 53], ⟨124, true, (523667/1000000)⟩⟩, ⟨.polynomial 29, [24, 12, 52], ⟨249, true, (472951/1000000)⟩⟩, ⟨.polynomial 30, [35, 20, 19], ⟨125, true, (506547/1000000)⟩⟩, ⟨.polynomial 31, [21, 35, 51], ⟨126, true, (416599/1000000)⟩⟩, ⟨.polynomial 32, [22, 11, 20], ⟨129, true, (372037/1000000)⟩⟩, ⟨.polynomial 33, [27, 62, 56], ⟨349, true, (41383/125000)⟩⟩, ⟨.polynomial 34, [64, 21, 54], ⟨136, true, (423209/1000000)⟩⟩, ⟨.polynomial 35, [65, 13, 23], ⟨139, true, (106963/200000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (106963/200000)⟩, ⟨136, true, (423209/1000000)⟩, ⟨349, true, (41383/125000)⟩, ⟨129, true, (372037/1000000)⟩, ⟨126, true, (416599/1000000)⟩, ⟨125, true, (506547/1000000)⟩, ⟨249, true, (472951/1000000)⟩, ⟨124, true, (523667/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 36, [64, 62, 16], ⟨145, true, (337503/1000000)⟩⟩, ⟨.polynomial 38, [10, 51], ⟨69, true, (12303/50000)⟩⟩, ⟨.polynomial 39, [12], ⟨13, true, (99683/200000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (662497/1000000)⟩⟩, ⟨.polynomial 40, [39], ⟨145, false, (232527/500000)⟩⟩, ⟨.polynomial 41, [33], ⟨135, false, (436029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [57, 65, 4, 24, 3, 2, 52], ⟨136, false, (275129/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [57, 31, 79, 34, 84, 14, 13], ⟨247, true, (85981/250000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (85981/250000)⟩, ⟨136, false, (275129/500000)⟩, ⟨135, false, (436029/500000)⟩, ⟨145, false, (232527/500000)⟩, ⟨134, false, (662497/1000000)⟩, ⟨13, true, (99683/200000)⟩, ⟨69, true, (12303/50000)⟩, ⟨145, true, (337503/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [58, 32, 80, 35, 84, 13, 37], ⟨257, true, (127917/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [59, 33, 81, 36, 46, 13, 28], ⟨267, true, (110723/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [60, 34, 82, 37, 84, 45, 12], ⟨347, true, (353229/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [61, 35, 83, 38, 49, 12, 76], ⟨367, true, (241329/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [62, 36, 84, 39, 29, 28, 69], ⟨567, true, (107523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [62, 81, 83, 33, 16, 13, 71], ⟨169, true, (18203/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [61, 78, 84, 45, 29, 47, 53], ⟨679, true, (19193/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [11, 76, 81, 4, 93, 92, 90], ⟨27, true, (102499/1000000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (102499/1000000)⟩, ⟨679, true, (19193/125000)⟩, ⟨169, true, (18203/100000)⟩, ⟨567, true, (107523/1000000)⟩, ⟨367, true, (241329/1000000)⟩, ⟨347, true, (353229/1000000)⟩, ⟨267, true, (110723/500000)⟩, ⟨257, true, (127917/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [12, 77, 82, 5, 12], ⟨347, false, (476497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 78, 83, 6, 53, 16], ⟨157, true, (146229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [14, 79, 84, 7, 18, 52], ⟨179, true, (31349/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [12, 75, 7, 85, 73, 62], ⟨37, false, (273251/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 76, 8, 86, 17, 29], ⟨17, true, (31279/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [14, 77, 9, 87, 53, 25], ⟨127, true, (123603/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [15, 78, 10, 88, 68, 87], ⟨379, false, (220523/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 79, 11, 89, 90, 81, 80], ⟨579, true, (31109/250000)⟩⟩]
def state39 : List Endpoint := [⟨579, true, (31109/250000)⟩, ⟨379, false, (220523/500000)⟩, ⟨127, true, (123603/1000000)⟩, ⟨17, true, (31279/200000)⟩, ⟨37, false, (273251/500000)⟩, ⟨179, true, (31349/250000)⟩, ⟨157, true, (146229/1000000)⟩, ⟨347, false, (476497/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨579, true, (31109/250000)⟩, ⟨379, false, (220523/500000)⟩, ⟨127, true, (123603/1000000)⟩, ⟨17, true, (31279/200000)⟩, ⟨37, false, (273251/500000)⟩, ⟨179, true, (31349/250000)⟩, ⟨157, true, (146229/1000000)⟩, ⟨347, false, (476497/1000000)⟩, ⟨27, true, (102499/1000000)⟩, ⟨679, true, (19193/125000)⟩, ⟨169, true, (18203/100000)⟩, ⟨567, true, (107523/1000000)⟩, ⟨367, true, (241329/1000000)⟩, ⟨347, true, (353229/1000000)⟩, ⟨267, true, (110723/500000)⟩, ⟨257, true, (127917/500000)⟩, ⟨247, true, (85981/250000)⟩, ⟨136, false, (275129/500000)⟩, ⟨135, false, (436029/500000)⟩, ⟨145, false, (232527/500000)⟩, ⟨134, false, (662497/1000000)⟩, ⟨13, true, (99683/200000)⟩, ⟨69, true, (12303/50000)⟩, ⟨145, true, (337503/1000000)⟩, ⟨349, true, (41383/125000)⟩, ⟨235, true, (479777/1000000)⟩, ⟨39, true, (107783/200000)⟩, ⟨35, true, (112697/200000)⟩, ⟨34, false, (662427/1000000)⟩, ⟨379, true, (160393/500000)⟩, ⟨156, true, (151503/1000000)⟩, ⟨56, true, (100053/1000000)⟩, ⟨46, true, (10041/50000)⟩, ⟨67, true, (46927/250000)⟩, ⟨57, true, (208127/1000000)⟩, ⟨345, true, (63971/500000)⟩, ⟨134, true, (267473/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 32, 35, 36, 37, 38, 40, 41, 42, 45, 46, 52, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [19, 30, 54, 56, 66, 27, 21], ⟨36, true, (191051/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [39, 11, 52, 55, 37, 25], ⟨346, true, (3633/25000)⟩⟩, ⟨.polynomial 0, [13, 50], ⟨135, true, (707373/1000000)⟩⟩, ⟨.polynomial 76, [2, 34, 63], ⟨35, true, (115031/200000)⟩⟩, ⟨.polynomial 42, [36, 26, 55], ⟨49, true, (13497/25000)⟩⟩, ⟨.polynomial 43, [39, 8, 11], ⟨15, true, (510751/1000000)⟩⟩, ⟨.polynomial 44, [9, 39, 54], ⟨16, true, (437103/1000000)⟩⟩, ⟨.polynomial 45, [10, 71, 12], ⟨19, true, (374791/1000000)⟩⟩]
def state40 : List Endpoint := [⟨19, true, (374791/1000000)⟩, ⟨16, true, (437103/1000000)⟩, ⟨15, true, (510751/1000000)⟩, ⟨49, true, (13497/25000)⟩, ⟨35, true, (115031/200000)⟩, ⟨135, true, (707373/1000000)⟩, ⟨346, true, (3633/25000)⟩, ⟨36, true, (191051/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 45, [51, 72, 13], ⟨17, false, (215011/1000000)⟩⟩, ⟨.polynomial 45, [52, 12, 14], ⟨79, false, (2369/15625)⟩⟩, ⟨.polynomial 46, [26, 12, 63], ⟨124, true, (560527/1000000)⟩⟩, ⟨.polynomial 48, [26, 13, 17], ⟨125, true, (262833/500000)⟩⟩, ⟨.polynomial 49, [14, 26, 60], ⟨126, true, (438049/1000000)⟩⟩, ⟨.polynomial 50, [26, 71, 66], ⟨134, true, (539229/1000000)⟩⟩, ⟨.polynomial 51, [12, 71, 65], ⟨349, true, (8283/25000)⟩⟩, ⟨.polynomial 52, [73, 27, 63], ⟨136, true, (427329/1000000)⟩⟩]
def state41 : List Endpoint := [⟨136, true, (427329/1000000)⟩, ⟨349, true, (8283/25000)⟩, ⟨134, true, (539229/1000000)⟩, ⟨126, true, (438049/1000000)⟩, ⟨125, true, (262833/500000)⟩, ⟨124, true, (560527/1000000)⟩, ⟨79, false, (2369/15625)⟩, ⟨17, false, (215011/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 78, [74, 45, 21], ⟨139, true, (269591/500000)⟩⟩, ⟨.polynomial 54, [71, 68, 27], ⟨149, true, (36803/100000)⟩⟩, ⟨.polynomial 55, [70, 69, 27], ⟨479, true, (42443/125000)⟩⟩, ⟨.polynomial 3, [87, 11, 86, 14, 64], ⟨29, true, (146651/1000000)⟩⟩, ⟨.polynomial 5, [89, 17, 41, 45, 67], ⟨123, true, (173939/500000)⟩⟩, ⟨.polynomial 91, [42, 82, 86, 7, 49], ⟨138, true, (145677/1000000)⟩⟩, ⟨.polynomial 92, [47, 5, 1, 81, 40], ⟨239, true, (407937/1000000)⟩⟩, ⟨.polynomial 58, [58, 1, 84, 20, 43], ⟨358, true, (15929/125000)⟩⟩]
def state42 : List Endpoint := [⟨358, true, (15929/125000)⟩, ⟨239, true, (407937/1000000)⟩, ⟨138, true, (145677/1000000)⟩, ⟨123, true, (173939/500000)⟩, ⟨29, true, (146651/1000000)⟩, ⟨479, true, (42443/125000)⟩, ⟨149, true, (36803/100000)⟩, ⟨139, true, (269591/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 8, [10, 75, 9, 78, 62], ⟨346, true, (146081/1000000)⟩⟩, ⟨.polynomial 59, [21, 75, 19, 84, 43], ⟨59, true, (224743/1000000)⟩⟩, ⟨.polynomial 9, [14, 86, 88, 23, 68], ⟨156, true, (15229/100000)⟩⟩, ⟨.polynomial 10, [52, 77, 15, 86, 45], ⟨259, true, (219343/1000000)⟩⟩, ⟨.polynomial 81, [25, 83, 4, 51, 65], ⟨345, true, (130587/1000000)⟩⟩, ⟨.polynomial 60, [50, 77, 22, 87, 46], ⟨17, true, (158113/1000000)⟩⟩, ⟨.polynomial 82, [9, 78, 17, 88, 47], ⟨127, true, (13283/100000)⟩⟩, ⟨.polynomial 61, [28, 84, 89, 54, 51], ⟨157, true, (146677/1000000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (146677/1000000)⟩, ⟨127, true, (13283/100000)⟩, ⟨17, true, (158113/1000000)⟩, ⟨345, true, (130587/1000000)⟩, ⟨259, true, (219343/1000000)⟩, ⟨156, true, (15229/100000)⟩, ⟨59, true, (224743/1000000)⟩, ⟨346, true, (146081/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨157, true, (146677/1000000)⟩, ⟨127, true, (13283/100000)⟩, ⟨17, true, (158113/1000000)⟩, ⟨345, true, (130587/1000000)⟩, ⟨259, true, (219343/1000000)⟩, ⟨156, true, (15229/100000)⟩, ⟨59, true, (224743/1000000)⟩, ⟨346, true, (146081/1000000)⟩, ⟨239, true, (407937/1000000)⟩, ⟨138, true, (145677/1000000)⟩, ⟨123, true, (173939/500000)⟩, ⟨29, true, (146651/1000000)⟩, ⟨479, true, (42443/125000)⟩, ⟨149, true, (36803/100000)⟩, ⟨139, true, (269591/500000)⟩, ⟨136, true, (427329/1000000)⟩, ⟨134, true, (539229/1000000)⟩, ⟨124, true, (560527/1000000)⟩, ⟨79, false, (2369/15625)⟩, ⟨17, false, (215011/1000000)⟩, ⟨19, true, (374791/1000000)⟩, ⟨49, true, (13497/25000)⟩, ⟨135, true, (707373/1000000)⟩, ⟨36, true, (191051/500000)⟩, ⟨579, true, (31109/250000)⟩, ⟨379, false, (220523/500000)⟩, ⟨37, false, (273251/500000)⟩, ⟨347, false, (476497/1000000)⟩, ⟨27, true, (102499/1000000)⟩, ⟨679, true, (19193/125000)⟩, ⟨267, true, (110723/500000)⟩, ⟨247, true, (85981/250000)⟩, ⟨145, false, (232527/500000)⟩, ⟨13, true, (99683/200000)⟩, ⟨69, true, (12303/50000)⟩, ⟨235, true, (479777/1000000)⟩, ⟨39, true, (107783/200000)⟩, ⟨379, true, (160393/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 27, 29, 31, 32, 33, 36, 39, 40, 41, 46, 48, 51, 53, 54, 57, 58, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 83, [59, 12, 37, 54, 27], ⟨179, true, (128879/1000000)⟩⟩, ⟨.polynomial 19, [16, 66, 50, 37, 60, 35, 45], ⟨367, true, (52027/200000)⟩⟩, ⟨.polynomial 93, [4, 10, 1, 71, 67, 12, 46], ⟨237, true, (251123/1000000)⟩⟩, ⟨.polynomial 66, [15, 36, 68, 19, 24, 62, 43], ⟨47, true, (390711/1000000)⟩⟩, ⟨.polynomial 67, [28, 37, 69, 26, 10, 63, 44], ⟨57, true, (107759/500000)⟩⟩, ⟨.polynomial 68, [34, 38, 70, 20, 39, 64, 45], ⟨67, true, (25209/125000)⟩⟩, ⟨.polynomial 69, [34, 19, 71, 23, 17, 60, 52], ⟨279, true, (137439/1000000)⟩⟩, ⟨.polynomial 22, [42, 62, 68, 24, 70, 23, 39], ⟨236, true, (315869/1000000)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (315869/1000000)⟩, ⟨279, true, (137439/1000000)⟩, ⟨67, true, (25209/125000)⟩, ⟨57, true, (107759/500000)⟩, ⟨47, true, (390711/1000000)⟩, ⟨237, true, (251123/1000000)⟩, ⟨367, true, (52027/200000)⟩, ⟨179, true, (128879/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [71, 21, 58, 25, 12, 63, 40], ⟨269, true, (229553/1000000)⟩⟩, ⟨.polynomial 84, [42, 61, 29, 16, 45, 64, 49], ⟨46, true, (219161/1000000)⟩⟩, ⟨.polynomial 94, [7, 62, 3, 17, 18, 63, 35], ⟨246, true, (46123/250000)⟩⟩, ⟨.polynomial 85, [80, 16, 44, 74, 78, 72, 53], ⟨56, true, (26199/250000)⟩⟩, ⟨.polynomial 95, [45, 62, 26, 0, 32, 73, 59], ⟨156, true, (82037/500000)⟩⟩, ⟨.polynomial 25, [81, 12, 30, 78, 80, 25, 59], ⟨279, true, (27733/200000)⟩⟩, ⟨.polynomial 71, [80, 13, 30, 79, 47, 26, 60], ⟨379, true, (339767/1000000)⟩⟩, ⟨.polynomial 96, [48, 61, 31], ⟨34, true, (56931/200000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (56931/200000)⟩, ⟨379, true, (339767/1000000)⟩, ⟨279, true, (27733/200000)⟩, ⟨156, true, (82037/500000)⟩, ⟨56, true, (26199/250000)⟩, ⟨246, true, (46123/250000)⟩, ⟨46, true, (219161/1000000)⟩, ⟨269, true, (229553/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 89, [42, 12, 43], ⟨34, false, (19759/31250)⟩⟩, ⟨.polynomial 87, [40, 5, 78], ⟨35, true, (289949/500000)⟩⟩, ⟨.polynomial 97, [51, 37, 77], ⟨37, true, (94101/250000)⟩⟩, ⟨.polynomial 90, [52, 63, 33], ⟨39, true, (60419/100000)⟩⟩, ⟨.polynomial 98, [16, 38, 32], ⟨49, true, (578639/1000000)⟩⟩, ⟨.polynomial 27, [16, 23, 21], ⟨15, true, (130077/250000)⟩⟩, ⟨.polynomial 74, [24, 16, 71], ⟨16, true, (90557/200000)⟩⟩, ⟨.polynomial 28, [15, 86, 84], ⟨235, true, (501869/1000000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (501869/1000000)⟩, ⟨16, true, (90557/200000)⟩, ⟨15, true, (130077/250000)⟩, ⟨49, true, (578639/1000000)⟩, ⟨39, true, (60419/100000)⟩, ⟨37, true, (94101/250000)⟩, ⟨35, true, (289949/500000)⟩, ⟨34, false, (19759/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 88, [55, 25, 78], ⟨124, true, (284877/500000)⟩⟩, ⟨.polynomial 29, [14, 16, 77], ⟨249, true, (101409/200000)⟩⟩, ⟨.polynomial 31, [27, 56, 75], ⟨126, true, (111819/250000)⟩⟩, ⟨.polynomial 32, [28, 13, 26], ⟨129, true, (200187/500000)⟩⟩, ⟨.polynomial 33, [35, 86, 80], ⟨349, true, (332081/1000000)⟩⟩, ⟨.polynomial 34, [88, 27, 78], ⟨136, true, (89227/200000)⟩⟩, ⟨.polynomial 35, [89, 15, 29], ⟨139, true, (280823/500000)⟩⟩, ⟨.polynomial 36, [88, 86, 18], ⟨145, true, (175037/500000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (175037/500000)⟩, ⟨139, true, (280823/500000)⟩, ⟨136, true, (89227/200000)⟩, ⟨349, true, (332081/1000000)⟩, ⟨129, true, (200187/500000)⟩, ⟨126, true, (111819/250000)⟩, ⟨249, true, (101409/200000)⟩, ⟨124, true, (284877/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨145, true, (175037/500000)⟩, ⟨139, true, (280823/500000)⟩, ⟨136, true, (89227/200000)⟩, ⟨349, true, (332081/1000000)⟩, ⟨129, true, (200187/500000)⟩, ⟨126, true, (111819/250000)⟩, ⟨249, true, (101409/200000)⟩, ⟨124, true, (284877/500000)⟩, ⟨235, true, (501869/1000000)⟩, ⟨16, true, (90557/200000)⟩, ⟨15, true, (130077/250000)⟩, ⟨49, true, (578639/1000000)⟩, ⟨39, true, (60419/100000)⟩, ⟨37, true, (94101/250000)⟩, ⟨35, true, (289949/500000)⟩, ⟨34, false, (19759/31250)⟩, ⟨34, true, (56931/200000)⟩, ⟨379, true, (339767/1000000)⟩, ⟨279, true, (27733/200000)⟩, ⟨156, true, (82037/500000)⟩, ⟨56, true, (26199/250000)⟩, ⟨246, true, (46123/250000)⟩, ⟨46, true, (219161/1000000)⟩, ⟨236, true, (315869/1000000)⟩, ⟨67, true, (25209/125000)⟩, ⟨367, true, (52027/200000)⟩, ⟨179, true, (128879/1000000)⟩, ⟨17, true, (158113/1000000)⟩, ⟨345, true, (130587/1000000)⟩, ⟨138, true, (145677/1000000)⟩, ⟨123, true, (173939/500000)⟩, ⟨479, true, (42443/125000)⟩, ⟨149, true, (36803/100000)⟩, ⟨134, true, (539229/1000000)⟩, ⟨579, true, (31109/250000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 30, 31, 34, 35, 41, 42, 44, 45, 48, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [9, 41], ⟨69, true, (260957/1000000)⟩⟩, ⟨.polynomial 39, [11], ⟨13, true, (130077/250000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (324963/500000)⟩⟩, ⟨.polynomial 40, [36], ⟨145, false, (460771/1000000)⟩⟩, ⟨.polynomial 41, [32], ⟨135, false, (869413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [47, 54, 4, 27, 3, 2, 42], ⟨136, false, (135859/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [47, 32, 68, 33, 70, 13, 12], ⟨247, true, (374813/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [48, 33, 69, 34, 23, 40, 10], ⟨347, true, (356583/1000000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (356583/1000000)⟩, ⟨247, true, (374813/1000000)⟩, ⟨136, false, (135859/250000)⟩, ⟨135, false, (869413/1000000)⟩, ⟨145, false, (460771/1000000)⟩, ⟨134, false, (324963/500000)⟩, ⟨13, true, (130077/250000)⟩, ⟨69, true, (260957/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [49, 34, 70, 35, 28, 27, 55], ⟨567, true, (55879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [49, 67, 69, 32, 13, 10, 57], ⟨169, true, (47211/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [48, 64, 70, 31, 28, 41, 44], ⟨679, true, (77673/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 62, 67, 3, 76, 75, 74], ⟨27, true, (102683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [9, 63, 68, 4, 9], ⟨347, false, (231963/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [10, 64, 69, 5, 14, 45], ⟨179, true, (13303/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 60, 39, 70, 12, 23], ⟨17, true, (2602/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 61, 40, 71, 45, 20], ⟨127, true, (136077/1000000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (136077/1000000)⟩, ⟨17, true, (2602/15625)⟩, ⟨179, true, (13303/100000)⟩, ⟨347, false, (231963/500000)⟩, ⟨27, true, (102683/1000000)⟩, ⟨679, true, (77673/500000)⟩, ⟨169, true, (47211/250000)⟩, ⟨567, true, (55879/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [10, 62, 41, 72, 53, 71], ⟨379, false, (437921/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 63, 42, 73, 74, 65, 64], ⟨579, true, (12483/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [14, 37, 70, 72, 34, 32, 16], ⟨36, true, (6122/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [55, 9, 68, 71, 52, 22], ⟨346, true, (146209/1000000)⟩⟩, ⟨.polynomial 0, [11, 66], ⟨135, true, (88951/125000)⟩⟩, ⟨.polynomial 99, [64, 6, 72], ⟨47, false, (493461/1000000)⟩⟩, ⟨.polynomial 44, [7, 46, 68], ⟨16, true, (1153/2500)⟩⟩, ⟨.polynomial 45, [8, 85, 9], ⟨19, true, (196279/500000)⟩⟩]
def state50 : List Endpoint := [⟨19, true, (196279/500000)⟩, ⟨16, true, (1153/2500)⟩, ⟨47, false, (493461/1000000)⟩, ⟨135, true, (88951/125000)⟩, ⟨346, true, (146209/1000000)⟩, ⟨36, true, (6122/15625)⟩, ⟨579, true, (12483/100000)⟩, ⟨379, false, (437921/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [65, 86, 10], ⟨17, false, (207377/1000000)⟩⟩, ⟨.polynomial 45, [66, 10, 11], ⟨79, false, (133849/1000000)⟩⟩, ⟨.polynomial 46, [19, 10, 77], ⟨124, true, (60389/100000)⟩⟩, ⟨.polynomial 50, [19, 83, 78], ⟨134, true, (542583/1000000)⟩⟩, ⟨.polynomial 51, [8, 83, 77], ⟨349, true, (332209/1000000)⟩⟩, ⟨.polynomial 100, [87, 54, 20], ⟨357, true, (464893/1000000)⟩⟩, ⟨.polynomial 78, [86, 47, 16], ⟨139, true, (565797/1000000)⟩⟩, ⟨.polynomial 101, [85, 81, 22], ⟨457, true, (148879/500000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (148879/500000)⟩, ⟨139, true, (565797/1000000)⟩, ⟨357, true, (464893/1000000)⟩, ⟨349, true, (332209/1000000)⟩, ⟨134, true, (542583/1000000)⟩, ⟨124, true, (60389/100000)⟩, ⟨79, false, (133849/1000000)⟩, ⟨17, false, (207377/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨457, true, (148879/500000)⟩, ⟨139, true, (565797/1000000)⟩, ⟨357, true, (464893/1000000)⟩, ⟨349, true, (332209/1000000)⟩, ⟨134, true, (542583/1000000)⟩, ⟨124, true, (60389/100000)⟩, ⟨79, false, (133849/1000000)⟩, ⟨17, false, (207377/1000000)⟩, ⟨19, true, (196279/500000)⟩, ⟨16, true, (1153/2500)⟩, ⟨47, false, (493461/1000000)⟩, ⟨135, true, (88951/125000)⟩, ⟨36, true, (6122/15625)⟩, ⟨579, true, (12483/100000)⟩, ⟨379, false, (437921/1000000)⟩, ⟨347, false, (231963/500000)⟩, ⟨27, true, (102683/1000000)⟩, ⟨679, true, (77673/500000)⟩, ⟨169, true, (47211/250000)⟩, ⟨136, false, (135859/250000)⟩, ⟨135, false, (869413/1000000)⟩, ⟨134, false, (324963/500000)⟩, ⟨13, true, (130077/250000)⟩, ⟨69, true, (260957/1000000)⟩, ⟨145, true, (175037/500000)⟩, ⟨136, true, (89227/200000)⟩, ⟨235, true, (501869/1000000)⟩, ⟨49, true, (578639/1000000)⟩, ⟨39, true, (60419/100000)⟩, ⟨37, true, (94101/250000)⟩, ⟨34, false, (19759/31250)⟩, ⟨34, true, (56931/200000)⟩, ⟨379, true, (339767/1000000)⟩, ⟨156, true, (82037/500000)⟩, ⟨345, true, (130587/1000000)⟩, ⟨138, true, (145677/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 20, 21, 22, 26, 27, 29, 30, 31, 32, 34, 40, 43, 44, 45, 47, 48, 49, 51, 60, 61, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [52, 49, 18], ⟨149, true, (93711/250000)⟩⟩, ⟨.polynomial 55, [51, 50, 18], ⟨479, true, (170673/500000)⟩⟩, ⟨.polynomial 3, [66, 10, 65, 29, 45], ⟨29, true, (155229/1000000)⟩⟩, ⟨.polynomial 5, [68, 14, 25, 29, 48], ⟨123, true, (186713/500000)⟩⟩, ⟨.polynomial 102, [69, 39, 26, 65, 44], ⟨38, true, (23461/250000)⟩⟩, ⟨.polynomial 91, [27, 64, 0, 9, 35], ⟨138, true, (157059/1000000)⟩⟩, ⟨.polynomial 92, [32, 7, 2, 63, 26], ⟨239, true, (446441/1000000)⟩⟩, ⟨.polynomial 58, [41, 1, 66, 18, 28], ⟨358, true, (133383/1000000)⟩⟩]
def state52 : List Endpoint := [⟨358, true, (133383/1000000)⟩, ⟨239, true, (446441/1000000)⟩, ⟨138, true, (157059/1000000)⟩, ⟨38, true, (23461/250000)⟩, ⟨123, true, (186713/500000)⟩, ⟨29, true, (155229/1000000)⟩, ⟨479, true, (170673/500000)⟩, ⟨149, true, (93711/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 8, [12, 57, 11, 60, 45], ⟨346, true, (146793/1000000)⟩⟩, ⟨.polynomial 81, [20, 62, 1, 33, 45], ⟨345, true, (33871/250000)⟩⟩, ⟨.polynomial 60, [32, 56, 19, 66, 29], ⟨17, true, (5249/31250)⟩⟩, ⟨.polynomial 103, [13, 62, 67, 11, 26], ⟨157, true, (152883/1000000)⟩⟩, ⟨.polynomial 83, [68, 10, 44, 63, 27], ⟨179, true, (136537/1000000)⟩⟩, ⟨.polynomial 14, [41, 61, 21, 70, 51], ⟨59, true, (60041/250000)⟩⟩, ⟨.polynomial 104, [18, 76, 65, 42, 70, 41, 55], ⟨347, true, (370237/1000000)⟩⟩, ⟨.polynomial 19, [40, 77, 61, 43, 71, 38, 56], ⟨367, true, (281373/1000000)⟩⟩]
def state53 : List Endpoint := [⟨367, true, (281373/1000000)⟩, ⟨347, true, (370237/1000000)⟩, ⟨59, true, (60041/250000)⟩, ⟨179, true, (136537/1000000)⟩, ⟨157, true, (152883/1000000)⟩, ⟨17, true, (5249/31250)⟩, ⟨345, true, (33871/250000)⟩, ⟨346, true, (146793/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 93, [5, 9, 3, 81, 78, 12, 57], ⟨237, true, (282447/1000000)⟩⟩, ⟨.polynomial 66, [15, 39, 79, 21, 44, 73, 55], ⟨47, true, (408519/1000000)⟩⟩, ⟨.polynomial 66, [16, 40, 80, 22, 45, 74, 28], ⟨139, true, (571227/1000000)⟩⟩, ⟨.polynomial 66, [29, 57, 81, 23, 46, 75, 41], ⟨479, false, (45399/100000)⟩⟩, ⟨.polynomial 67, [33, 42, 82, 31, 6, 76, 58], ⟨57, true, (55603/250000)⟩⟩, ⟨.polynomial 68, [38, 43, 83, 46, 44, 77, 59], ⟨67, true, (42489/200000)⟩⟩, ⟨.polynomial 69, [38, 21, 84, 27, 19, 73, 65], ⟨279, true, (144873/1000000)⟩⟩, ⟨.polynomial 105, [52, 72, 85, 14, 51, 73, 37], ⟨46, true, (239419/1000000)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (239419/1000000)⟩, ⟨279, true, (144873/1000000)⟩, ⟨67, true, (42489/200000)⟩, ⟨57, true, (55603/250000)⟩, ⟨479, false, (45399/100000)⟩, ⟨139, true, (571227/1000000)⟩, ⟨47, true, (408519/1000000)⟩, ⟨237, true, (282447/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨46, true, (239419/1000000)⟩, ⟨279, true, (144873/1000000)⟩, ⟨67, true, (42489/200000)⟩, ⟨57, true, (55603/250000)⟩, ⟨479, false, (45399/100000)⟩, ⟨139, true, (571227/1000000)⟩, ⟨47, true, (408519/1000000)⟩, ⟨237, true, (282447/1000000)⟩, ⟨367, true, (281373/1000000)⟩, ⟨347, true, (370237/1000000)⟩, ⟨179, true, (136537/1000000)⟩, ⟨157, true, (152883/1000000)⟩, ⟨17, true, (5249/31250)⟩, ⟨345, true, (33871/250000)⟩, ⟨346, true, (146793/1000000)⟩, ⟨239, true, (446441/1000000)⟩, ⟨479, true, (170673/500000)⟩, ⟨149, true, (93711/250000)⟩, ⟨134, true, (542583/1000000)⟩, ⟨124, true, (60389/100000)⟩, ⟨79, false, (133849/1000000)⟩, ⟨17, false, (207377/1000000)⟩, ⟨19, true, (196279/500000)⟩, ⟨36, true, (6122/15625)⟩, ⟨579, true, (12483/100000)⟩, ⟨379, false, (437921/1000000)⟩, ⟨13, true, (130077/250000)⟩, ⟨136, true, (89227/200000)⟩, ⟨34, true, (56931/200000)⟩, ⟨156, true, (82037/500000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 22, 23, 28, 29, 30, 31, 32, 36, 37, 38, 46, 49, 55, 57, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 94, [7, 40, 1, 14, 15, 41, 25], ⟨246, true, (203353/1000000)⟩⟩, ⟨.polynomial 85, [54, 30, 27, 50, 52, 49, 33], ⟨56, true, (109541/1000000)⟩⟩, ⟨.polynomial 95, [28, 40, 7, 0, 24, 50, 38], ⟨156, true, (87849/500000)⟩⟩, ⟨.polynomial 25, [55, 13, 22, 53, 54, 19, 38], ⟨279, true, (72939/500000)⟩⟩, ⟨.polynomial 71, [32, 14, 22, 54, 30, 20, 39], ⟨379, true, (70899/200000)⟩⟩, ⟨.polynomial 96, [31, 40, 23], ⟨34, true, (154951/500000)⟩⟩, ⟨.polynomial 87, [29, 4, 54], ⟨35, true, (594349/1000000)⟩⟩, ⟨.polynomial 97, [33, 28, 53], ⟨37, true, (405931/1000000)⟩⟩]
def state55 : List Endpoint := [⟨37, true, (405931/1000000)⟩, ⟨35, true, (594349/1000000)⟩, ⟨34, true, (154951/500000)⟩, ⟨379, true, (70899/200000)⟩, ⟨279, true, (72939/500000)⟩, ⟨156, true, (87849/500000)⟩, ⟨56, true, (109541/1000000)⟩, ⟨246, true, (203353/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 90, [34, 41, 13], ⟨39, true, (41133/62500)⟩⟩, ⟨.polynomial 73, [15, 21, 51], ⟨14, true, (669487/1000000)⟩⟩, ⟨.polynomial 98, [16, 30, 26], ⟨49, true, (38501/62500)⟩⟩, ⟨.polynomial 27, [14, 23, 22], ⟨15, true, (543263/1000000)⟩⟩, ⟨.polynomial 74, [24, 14, 49], ⟨16, true, (473413/1000000)⟩⟩, ⟨.polynomial 106, [25, 46, 63], ⟨179, false, (172439/1000000)⟩⟩, ⟨.polynomial 107, [23, 60, 56], ⟨134, true, (556237/1000000)⟩⟩, ⟨.polynomial 33, [29, 60, 55], ⟨349, true, (332793/1000000)⟩⟩]
def state56 : List Endpoint := [⟨349, true, (332793/1000000)⟩, ⟨134, true, (556237/1000000)⟩, ⟨179, false, (172439/1000000)⟩, ⟨16, true, (473413/1000000)⟩, ⟨15, true, (543263/1000000)⟩, ⟨49, true, (38501/62500)⟩, ⟨14, true, (669487/1000000)⟩, ⟨39, true, (41133/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 108, [64, 43, 13], ⟨135, true, (714833/1000000)⟩⟩, ⟨.polynomial 34, [63, 25, 54], ⟨136, true, (467373/1000000)⟩⟩, ⟨.polynomial 35, [64, 13, 28], ⟨139, true, (18251/31250)⟩⟩, ⟨.polynomial 36, [63, 62, 16], ⟨145, true, (180849/500000)⟩⟩, ⟨.polynomial 109, [62, 24, 6], ⟨149, false, (533429/1000000)⟩⟩, ⟨.polynomial 38, [8, 54], ⟨69, true, (54569/200000)⟩⟩, ⟨.polynomial 39, [10], ⟨13, true, (543263/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (319151/500000)⟩⟩]
def state57 : List Endpoint := [⟨134, false, (319151/500000)⟩, ⟨13, true, (543263/1000000)⟩, ⟨69, true, (54569/200000)⟩, ⟨149, false, (533429/1000000)⟩, ⟨145, true, (180849/500000)⟩, ⟨139, true, (18251/31250)⟩, ⟨136, true, (467373/1000000)⟩, ⟨135, true, (714833/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 40, [9], ⟨145, false, (443763/1000000)⟩⟩, ⟨.polynomial 41, [38], ⟨135, false, (216129/250000)⟩⟩, ⟨.polynomial 41, [9], ⟨345, false, (285167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [61, 67, 5, 27, 4, 3, 57], ⟨136, false, (268273/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [61, 38, 78, 40, 22, 13, 12], ⟨347, true, (371631/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [62, 39, 79, 41, 27, 26, 67], ⟨567, true, (28989/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [61, 74, 79, 29, 26, 46, 54], ⟨679, true, (156849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [7, 73, 77, 2, 8, 21], ⟨17, true, (22087/125000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (22087/125000)⟩, ⟨679, true, (156849/1000000)⟩, ⟨567, true, (28989/250000)⟩, ⟨347, true, (371631/1000000)⟩, ⟨136, false, (268273/500000)⟩, ⟨345, false, (285167/1000000)⟩, ⟨135, false, (216129/250000)⟩, ⟨145, false, (443763/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨17, true, (22087/125000)⟩, ⟨679, true, (156849/1000000)⟩, ⟨567, true, (28989/250000)⟩, ⟨347, true, (371631/1000000)⟩, ⟨136, false, (268273/500000)⟩, ⟨345, false, (285167/1000000)⟩, ⟨135, false, (216129/250000)⟩, ⟨145, false, (443763/1000000)⟩, ⟨134, false, (319151/500000)⟩, ⟨13, true, (543263/1000000)⟩, ⟨149, false, (533429/1000000)⟩, ⟨139, true, (18251/31250)⟩, ⟨136, true, (467373/1000000)⟩, ⟨49, true, (38501/62500)⟩, ⟨39, true, (41133/62500)⟩, ⟨37, true, (405931/1000000)⟩, ⟨35, true, (594349/1000000)⟩, ⟨34, true, (154951/500000)⟩, ⟨379, true, (70899/200000)⟩, ⟨156, true, (87849/500000)⟩, ⟨56, true, (109541/1000000)⟩, ⟨67, true, (42489/200000)⟩, ⟨47, true, (408519/1000000)⟩, ⟨367, true, (281373/1000000)⟩, ⟨149, true, (93711/250000)⟩, ⟨139, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 21, 23, 24, 25, 26, 27, 29, 30, 34, 38, 40, 49, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [8, 35, 39, 3, 8], ⟨347, false, (226151/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 36, 40, 4, 6, 8], ⟨457, false, (89/250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [10, 37, 41, 5, 13, 26], ⟨179, true, (139707/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [7, 33, 26, 42, 7], ⟨367, false, (175273/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [8, 34, 27, 43, 29, 42], ⟨379, false, (108671/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 35, 28, 44, 45, 37, 36], ⟨579, true, (125239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [13, 25, 42, 43, 23, 22, 15], ⟨36, true, (418419/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,4, true⟩, [5, 9, 41, 44, 12, 6], ⟨346, false, (261317/1000000)⟩⟩]
def state59 : List Endpoint := [⟨346, false, (261317/1000000)⟩, ⟨36, true, (418419/1000000)⟩, ⟨579, true, (125239/1000000)⟩, ⟨379, false, (108671/250000)⟩, ⟨367, false, (175273/500000)⟩, ⟨179, true, (139707/1000000)⟩, ⟨457, false, (89/250)⟩, ⟨347, false, (226151/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [6, 10, 42, 45, 32, 40, 5], ⟨169, true, (197003/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,1, false⟩, [19, 0, 42, 45, 37, 36], ⟨16, false, (565993/1000000)⟩⟩, ⟨.polynomial 99, [32, 10, 45], ⟨14, true, (135643/200000)⟩⟩, ⟨.polynomial 99, [39, 11, 46], ⟨47, false, (483293/1000000)⟩⟩, ⟨.polynomial 44, [12, 33, 42], ⟨16, true, (482141/1000000)⟩⟩, ⟨.polynomial 45, [13, 56, 10], ⟨19, true, (409403/1000000)⟩⟩, ⟨.polynomial 45, [41, 57, 11], ⟨17, false, (2007/10000)⟩⟩, ⟨.polynomial 45, [42, 15, 58], ⟨179, false, (163711/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, false, (163711/1000000)⟩, ⟨17, false, (2007/10000)⟩, ⟨19, true, (409403/1000000)⟩, ⟨16, true, (482141/1000000)⟩, ⟨47, false, (483293/1000000)⟩, ⟨14, true, (135643/200000)⟩, ⟨16, false, (565993/1000000)⟩, ⟨169, true, (197003/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 1, [57, 28, 35], ⟨135, true, (736071/1000000)⟩⟩, ⟨.polynomial 100, [58, 40, 19], ⟨357, true, (490329/1000000)⟩⟩, ⟨.polynomial 78, [57, 36, 15], ⟨139, true, (293601/500000)⟩⟩, ⟨.polynomial 101, [56, 53, 21], ⟨457, true, (75489/250000)⟩⟩, ⟨.polynomial 54, [56, 53, 11], ⟨149, true, (383003/1000000)⟩⟩, ⟨.polynomial 55, [55, 54, 22], ⟨479, true, (342849/1000000)⟩⟩, ⟨.polynomial 110, [31, 57, 11, 61, 30], ⟨17, true, (11123/62500)⟩⟩, ⟨.polynomial 110, [32, 58, 12, 62, 8], ⟨134, true, (283003/500000)⟩⟩]
def state61 : List Endpoint := [⟨134, true, (283003/500000)⟩, ⟨17, true, (11123/62500)⟩, ⟨479, true, (342849/1000000)⟩, ⟨149, true, (383003/1000000)⟩, ⟨457, true, (75489/250000)⟩, ⟨139, true, (293601/500000)⟩, ⟨357, true, (490329/1000000)⟩, ⟨135, true, (736071/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [33, 54, 11, 63, 9], ⟨136, true, (475149/1000000)⟩⟩, ⟨.polynomial 111, [15, 9, 11, 55, 2], ⟨169, false, (38339/125000)⟩⟩, ⟨.polynomial 112, [1, 59, 64, 62, 0], ⟨346, true, (172271/1000000)⟩⟩, ⟨.polynomial 112, [2, 60, 65, 63, 19], ⟨169, true, (101099/500000)⟩⟩, ⟨.polynomial 113, [69, 58, 3, 30, 24], ⟨156, true, (36369/200000)⟩⟩, ⟨.polynomial 114, [44, 64, 51, 68, 14], ⟨347, true, (188699/500000)⟩⟩, ⟨.polynomial 115, [45, 8, 73, 0, 18], ⟨379, true, (36059/100000)⟩⟩, ⟨.polynomial 116, [19, 15, 74, 66, 8], ⟨479, false, (197989/500000)⟩⟩]
def state62 : List Endpoint := [⟨479, false, (197989/500000)⟩, ⟨379, true, (36059/100000)⟩, ⟨347, true, (188699/500000)⟩, ⟨156, true, (36369/200000)⟩, ⟨169, true, (101099/500000)⟩, ⟨346, true, (172271/1000000)⟩, ⟨169, false, (38339/125000)⟩, ⟨136, true, (475149/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 103, [14, 67, 71, 12, 31], ⟨157, true, (32581/200000)⟩⟩, ⟨.polynomial 83, [72, 11, 2, 68, 17], ⟨347, true, (79921/200000)⟩⟩, ⟨.polynomial 83, [73, 12, 3, 69, 33], ⟨179, true, (144637/1000000)⟩⟩, ⟨.polynomial 14, [49, 67, 21, 75, 60], ⟨59, true, (50849/200000)⟩⟩, ⟨.polynomial 15, [68, 29, 17, 56, 76, 23, 42], ⟨69, true, (68753/250000)⟩⟩, ⟨.polynomial 19, [12, 80, 67, 51, 76, 0, 64], ⟨367, true, (302189/1000000)⟩⟩, ⟨.polynomial 66, [16, 47, 81, 14, 51, 77, 63], ⟨47, true, (429253/1000000)⟩⟩, ⟨.polynomial 66, [17, 48, 82, 15, 52, 78, 27], ⟨139, true, (38303/62500)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (38303/62500)⟩, ⟨47, true, (429253/1000000)⟩, ⟨367, true, (302189/1000000)⟩, ⟨69, true, (68753/250000)⟩, ⟨59, true, (50849/200000)⟩, ⟨179, true, (144637/1000000)⟩, ⟨347, true, (79921/200000)⟩, ⟨157, true, (32581/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨139, true, (38303/62500)⟩, ⟨47, true, (429253/1000000)⟩, ⟨367, true, (302189/1000000)⟩, ⟨59, true, (50849/200000)⟩, ⟨179, true, (144637/1000000)⟩, ⟨347, true, (79921/200000)⟩, ⟨157, true, (32581/200000)⟩, ⟨479, false, (197989/500000)⟩, ⟨156, true, (36369/200000)⟩, ⟨169, true, (101099/500000)⟩, ⟨346, true, (172271/1000000)⟩, ⟨134, true, (283003/500000)⟩, ⟨17, true, (11123/62500)⟩, ⟨479, true, (342849/1000000)⟩, ⟨149, true, (383003/1000000)⟩, ⟨135, true, (736071/1000000)⟩, ⟨19, true, (409403/1000000)⟩, ⟨14, true, (135643/200000)⟩, ⟨579, true, (125239/1000000)⟩, ⟨379, false, (108671/250000)⟩, ⟨347, false, (226151/500000)⟩, ⟨145, false, (443763/1000000)⟩, ⟨13, true, (543263/1000000)⟩, ⟨39, true, (41133/62500)⟩, ⟨37, true, (405931/1000000)⟩, ⟨34, true, (154951/500000)⟩, ⟨56, true, (109541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 16, 17, 18, 19, 23, 26, 29, 34, 35, 39, 47, 49, 54, 55, 57, 60, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [18, 22, 43, 15, 3, 40, 27], ⟨57, true, (116041/500000)⟩⟩, ⟨.polynomial 117, [27, 15, 34, 18, 4, 38, 22], ⟨69, true, (289959/1000000)⟩⟩, ⟨.polynomial 105, [26, 36, 45, 12, 25, 37, 21], ⟨46, true, (26451/100000)⟩⟩, ⟨.polynomial 85, [48, 11, 25, 45, 47, 44, 31], ⟨56, true, (1441/12500)⟩⟩, ⟨.polynomial 95, [26, 37, 4, 0, 20, 45, 35], ⟨156, true, (189731/1000000)⟩⟩, ⟨.polynomial 71, [30, 9, 16, 48, 27, 18, 35], ⟨379, true, (37679/100000)⟩⟩, ⟨.polynomial 96, [28, 36, 17], ⟨34, true, (8907/25000)⟩⟩, ⟨.polynomial 73, [8, 19, 43], ⟨14, true, (700221/1000000)⟩⟩]
def state64 : List Endpoint := [⟨14, true, (700221/1000000)⟩, ⟨34, true, (8907/25000)⟩, ⟨379, true, (37679/100000)⟩, ⟨156, true, (189731/1000000)⟩, ⟨56, true, (1441/12500)⟩, ⟨46, true, (26451/100000)⟩, ⟨69, true, (289959/1000000)⟩, ⟨57, true, (116041/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 73, [38, 20, 44], ⟨47, false, (482021/1000000)⟩⟩, ⟨.polynomial 118, [0, 52, 16], ⟨49, false, (784999/1000000)⟩⟩, ⟨.polynomial 27, [9, 22, 16], ⟨15, true, (114591/200000)⟩⟩, ⟨.polynomial 106, [23, 54, 15], ⟨19, true, (83121/200000)⟩⟩, ⟨.polynomial 107, [17, 52, 48], ⟨134, true, (117121/200000)⟩⟩, ⟨.polynomial 33, [23, 52, 47], ⟨349, true, (358271/1000000)⟩⟩, ⟨.polynomial 119, [34, 8, 21], ⟨349, false, (47149/100000)⟩⟩, ⟨.polynomial 35, [55, 9, 19], ⟨139, true, (614427/1000000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (614427/1000000)⟩, ⟨349, false, (47149/100000)⟩, ⟨349, true, (358271/1000000)⟩, ⟨134, true, (117121/200000)⟩, ⟨19, true, (83121/200000)⟩, ⟨15, true, (114591/200000)⟩, ⟨49, false, (784999/1000000)⟩, ⟨47, false, (482021/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨139, true, (614427/1000000)⟩, ⟨349, false, (47149/100000)⟩, ⟨349, true, (358271/1000000)⟩, ⟨134, true, (117121/200000)⟩, ⟨19, true, (83121/200000)⟩, ⟨15, true, (114591/200000)⟩, ⟨49, false, (784999/1000000)⟩, ⟨14, true, (700221/1000000)⟩, ⟨34, true, (8907/25000)⟩, ⟨156, true, (189731/1000000)⟩, ⟨46, true, (26451/100000)⟩, ⟨69, true, (289959/1000000)⟩, ⟨367, true, (302189/1000000)⟩, ⟨179, true, (144637/1000000)⟩, ⟨169, true, (101099/500000)⟩, ⟨346, true, (172271/1000000)⟩, ⟨17, true, (11123/62500)⟩, ⟨139, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨167, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 18, 20, 25, 26, 28, 43, 45, 48, 50, 52, 53, 54, 55, 56, 59] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 36, [23, 22, 9], ⟨145, true, (375731/1000000)⟩⟩, ⟨.polynomial 120, [23, 21, 15], ⟨149, true, (194099/500000)⟩⟩, ⟨.polynomial 39, [7], ⟨13, true, (114591/200000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (624269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [10, 24, 15, 14, 1, 0, 21], ⟨136, false, (516097/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [23, 18, 31, 21, 13, 8, 7], ⟨347, true, (81261/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [2, 27, 31, 0, 6, 4], ⟨179, true, (29873/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [8, 27, 31, 22, 4, 14, 11], ⟨16, true, (502781/1000000)⟩⟩]
def state66 : List Endpoint := [⟨16, true, (502781/1000000)⟩, ⟨179, true, (29873/200000)⟩, ⟨347, true, (81261/200000)⟩, ⟨136, false, (516097/1000000)⟩, ⟨134, false, (624269/1000000)⟩, ⟨13, true, (114591/200000)⟩, ⟨149, true, (194099/500000)⟩, ⟨145, true, (375731/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 27, 20, 33, 5, 0], ⟨17, true, (96923/500000)⟩⟩, ⟨.polynomial 45, [0, 35, 2], ⟨19, true, (436211/1000000)⟩⟩]
def state67 : List Endpoint := [⟨19, true, (436211/1000000)⟩, ⟨17, true, (96923/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hCFP hEPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact false_of_endpoints (index := areaIndex (0,1,9))
    (l := 0) (u := 28) (low := (436211/1000000)) (high := (5983173/13805000))
    hstate67 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hCFP hEPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmmmpm
