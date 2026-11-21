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

/-! The scalar contradiction of the EF/HA route Rmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmppmm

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

def facts : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (9,3,6) true, Bracket.fact (9,2,6) true, Bracket.fact (5,0,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) true, Bracket.fact (2,7,9) false, Bracket.fact (4,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,7,9) false :: Bracket.fact (4,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf13 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,5) true) :: tb13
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
  have hf18 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (5,7,2) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (4,1,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb21 := (Bracket.fact (5,0,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (5,0,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb23 := (Bracket.fact (9,2,6) true) :: tb22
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
  have hf24 : SFact.Holds W (Bracket.fact (0,6,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,6,9⟩) ht24
      (by decide : Plucker.infer ⟨0,2,5,6,9⟩ tb24 = some (Bracket.fact (0,6,9) true))
  let tb25 := (Bracket.fact (0,6,9) true) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (83825401853/151250000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (67424598147/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67424598147/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,7,9⟩
def clause : Clause := [[(-1,[45, 79]), (1,[47, 59]), (-1,[49, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(1,[25, 156]), (-1,[15, 256]), (-1,[56, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (1,[126, 157]), (-1,[127, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 4 1 6 9
def clause : Clause := [[(-1,[146, 59]), (1,[169, 45]), (-1,[469, 15]), (-1,[149, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (-1,[256, 14]), (-1,[56, 124]), (1,[26, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.2
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 47, 20], ⟨47, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [6, 42, 20], ⟨126, false, (65333/100000)⟩⟩, ⟨.polynomial 2, [61, 49, 59, 56, 8], ⟨47, true, (68553/500000)⟩⟩, ⟨.polynomial 3, [65, 45, 63, 48, 16], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [0, 35, 48, 37, 7], ⟨235, true, (21567/200000)⟩⟩, ⟨.polynomial 5, [63, 26, 62, 30, 5], ⟨46, true, (163273/1000000)⟩⟩, ⟨.polynomial 6, [62, 47, 61, 48, 19], ⟨156, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [2, 0, 48, 40, 12], ⟨356, true, (46873/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (46873/500000)⟩, ⟨156, true, (131143/1000000)⟩, ⟨46, true, (163273/1000000)⟩, ⟨235, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨47, true, (68553/500000)⟩, ⟨126, false, (65333/100000)⟩, ⟨47, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 23, 47, 1, 6], ⟨157, true, (117457/1000000)⟩⟩, ⟨.polynomial 9, [63, 29, 56, 37, 8], ⟨579, true, (111043/1000000)⟩⟩, ⟨.polynomial 10, [35, 63, 31, 66, 33, 65, 20], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [72, 36, 52, 69, 66, 54, 12], ⟨26, true, (163957/1000000)⟩⟩, ⟨.polynomial 12, [53, 36, 29, 55, 52, 37, 13], ⟨267, true, (16697/125000)⟩⟩, ⟨.polynomial 13, [5, 37, 30, 48, 45, 38, 14], ⟨367, true, (16403/125000)⟩⟩, ⟨.polynomial 14, [2, 69, 55], ⟨25, true, (349957/1000000)⟩⟩, ⟨.polynomial 15, [9, 70, 44], ⟨45, true, (349273/1000000)⟩⟩]
def state1 : List Endpoint := [⟨45, true, (349273/1000000)⟩, ⟨25, true, (349957/1000000)⟩, ⟨367, true, (16403/125000)⟩, ⟨267, true, (16697/125000)⟩, ⟨26, true, (163957/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨579, true, (111043/1000000)⟩, ⟨157, true, (117457/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 67, 40], ⟨14, true, (161553/500000)⟩⟩, ⟨.polynomial 17, [71, 68, 8], ⟨15, true, (303457/1000000)⟩⟩, ⟨.polynomial 18, [72, 65, 8], ⟨59, true, (297043/1000000)⟩⟩, ⟨.polynomial 19, [60, 6, 36], ⟨257, true, (39947/125000)⟩⟩, ⟨.polynomial 20, [59, 7, 35], ⟨126, true, (39947/125000)⟩⟩, ⟨.polynomial 21, [51, 7, 36], ⟨136, true, (39653/125000)⟩⟩, ⟨.polynomial 22, [51, 47, 15], ⟨145, true, (317143/1000000)⟩⟩, ⟨.polynomial 23, [48, 44, 12], ⟨149, true, (298813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (298813/1000000)⟩, ⟨145, true, (317143/1000000)⟩, ⟨136, true, (39653/125000)⟩, ⟨126, true, (39947/125000)⟩, ⟨257, true, (39947/125000)⟩, ⟨59, true, (297043/1000000)⟩, ⟨15, true, (303457/1000000)⟩, ⟨14, true, (161553/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6], ⟨13, true, (303457/1000000)⟩⟩, ⟨.polynomial 25, [2], ⟨134, false, (682857/1000000)⟩⟩, ⟨.polynomial 26, [59], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, false⟩, [40, 68, 82, 15, 39, 34], ⟨16, false, (108099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [41, 69, 83, 16, 10, 70], ⟨156, true, (134439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 53, 80, 26, 10, 55, 47], ⟨579, true, (591/5000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [38, 51, 78, 24, 5, 4, 32], ⟨136, false, (144387/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,4, false⟩, [37, 1, 78, 85, 15, 88], ⟨47, true, (2297/15625)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (2297/15625)⟩, ⟨136, false, (144387/250000)⟩, ⟨579, true, (591/5000)⟩, ⟨156, true, (134439/1000000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (303457/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨47, true, (2297/15625)⟩, ⟨136, false, (144387/250000)⟩, ⟨156, true, (134439/1000000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (303457/1000000)⟩, ⟨149, true, (298813/1000000)⟩, ⟨145, true, (317143/1000000)⟩, ⟨136, true, (39653/125000)⟩, ⟨126, true, (39947/125000)⟩, ⟨257, true, (39947/125000)⟩, ⟨59, true, (297043/1000000)⟩, ⟨14, true, (161553/500000)⟩, ⟨25, true, (349957/1000000)⟩, ⟨367, true, (16403/125000)⟩, ⟨157, true, (117457/1000000)⟩, ⟨235, true, (21567/200000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 23, 27, 32, 33, 34, 36, 37, 43, 45, 46, 47, 48, 49, 50, 53, 54, 56, 57, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 89, 92, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [3, 26, 51, 53, 12, 29, 27], ⟨579, true, (32027/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [23, 3, 11, 46, 18, 39], ⟨356, true, (94169/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [24, 18, 46, 13, 51, 43, 42], ⟨347, true, (44987/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 35, 40, 0, 7, 22], ⟨457, false, (227977/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 36, 41, 1, 42, 12], ⟨157, true, (13771/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [26, 7, 14, 3, 64, 19, 63], ⟨26, true, (92999/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 32, 21, 43, 12, 60], ⟨17, true, (9379/100000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 35, 38, 43, 14, 36, 32], ⟨169, true, (134979/1000000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (134979/1000000)⟩, ⟨17, true, (9379/100000)⟩, ⟨26, true, (92999/500000)⟩, ⟨157, true, (13771/100000)⟩, ⟨457, false, (227977/500000)⟩, ⟨347, true, (44987/200000)⟩, ⟨356, true, (94169/1000000)⟩, ⟨579, true, (32027/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [26, 0, 38, 41, 21, 65], ⟨46, true, (85337/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [27, 1, 39, 42, 14, 29], ⟨136, false, (143119/250000)⟩⟩, ⟨.polynomial 27, [4, 66, 55], ⟨25, true, (185999/500000)⟩⟩, ⟨.polynomial 28, [2, 67, 47], ⟨45, true, (178337/500000)⟩⟩, ⟨.polynomial 29, [12, 5, 44], ⟨14, true, (166899/500000)⟩⟩, ⟨.polynomial 30, [68, 6, 8], ⟨15, true, (649/2000)⟩⟩, ⟨.polynomial 31, [69, 64, 13], ⟨59, true, (78527/250000)⟩⟩, ⟨.polynomial 32, [8, 66, 41], ⟨16, true, (27979/100000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (27979/100000)⟩, ⟨59, true, (78527/250000)⟩, ⟨15, true, (649/2000)⟩, ⟨14, true, (166899/500000)⟩, ⟨45, true, (178337/500000)⟩, ⟨25, true, (185999/500000)⟩, ⟨136, false, (143119/250000)⟩, ⟨46, true, (85337/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [14, 31, 44], ⟨357, true, (318393/1000000)⟩⟩, ⟨.polynomial 34, [53, 50, 19], ⟨145, true, (320439/1000000)⟩⟩, ⟨.polynomial 35, [51, 48, 10], ⟨149, true, (320979/1000000)⟩⟩, ⟨.polynomial 36, [78, 57, 25, 36, 42], ⟨123, true, (11097/100000)⟩⟩, ⟨.polynomial 37, [69, 58, 0, 61, 25], ⟨235, true, (28647/250000)⟩⟩, ⟨.polynomial 6, [7, 66, 77, 67, 45], ⟨156, true, (34319/250000)⟩⟩, ⟨.polynomial 7, [1, 0, 67, 60, 44], ⟨356, true, (47819/500000)⟩⟩, ⟨.polynomial 38, [29, 49, 7, 60, 13], ⟨17, true, (94749/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (94749/1000000)⟩, ⟨356, true, (47819/500000)⟩, ⟨156, true, (34319/250000)⟩, ⟨235, true, (28647/250000)⟩, ⟨123, true, (11097/100000)⟩, ⟨149, true, (320979/1000000)⟩, ⟨145, true, (320439/1000000)⟩, ⟨357, true, (318393/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [62, 56, 61, 6, 29], ⟨157, true, (69079/500000)⟩⟩, ⟨.polynomial 40, [13, 62, 60, 31, 80, 65, 46], ⟨47, true, (180131/1000000)⟩⟩, ⟨.polynomial 11, [15, 59, 71, 13, 82, 73, 45], ⟨26, true, (94049/500000)⟩⟩, ⟨.polynomial 12, [72, 59, 55, 74, 38, 60, 46], ⟨267, true, (35051/250000)⟩⟩, ⟨.polynomial 13, [5, 60, 56, 68, 11, 61, 47], ⟨367, true, (137967/1000000)⟩⟩, ⟨.polynomial 14, [2, 85, 74], ⟨25, true, (187049/500000)⟩⟩, ⟨.polynomial 16, [4, 6, 62], ⟨14, true, (9197/25000)⟩⟩, ⟨.polynomial 17, [86, 7, 6], ⟨15, true, (325907/1000000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (325907/1000000)⟩, ⟨14, true, (9197/25000)⟩, ⟨25, true, (187049/500000)⟩, ⟨367, true, (137967/1000000)⟩, ⟨267, true, (35051/250000)⟩, ⟨26, true, (94049/500000)⟩, ⟨47, true, (180131/1000000)⟩, ⟨157, true, (69079/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨15, true, (325907/1000000)⟩, ⟨14, true, (9197/25000)⟩, ⟨25, true, (187049/500000)⟩, ⟨367, true, (137967/1000000)⟩, ⟨267, true, (35051/250000)⟩, ⟨26, true, (94049/500000)⟩, ⟨157, true, (69079/500000)⟩, ⟨17, true, (94749/1000000)⟩, ⟨156, true, (34319/250000)⟩, ⟨235, true, (28647/250000)⟩, ⟨149, true, (320979/1000000)⟩, ⟨59, true, (78527/250000)⟩, ⟨136, false, (143119/250000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 17, 22, 35, 36, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [7, 48, 23], ⟨16, true, (280749/1000000)⟩⟩, ⟨.polynomial 19, [43, 5, 26], ⟨257, true, (81551/250000)⟩⟩, ⟨.polynomial 20, [43, 6, 25], ⟨126, true, (81551/250000)⟩⟩, ⟨.polynomial 21, [37, 6, 26], ⟨136, true, (323967/1000000)⟩⟩, ⟨.polynomial 22, [37, 34, 12], ⟨145, true, (80819/250000)⟩⟩, ⟨.polynomial 24, [5], ⟨13, true, (325907/1000000)⟩⟩, ⟨.polynomial 25, [1], ⟨134, false, (169181/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [28, 49, 58, 12, 7, 50], ⟨156, true, (27493/200000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (27493/200000)⟩, ⟨134, false, (169181/250000)⟩, ⟨13, true, (325907/1000000)⟩, ⟨145, true, (80819/250000)⟩, ⟨136, true, (323967/1000000)⟩, ⟨126, true, (81551/250000)⟩, ⟨257, true, (81551/250000)⟩, ⟨16, true, (280749/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [21, 31, 56, 15, 19, 34, 32], ⟨579, true, (32761/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [28, 1, 6, 51, 18, 44], ⟨356, true, (5979/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [29, 16, 51, 8, 56, 48, 47], ⟨347, true, (227601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [4, 40, 45, 0, 25, 27], ⟨457, false, (227463/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 41, 46, 1, 47, 7], ⟨157, true, (699/5000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [31, 5, 9, 3, 67, 15, 66], ⟨26, true, (98449/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [26, 37, 17, 48, 8, 13], ⟨17, true, (12319/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 40, 43, 48, 25, 41, 37], ⟨169, true, (27921/200000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (27921/200000)⟩, ⟨17, true, (12319/125000)⟩, ⟨26, true, (98449/500000)⟩, ⟨157, true, (699/5000)⟩, ⟨457, false, (227463/500000)⟩, ⟨347, true, (227601/1000000)⟩, ⟨356, true, (5979/62500)⟩, ⟨579, true, (32761/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [31, 0, 43, 46, 17, 68], ⟨46, true, (178187/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [32, 1, 44, 47, 10, 34], ⟨136, false, (570871/1000000)⟩⟩, ⟨.polynomial 27, [4, 69, 60], ⟨25, true, (191449/500000)⟩⟩, ⟨.polynomial 28, [2, 70, 52], ⟨45, true, (364187/1000000)⟩⟩, ⟨.polynomial 30, [70, 5, 7], ⟨15, true, (41419/125000)⟩⟩, ⟨.polynomial 31, [71, 68, 12], ⟨59, true, (79261/250000)⟩⟩, ⟨.polynomial 32, [7, 70, 45], ⟨16, true, (35569/125000)⟩⟩, ⟨.polynomial 33, [13, 26, 48], ⟨357, true, (326631/1000000)⟩⟩]
def state10 : List Endpoint := [⟨357, true, (326631/1000000)⟩, ⟨16, true, (35569/125000)⟩, ⟨59, true, (79261/250000)⟩, ⟨15, true, (41419/125000)⟩, ⟨45, true, (364187/1000000)⟩, ⟨25, true, (191449/500000)⟩, ⟨136, false, (570871/1000000)⟩, ⟨46, true, (178187/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [57, 54, 16], ⟨145, true, (64693/200000)⟩⟩, ⟨.polynomial 35, [55, 52, 9], ⟨149, true, (65121/200000)⟩⟩, ⟨.polynomial 36, [80, 61, 20, 35, 46], ⟨123, true, (116243/1000000)⟩⟩, ⟨.polynomial 37, [73, 62, 0, 65, 20], ⟨235, true, (116589/1000000)⟩⟩, ⟨.polynomial 6, [7, 70, 79, 71, 49], ⟨156, true, (138199/1000000)⟩⟩, ⟨.polynomial 7, [1, 0, 71, 64, 48], ⟨356, true, (96093/1000000)⟩⟩, ⟨.polynomial 38, [24, 53, 7, 64, 12], ⟨17, true, (99449/1000000)⟩⟩, ⟨.polynomial 39, [66, 60, 65, 6, 24], ⟨157, true, (69913/500000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (69913/500000)⟩, ⟨17, true, (99449/1000000)⟩, ⟨356, true, (96093/1000000)⟩, ⟨156, true, (138199/1000000)⟩, ⟨235, true, (116589/1000000)⟩, ⟨123, true, (116243/1000000)⟩, ⟨149, true, (65121/200000)⟩, ⟨145, true, (64693/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 40, [12, 66, 64, 26, 82, 69, 50], ⟨47, true, (94037/500000)⟩⟩, ⟨.polynomial 12, [75, 62, 58, 77, 31, 63, 49], ⟨267, true, (70643/500000)⟩⟩, ⟨.polynomial 13, [4, 63, 59, 71, 10, 64, 50], ⟨367, true, (139387/1000000)⟩⟩, ⟨.polynomial 16, [2, 4, 64], ⟨14, true, (380523/1000000)⟩⟩, ⟨.polynomial 17, [86, 5, 4], ⟨15, true, (13291/40000)⟩⟩, ⟨.polynomial 41, [6, 85, 60], ⟨16, true, (285449/1000000)⟩⟩, ⟨.polynomial 19, [80, 4, 63], ⟨257, true, (163643/500000)⟩⟩, ⟨.polynomial 20, [80, 5, 62], ⟨126, true, (163643/500000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (163643/500000)⟩, ⟨257, true, (163643/500000)⟩, ⟨16, true, (285449/1000000)⟩, ⟨15, true, (13291/40000)⟩, ⟨14, true, (380523/1000000)⟩, ⟨367, true, (139387/1000000)⟩, ⟨267, true, (70643/500000)⟩, ⟨47, true, (94037/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨126, true, (163643/500000)⟩, ⟨257, true, (163643/500000)⟩, ⟨16, true, (285449/1000000)⟩, ⟨15, true, (13291/40000)⟩, ⟨14, true, (380523/1000000)⟩, ⟨367, true, (139387/1000000)⟩, ⟨157, true, (69913/500000)⟩, ⟨17, true, (99449/1000000)⟩, ⟨156, true, (138199/1000000)⟩, ⟨235, true, (116589/1000000)⟩, ⟨149, true, (65121/200000)⟩, ⟨59, true, (79261/250000)⟩, ⟨25, true, (191449/500000)⟩, ⟨136, false, (570871/1000000)⟩, ⟨26, true, (98449/500000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 14, 18, 21, 22, 26, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [36, 5, 25], ⟨136, true, (325387/1000000)⟩⟩, ⟨.polynomial 22, [36, 33, 9], ⟨145, true, (324199/1000000)⟩⟩, ⟨.polynomial 24, [5], ⟨13, true, (13291/40000)⟩⟩, ⟨.polynomial 25, [1], ⟨134, false, (675801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [27, 48, 57, 18, 7, 49], ⟨156, true, (34581/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [20, 30, 55, 12, 16, 33, 31], ⟨579, true, (2631/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [27, 1, 6, 50, 15, 43], ⟨356, true, (96111/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [28, 13, 50, 8, 55, 47, 46], ⟨347, true, (57009/250000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (57009/250000)⟩, ⟨356, true, (96111/1000000)⟩, ⟨579, true, (2631/20000)⟩, ⟨156, true, (34581/250000)⟩, ⟨134, false, (675801/1000000)⟩, ⟨13, true, (13291/40000)⟩, ⟨145, true, (324199/1000000)⟩, ⟨136, true, (325387/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [4, 39, 44, 0, 24, 26], ⟨457, false, (45477/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 40, 45, 1, 46, 7], ⟨157, true, (70059/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [30, 5, 9, 3, 66, 22, 65], ⟨26, true, (10031/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [24, 36, 16, 47, 8, 13], ⟨17, true, (12579/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 39, 42, 47, 22, 40, 36], ⟨169, true, (140567/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [30, 0, 42, 45, 17, 67], ⟨46, true, (180309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [31, 1, 43, 46, 10, 33], ⟨136, false, (285307/500000)⟩⟩, ⟨.polynomial 27, [4, 68, 59], ⟨25, true, (19331/50000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (19331/50000)⟩, ⟨136, false, (285307/500000)⟩, ⟨46, true, (180309/1000000)⟩, ⟨169, true, (140567/1000000)⟩, ⟨17, true, (12579/125000)⟩, ⟨26, true, (10031/50000)⟩, ⟨157, true, (70059/500000)⟩, ⟨457, false, (45477/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [2, 69, 51], ⟨45, true, (366309/1000000)⟩⟩, ⟨.polynomial 30, [69, 5, 7], ⟨15, true, (267/800)⟩⟩, ⟨.polynomial 31, [70, 67, 12], ⟨59, true, (6351/20000)⟩⟩, ⟨.polynomial 32, [7, 69, 44], ⟨16, true, (35829/125000)⟩⟩, ⟨.polynomial 33, [13, 25, 47], ⟨357, true, (164249/500000)⟩⟩, ⟨.polynomial 34, [56, 53, 16], ⟨145, true, (81081/250000)⟩⟩, ⟨.polynomial 35, [54, 51, 9], ⟨149, true, (326567/1000000)⟩⟩, ⟨.polynomial 36, [79, 60, 20, 32, 45], ⟨123, true, (58917/500000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (58917/500000)⟩, ⟨149, true, (326567/1000000)⟩, ⟨145, true, (81081/250000)⟩, ⟨357, true, (164249/500000)⟩, ⟨16, true, (35829/125000)⟩, ⟨59, true, (6351/20000)⟩, ⟨15, true, (267/800)⟩, ⟨45, true, (366309/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [72, 61, 0, 64, 20], ⟨235, true, (117039/1000000)⟩⟩, ⟨.polynomial 6, [7, 69, 78, 70, 48], ⟨156, true, (69261/500000)⟩⟩, ⟨.polynomial 7, [1, 0, 70, 63, 47], ⟨356, true, (96213/1000000)⟩⟩, ⟨.polynomial 38, [24, 52, 7, 63, 12], ⟨17, true, (10087/100000)⟩⟩, ⟨.polynomial 39, [65, 59, 64, 6, 24], ⟨157, true, (17517/125000)⟩⟩, ⟨.polynomial 40, [12, 65, 63, 26, 81, 68, 49], ⟨47, true, (190327/1000000)⟩⟩, ⟨.polynomial 12, [74, 61, 57, 76, 31, 62, 48], ⟨267, true, (141463/1000000)⟩⟩, ⟨.polynomial 13, [4, 62, 58, 70, 10, 63, 49], ⟨367, true, (2183/15625)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (2183/15625)⟩, ⟨267, true, (141463/1000000)⟩, ⟨47, true, (190327/1000000)⟩, ⟨157, true, (17517/125000)⟩, ⟨17, true, (10087/100000)⟩, ⟨356, true, (96213/1000000)⟩, ⟨156, true, (69261/500000)⟩, ⟨235, true, (117039/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨367, true, (2183/15625)⟩, ⟨267, true, (141463/1000000)⟩, ⟨47, true, (190327/1000000)⟩, ⟨157, true, (17517/125000)⟩, ⟨17, true, (10087/100000)⟩, ⟨156, true, (69261/500000)⟩, ⟨235, true, (117039/1000000)⟩, ⟨149, true, (326567/1000000)⟩, ⟨59, true, (6351/20000)⟩, ⟨25, true, (19331/50000)⟩, ⟨136, false, (285307/500000)⟩, ⟨26, true, (10031/50000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 9, 13, 16, 17, 21, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 16, [2, 4, 28], ⟨14, true, (384197/1000000)⟩⟩, ⟨.polynomial 17, [50, 5, 4], ⟨15, true, (167003/500000)⟩⟩, ⟨.polynomial 41, [6, 49, 24], ⟨16, true, (28687/100000)⟩⟩, ⟨.polynomial 19, [44, 4, 27], ⟨257, true, (327463/1000000)⟩⟩, ⟨.polynomial 20, [44, 5, 26], ⟨126, true, (327463/1000000)⟩⟩, ⟨.polynomial 21, [38, 5, 27], ⟨136, true, (20357/62500)⟩⟩, ⟨.polynomial 22, [38, 35, 11], ⟨145, true, (162261/500000)⟩⟩, ⟨.polynomial 24, [5], ⟨13, true, (167003/500000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (167003/500000)⟩, ⟨145, true, (162261/500000)⟩, ⟨136, true, (20357/62500)⟩, ⟨126, true, (327463/1000000)⟩, ⟨257, true, (327463/1000000)⟩, ⟨16, true, (28687/100000)⟩, ⟨15, true, (167003/500000)⟩, ⟨14, true, (384197/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 25, [1], ⟨134, false, (337739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [29, 50, 59, 20, 7, 51], ⟨156, true, (138557/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [22, 32, 57, 14, 18, 35, 33], ⟨579, true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [29, 1, 6, 52, 17, 45], ⟨356, true, (96217/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [30, 15, 52, 8, 57, 49, 48], ⟨347, true, (228107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [4, 41, 46, 0, 26, 28], ⟨457, false, (90943/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 42, 47, 1, 48, 7], ⟨157, true, (14023/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [32, 5, 9, 3, 68, 24, 67], ⟨26, true, (202111/1000000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (202111/1000000)⟩, ⟨157, true, (14023/100000)⟩, ⟨457, false, (90943/200000)⟩, ⟨347, true, (228107/1000000)⟩, ⟨356, true, (96217/1000000)⟩, ⟨579, true, (131637/1000000)⟩, ⟨156, true, (138557/1000000)⟩, ⟨134, false, (337739/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [26, 38, 16, 49, 8, 13], ⟨17, true, (101191/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 41, 44, 49, 24, 42, 38], ⟨169, true, (140769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [32, 0, 44, 47, 17, 69], ⟨46, true, (7237/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [33, 1, 45, 48, 10, 35], ⟨136, false, (570527/1000000)⟩⟩, ⟨.polynomial 27, [4, 70, 61], ⟨25, true, (388111/1000000)⟩⟩, ⟨.polynomial 28, [2, 71, 53], ⟨45, true, (14677/40000)⟩⟩, ⟨.polynomial 30, [71, 5, 7], ⟨15, true, (334421/1000000)⟩⟩, ⟨.polynomial 31, [72, 69, 12], ⟨59, true, (317637/1000000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (317637/1000000)⟩, ⟨15, true, (334421/1000000)⟩, ⟨45, true, (14677/40000)⟩, ⟨25, true, (388111/1000000)⟩, ⟨136, false, (570527/1000000)⟩, ⟨46, true, (7237/40000)⟩, ⟨169, true, (140769/1000000)⟩, ⟨17, true, (101191/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [7, 71, 46], ⟨16, true, (287191/1000000)⟩⟩, ⟨.polynomial 33, [13, 25, 49], ⟨357, true, (328929/1000000)⟩⟩, ⟨.polynomial 34, [58, 55, 16], ⟨145, true, (324557/1000000)⟩⟩, ⟨.polynomial 35, [56, 53, 9], ⟨149, true, (326769/1000000)⟩⟩, ⟨.polynomial 36, [81, 62, 20, 34, 47], ⟨123, true, (29559/250000)⟩⟩, ⟨.polynomial 37, [74, 63, 0, 66, 20], ⟨235, true, (7323/62500)⟩⟩, ⟨.polynomial 6, [7, 71, 80, 72, 50], ⟨156, true, (138613/1000000)⟩⟩, ⟨.polynomial 7, [1, 0, 72, 65, 49], ⟨356, true, (96247/1000000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (96247/1000000)⟩, ⟨156, true, (138613/1000000)⟩, ⟨235, true, (7323/62500)⟩, ⟨123, true, (29559/250000)⟩, ⟨149, true, (326769/1000000)⟩, ⟨145, true, (324557/1000000)⟩, ⟨357, true, (328929/1000000)⟩, ⟨16, true, (287191/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [24, 54, 7, 65, 12], ⟨17, true, (101259/1000000)⟩⟩, ⟨.polynomial 39, [67, 61, 66, 6, 24], ⟨157, true, (28047/200000)⟩⟩, ⟨.polynomial 40, [12, 67, 65, 26, 83, 70, 51], ⟨47, true, (190943/1000000)⟩⟩, ⟨.polynomial 12, [76, 63, 59, 78, 31, 64, 50], ⟨267, true, (35373/250000)⟩⟩, ⟨.polynomial 13, [4, 64, 60, 72, 10, 65, 51], ⟨367, true, (34947/250000)⟩⟩, ⟨.polynomial 16, [2, 4, 65], ⟨14, true, (192601/500000)⟩⟩, ⟨.polynomial 17, [87, 5, 4], ⟨15, true, (167247/500000)⟩⟩, ⟨.polynomial 41, [6, 86, 61], ⟨16, true, (287259/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (287259/1000000)⟩, ⟨15, true, (167247/500000)⟩, ⟨14, true, (192601/500000)⟩, ⟨367, true, (34947/250000)⟩, ⟨267, true, (35373/250000)⟩, ⟨47, true, (190943/1000000)⟩, ⟨157, true, (28047/200000)⟩, ⟨17, true, (101259/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, true, (287259/1000000)⟩, ⟨15, true, (167247/500000)⟩, ⟨14, true, (192601/500000)⟩, ⟨367, true, (34947/250000)⟩, ⟨267, true, (35373/250000)⟩, ⟨157, true, (28047/200000)⟩, ⟨17, true, (101259/1000000)⟩, ⟨156, true, (138613/1000000)⟩, ⟨235, true, (7323/62500)⟩, ⟨149, true, (326769/1000000)⟩, ⟨59, true, (317637/1000000)⟩, ⟨25, true, (388111/1000000)⟩, ⟨136, false, (570527/1000000)⟩, ⟨26, true, (202111/1000000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 16, 19, 20, 24, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [43, 4, 26], ⟨257, true, (81873/250000)⟩⟩, ⟨.polynomial 20, [43, 5, 25], ⟨126, true, (81873/250000)⟩⟩, ⟨.polynomial 21, [37, 5, 26], ⟨136, true, (81447/250000)⟩⟩, ⟨.polynomial 22, [37, 34, 10], ⟨145, true, (324613/1000000)⟩⟩, ⟨.polynomial 24, [5], ⟨13, true, (167247/500000)⟩⟩, ⟨.polynomial 25, [1], ⟨134, false, (675387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [28, 49, 58, 19, 7, 50], ⟨156, true, (138623/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [21, 31, 56, 13, 17, 34, 32], ⟨579, true, (32913/250000)⟩⟩]
def state22 : List Endpoint := [⟨579, true, (32913/250000)⟩, ⟨156, true, (138623/1000000)⟩, ⟨134, false, (675387/1000000)⟩, ⟨13, true, (167247/500000)⟩, ⟨145, true, (324613/1000000)⟩, ⟨136, true, (81447/250000)⟩, ⟨126, true, (81873/250000)⟩, ⟨257, true, (81873/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [28, 1, 6, 51, 16, 44], ⟨356, true, (12031/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [29, 14, 51, 8, 56, 48, 47], ⟨347, true, (228119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [4, 40, 45, 0, 25, 27], ⟨457, false, (454699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 41, 46, 1, 47, 7], ⟨157, true, (140261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [31, 5, 9, 3, 67, 23, 66], ⟨26, true, (202691/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [25, 37, 16, 48, 8, 13], ⟨17, true, (2027/20000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 40, 43, 48, 23, 41, 37], ⟨169, true, (35203/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [31, 0, 43, 46, 17, 68], ⟨46, true, (90547/500000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (90547/500000)⟩, ⟨169, true, (35203/250000)⟩, ⟨17, true, (2027/20000)⟩, ⟨26, true, (202691/1000000)⟩, ⟨157, true, (140261/1000000)⟩, ⟨457, false, (454699/1000000)⟩, ⟨347, true, (228119/1000000)⟩, ⟨356, true, (12031/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [32, 1, 44, 47, 10, 34], ⟨136, false, (570503/1000000)⟩⟩, ⟨.polynomial 27, [4, 69, 60], ⟨25, true, (388691/1000000)⟩⟩, ⟨.polynomial 28, [2, 70, 52], ⟨45, true, (183547/500000)⟩⟩, ⟨.polynomial 30, [70, 5, 7], ⟨15, true, (334611/1000000)⟩⟩, ⟨.polynomial 31, [71, 68, 12], ⟨59, true, (79413/250000)⟩⟩, ⟨.polynomial 32, [7, 70, 45], ⟨16, true, (5747/20000)⟩⟩, ⟨.polynomial 33, [13, 25, 48], ⟨357, true, (82259/250000)⟩⟩, ⟨.polynomial 34, [57, 54, 16], ⟨145, true, (324623/1000000)⟩⟩]
def state24 : List Endpoint := [⟨145, true, (324623/1000000)⟩, ⟨357, true, (82259/250000)⟩, ⟨16, true, (5747/20000)⟩, ⟨59, true, (79413/250000)⟩, ⟨15, true, (334611/1000000)⟩, ⟨45, true, (183547/500000)⟩, ⟨25, true, (388691/1000000)⟩, ⟨136, false, (570503/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [55, 52, 9], ⟨149, true, (81703/250000)⟩⟩, ⟨.polynomial 36, [80, 61, 20, 33, 46], ⟨123, true, (118351/1000000)⟩⟩, ⟨.polynomial 37, [73, 62, 0, 65, 20], ⟨235, true, (23441/200000)⟩⟩, ⟨.polynomial 6, [7, 70, 79, 71, 49], ⟨156, true, (69319/500000)⟩⟩, ⟨.polynomial 7, [1, 0, 71, 64, 48], ⟨356, true, (1504/15625)⟩⟩, ⟨.polynomial 38, [24, 53, 7, 64, 12], ⟨17, true, (101369/1000000)⟩⟩, ⟨.polynomial 39, [66, 60, 65, 6, 24], ⟨157, true, (140263/1000000)⟩⟩, ⟨.polynomial 40, [12, 66, 64, 26, 82, 69, 50], ⟨47, true, (47779/250000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (47779/250000)⟩, ⟨157, true, (140263/1000000)⟩, ⟨17, true, (101369/1000000)⟩, ⟨356, true, (1504/15625)⟩, ⟨156, true, (69319/500000)⟩, ⟨235, true, (23441/200000)⟩, ⟨123, true, (118351/1000000)⟩, ⟨149, true, (81703/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨47, true, (47779/250000)⟩, ⟨157, true, (140263/1000000)⟩, ⟨17, true, (101369/1000000)⟩, ⟨356, true, (1504/15625)⟩, ⟨156, true, (69319/500000)⟩, ⟨235, true, (23441/200000)⟩, ⟨149, true, (81703/250000)⟩, ⟨357, true, (82259/250000)⟩, ⟨59, true, (79413/250000)⟩, ⟨25, true, (388691/1000000)⟩, ⟨136, false, (570503/1000000)⟩, ⟨26, true, (202691/1000000)⟩, ⟨257, true, (81873/250000)⟩, ⟨16, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 15, 19, 31, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 12, [42, 29, 25, 44, 12, 30, 16], ⟨267, true, (141497/1000000)⟩⟩, ⟨.polynomial 13, [4, 30, 26, 38, 8, 31, 17], ⟨367, true, (139807/1000000)⟩⟩, ⟨.polynomial 16, [2, 4, 31], ⟨14, true, (77097/200000)⟩⟩, ⟨.polynomial 17, [53, 5, 4], ⟨15, true, (41829/125000)⟩⟩, ⟨.polynomial 41, [6, 52, 27], ⟨16, true, (287369/1000000)⟩⟩, ⟨.polynomial 19, [47, 4, 30], ⟨257, true, (327497/1000000)⟩⟩, ⟨.polynomial 20, [47, 5, 29], ⟨126, true, (327497/1000000)⟩⟩, ⟨.polynomial 21, [41, 5, 30], ⟨136, true, (325807/1000000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (325807/1000000)⟩, ⟨126, true, (327497/1000000)⟩, ⟨257, true, (327497/1000000)⟩, ⟨16, true, (287369/1000000)⟩, ⟨15, true, (41829/125000)⟩, ⟨14, true, (77097/200000)⟩, ⟨367, true, (139807/1000000)⟩, ⟨267, true, (141497/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 22, [41, 38, 12], ⟨145, true, (162319/500000)⟩⟩, ⟨.polynomial 24, [5], ⟨13, true, (41829/125000)⟩⟩, ⟨.polynomial 25, [1], ⟨134, false, (337681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [32, 53, 62, 22, 7, 54], ⟨156, true, (138641/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [25, 35, 60, 14, 20, 38, 36], ⟨579, true, (65827/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [32, 1, 6, 55, 18, 48], ⟨356, true, (96257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [33, 15, 55, 8, 60, 52, 51], ⟨347, true, (228121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [4, 44, 49, 0, 29, 31], ⟨457, false, (90939/200000)⟩⟩]
def state27 : List Endpoint := [⟨457, false, (90939/200000)⟩, ⟨347, true, (228121/1000000)⟩, ⟨356, true, (96257/1000000)⟩, ⟨579, true, (65827/500000)⟩, ⟨156, true, (138641/1000000)⟩, ⟨134, false, (337681/500000)⟩, ⟨13, true, (41829/125000)⟩, ⟨145, true, (162319/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 45, 50, 1, 51, 7], ⟨157, true, (14027/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [35, 5, 9, 3, 71, 26, 70], ⟨26, true, (202913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [28, 41, 16, 52, 8, 13], ⟨17, true, (50697/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 44, 47, 52, 25, 45, 41], ⟨169, true, (70411/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [35, 0, 47, 50, 17, 72], ⟨46, true, (90571/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [36, 1, 48, 51, 10, 38], ⟨136, false, (8914/15625)⟩⟩, ⟨.polynomial 27, [4, 73, 64], ⟨25, true, (388913/1000000)⟩⟩, ⟨.polynomial 28, [2, 74, 56], ⟨45, true, (183571/500000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (183571/500000)⟩, ⟨25, true, (388913/1000000)⟩, ⟨136, false, (8914/15625)⟩, ⟨46, true, (90571/500000)⟩, ⟨169, true, (70411/500000)⟩, ⟨17, true, (50697/500000)⟩, ⟨26, true, (202913/1000000)⟩, ⟨157, true, (14027/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [74, 5, 7], ⟨15, true, (41833/125000)⟩⟩, ⟨.polynomial 31, [75, 72, 12], ⟨59, true, (158827/500000)⟩⟩, ⟨.polynomial 32, [7, 74, 49], ⟨16, true, (143697/500000)⟩⟩, ⟨.polynomial 33, [13, 25, 52], ⟨357, true, (41133/125000)⟩⟩, ⟨.polynomial 35, [58, 55, 8], ⟨149, true, (163411/500000)⟩⟩, ⟨.polynomial 36, [83, 64, 19, 34, 49], ⟨123, true, (118383/1000000)⟩⟩, ⟨.polynomial 37, [76, 65, 0, 68, 19], ⟨235, true, (23443/200000)⟩⟩, ⟨.polynomial 6, [6, 73, 82, 74, 52], ⟨156, true, (69323/500000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (69323/500000)⟩, ⟨235, true, (23443/200000)⟩, ⟨123, true, (118383/1000000)⟩, ⟨149, true, (163411/500000)⟩, ⟨357, true, (41133/125000)⟩, ⟨16, true, (143697/500000)⟩, ⟨59, true, (158827/500000)⟩, ⟨15, true, (41833/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨156, true, (69323/500000)⟩, ⟨235, true, (23443/200000)⟩, ⟨149, true, (163411/500000)⟩, ⟨357, true, (41133/125000)⟩, ⟨16, true, (143697/500000)⟩, ⟨59, true, (158827/500000)⟩, ⟨45, true, (183571/500000)⟩, ⟨25, true, (388913/1000000)⟩, ⟨136, false, (8914/15625)⟩, ⟨157, true, (14027/100000)⟩, ⟨13, true, (41829/125000)⟩, ⟨257, true, (327497/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 3, 4, 5, 6, 8, 9, 10, 15, 22, 26, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 7, [1, 0, 40, 33, 17], ⟨356, true, (96259/1000000)⟩⟩, ⟨.polynomial 38, [11, 22, 5, 33, 9], ⟨17, true, (507/5000)⟩⟩, ⟨.polynomial 40, [8, 34, 32, 12, 50, 37, 18], ⟨47, true, (38233/200000)⟩⟩, ⟨.polynomial 12, [43, 30, 26, 45, 14, 31, 17], ⟨267, true, (70749/500000)⟩⟩, ⟨.polynomial 13, [3, 31, 27, 39, 7, 32, 18], ⟨367, true, (34953/250000)⟩⟩, ⟨.polynomial 16, [2, 3, 32], ⟨14, true, (77113/200000)⟩⟩, ⟨.polynomial 17, [54, 4, 15], ⟨15, true, (33467/100000)⟩⟩, ⟨.polynomial 41, [5, 53, 28], ⟨16, true, (1437/5000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (1437/5000)⟩, ⟨15, true, (33467/100000)⟩, ⟨14, true, (77113/200000)⟩, ⟨367, true, (34953/250000)⟩, ⟨267, true, (70749/500000)⟩, ⟨47, true, (38233/200000)⟩, ⟨17, true, (507/5000)⟩, ⟨356, true, (96259/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [48, 4, 31], ⟨257, true, (163749/500000)⟩⟩, ⟨.polynomial 42, [8, 4, 32], ⟨357, true, (329071/1000000)⟩⟩, ⟨.polynomial 21, [42, 5, 31], ⟨136, true, (81453/250000)⟩⟩, ⟨.polynomial 22, [42, 39, 11], ⟨145, true, (162323/500000)⟩⟩, ⟨.polynomial 24, [5], ⟨13, true, (33467/100000)⟩⟩, ⟨.polynomial 25, [1], ⟨134, false, (337677/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [31, 23, 53, 5, 58, 50, 49], ⟨347, true, (114061/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [1, 42, 47, 0, 27, 29], ⟨457, false, (227347/500000)⟩⟩]
def state31 : List Endpoint := [⟨457, false, (227347/500000)⟩, ⟨347, true, (114061/500000)⟩, ⟨134, false, (337677/500000)⟩, ⟨13, true, (33467/100000)⟩, ⟨145, true, (162323/500000)⟩, ⟨136, true, (81453/250000)⟩, ⟨357, true, (329071/1000000)⟩, ⟨257, true, (163749/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [2, 43, 48, 1, 49, 4], ⟨157, true, (140273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [33, 17, 6, 16, 69, 24, 68], ⟨26, true, (202997/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [26, 39, 13, 50, 5, 10], ⟨17, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [3, 42, 45, 50, 21, 43, 39], ⟨169, true, (17603/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [33, 0, 45, 48, 14, 70], ⟨46, true, (36231/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [34, 1, 46, 49, 7, 36], ⟨136, false, (285247/500000)⟩⟩, ⟨.polynomial 27, [4, 71, 62], ⟨25, true, (388997/1000000)⟩⟩, ⟨.polynomial 28, [2, 72, 54], ⟨45, true, (73431/200000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (73431/200000)⟩, ⟨25, true, (388997/1000000)⟩, ⟨136, false, (285247/500000)⟩, ⟨46, true, (36231/200000)⟩, ⟨169, true, (17603/125000)⟩, ⟨17, true, (101407/1000000)⟩, ⟨26, true, (202997/1000000)⟩, ⟨157, true, (140273/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 30, [72, 5, 7], ⟨15, true, (8367/25000)⟩⟩, ⟨.polynomial 32, [6, 71, 46], ⟨16, true, (287407/1000000)⟩⟩, ⟨.polynomial 35, [54, 51, 6], ⟨149, true, (40853/125000)⟩⟩, ⟨.polynomial 36, [79, 60, 14, 28, 45], ⟨123, true, (14799/125000)⟩⟩, ⟨.polynomial 37, [72, 61, 0, 64, 14], ⟨235, true, (58609/500000)⟩⟩, ⟨.polynomial 6, [4, 69, 78, 70, 48], ⟨156, true, (17331/125000)⟩⟩, ⟨.polynomial 7, [1, 0, 70, 63, 47], ⟨356, true, (4813/50000)⟩⟩, ⟨.polynomial 38, [18, 52, 5, 63, 9], ⟨17, true, (3169/31250)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (3169/31250)⟩, ⟨356, true, (4813/50000)⟩, ⟨156, true, (17331/125000)⟩, ⟨235, true, (58609/500000)⟩, ⟨123, true, (14799/125000)⟩, ⟨149, true, (40853/125000)⟩, ⟨16, true, (287407/1000000)⟩, ⟨15, true, (8367/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨17, true, (3169/31250)⟩, ⟨356, true, (4813/50000)⟩, ⟨156, true, (17331/125000)⟩, ⟨149, true, (40853/125000)⟩, ⟨45, true, (73431/200000)⟩, ⟨25, true, (388997/1000000)⟩, ⟨136, false, (285247/500000)⟩, ⟨169, true, (17603/125000)⟩, ⟨157, true, (140273/1000000)⟩, ⟨13, true, (33467/100000)⟩, ⟨357, true, (329071/1000000)⟩, ⟨59, true, (158827/500000)⟩, ⟨149, false, (83825401853/151250000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 5, 8, 9, 10, 12, 15, 19, 22, 37, 45, 46, 48, 50, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [4, 26, 24, 9, 37, 28, 14], ⟨47, true, (191179/1000000)⟩⟩, ⟨.polynomial 13, [2, 22, 19, 29, 11, 23, 14], ⟨367, true, (139813/1000000)⟩⟩, ⟨.polynomial 16, [1, 2, 23], ⟨14, true, (385587/1000000)⟩⟩, ⟨.polynomial 17, [40, 3, 11], ⟨15, true, (334681/1000000)⟩⟩, ⟨.polynomial 41, [4, 39, 20], ⟨16, true, (17963/62500)⟩⟩, ⟨.polynomial 42, [6, 3, 23], ⟨357, true, (329073/1000000)⟩⟩, ⟨.polynomial 21, [32, 4, 22], ⟨136, true, (325813/1000000)⟩⟩, ⟨.polynomial 22, [32, 29, 9], ⟨145, true, (40581/125000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (40581/125000)⟩, ⟨136, true, (325813/1000000)⟩, ⟨357, true, (329073/1000000)⟩, ⟨16, true, (17963/62500)⟩, ⟨15, true, (334681/1000000)⟩, ⟨14, true, (385587/1000000)⟩, ⟨367, true, (139813/1000000)⟩, ⟨47, true, (191179/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [4], ⟨13, true, (334681/1000000)⟩⟩, ⟨.polynomial 25, [1], ⟨134, false, (84419/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [24, 12, 3, 11, 51, 15, 50], ⟨26, true, (50757/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [17, 27, 9, 37, 2, 6], ⟨17, true, (10141/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [24, 19, 31, 34, 9, 51], ⟨46, true, (181159/1000000)⟩⟩, ⟨.polynomial 27, [2, 51, 44], ⟨25, true, (97257/250000)⟩⟩, ⟨.polynomial 28, [1, 52, 39], ⟨45, true, (367159/1000000)⟩⟩, ⟨.polynomial 32, [3, 50, 31], ⟨16, true, (28741/100000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (28741/100000)⟩, ⟨45, true, (367159/1000000)⟩, ⟨25, true, (97257/250000)⟩, ⟨46, true, (181159/1000000)⟩, ⟨17, true, (10141/100000)⟩, ⟨26, true, (50757/250000)⟩, ⟨134, false, (84419/125000)⟩, ⟨13, true, (334681/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [7, 32, 0, 42, 22], ⟨17, true, (101411/1000000)⟩⟩, ⟨.polynomial 40, [2, 43, 41, 8, 54, 45, 31], ⟨47, true, (191183/1000000)⟩⟩, ⟨.polynomial 16, [0, 1, 39], ⟨14, true, (192797/500000)⟩⟩, ⟨.polynomial 17, [56, 2, 27], ⟨15, true, (83671/250000)⟩⟩, ⟨.polynomial 41, [3, 55, 36], ⟨16, true, (287411/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨13, true, (83671/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [36, 24, 15, 23, 63, 8, 62], ⟨26, true, (1269/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [37, 31, 49, 17, 64, 9, 63], ⟨27, true, (124409/1000000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (124409/1000000)⟩, ⟨26, true, (1269/6250)⟩, ⟨13, true, (83671/250000)⟩, ⟨16, true, (287411/1000000)⟩, ⟨15, true, (83671/250000)⟩, ⟨14, true, (192797/500000)⟩, ⟨47, true, (191183/1000000)⟩, ⟨17, true, (101411/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [36, 31, 43, 46, 5, 63], ⟨46, true, (4529/25000)⟩⟩, ⟨.polynomial 27, [2, 63, 56], ⟨25, true, (4863/12500)⟩⟩, ⟨.polynomial 43, [2, 60, 55], ⟨29, true, (310409/1000000)⟩⟩, ⟨.polynomial 28, [2, 65, 52], ⟨45, true, (9179/25000)⟩⟩, ⟨.polynomial 40, [0, 54, 52, 6, 65, 56, 42], ⟨47, true, (11949/62500)⟩⟩, ⟨.polynomial 16, [0, 12, 50], ⟨14, true, (77119/200000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (77119/200000)⟩, ⟨47, true, (11949/62500)⟩, ⟨45, true, (9179/25000)⟩, ⟨29, true, (310409/1000000)⟩, ⟨25, true, (4863/12500)⟩, ⟨46, true, (4529/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-83671/250000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-77119/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-158827/500000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((84419/125000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((84419/125000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-287411/1000000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((721/1000),[]), (1,[3, 8])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-101411/1000000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-4529/25000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-11949/62500),[])]
def factor13 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (4,9,1,7) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[3, 8]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation29
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (147792649/100000000)
end CoordinateRelation29
def factor29 : Polynomial := [((220/251),[2, 11]), ((15095954899/25100000000),[0, 2]), ((-15095954899/25100000000),[0, 10]), ((-147792649/100000000),[4, 11]), ((147792649/100000000),[10]), ((-147792649/100000000),[2])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (5564881/4000000)
end CoordinateRelation30
def factor30 : Polynomial := [((220/251),[2, 11]), ((-516785131/1004000000),[5, 10]), ((516785131/1004000000),[2, 5]), ((-5564881/4000000),[4, 11]), ((5564881/4000000),[10]), ((-5564881/4000000),[2])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-4863/12500),[])]
def factor33 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-310409/1000000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-40853/125000),[])]
def factor38 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-17331/125000),[])]
def factor40 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor43 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (83671/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((83671/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (77119/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((77119/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (158827/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((158827/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (84419/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((84419/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (40581/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((40581/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (287411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((287411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (101411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((101411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (4529/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((4529/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (11949/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((11949/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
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
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,9,1,7) [6] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (6059/10000) (147792649/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (6059/10000) (9179/25000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (9179/25000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (5697/10000) (5564881/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (5697/10000) (40581/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (40581/125000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (4863/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((4863/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (310409/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((310409/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (40853/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((40853/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (17331/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((17331/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((156193/1000000),(34871/125000)), ((120081/500000),(472869/1000000)), ((90871/125000),(20769/25000)), ((124203/250000),(352853/500000)), ((90871/125000),(20769/25000)), ((594533/1000000),(828177/1000000)), ((46843/100000),(675263/1000000)), ((123129/200000),(805149/1000000)), ((37527/250000),(38167/100000)), ((415687/1000000),(653617/1000000)), ((911409/1000000),1), ((156193/1000000),(365087/1000000)), ((138939/1000000),(91957/200000)), ((178021/200000),1)]

def box0 : Box := [((31/251),(144657/500000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(92879/125000)), ((355343/500000),(220/251)), ((5091/10000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(3213/6250)), ((85467/100000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(505349/1000000)⟩, ⟨1,0,false,(144657/500000)⟩, ⟨1,13,true,(85467/100000)⟩, ⟨2,5,true,(5091/10000)⟩, ⟨3,12,false,(3213/6250)⟩, ⟨4,4,true,(355343/500000)⟩, ⟨5,3,false,(411489/500000)⟩, ⟨6,3,false,(92879/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(144657/500000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(92879/125000)), ((355343/500000),(220/251)), ((5091/10000),(220/251)), ((381693/1000000),(220/251)), ((131969/250000),(220/251)), ((69377/500000),(551113/1000000)), ((22201/62500),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(3213/6250)), ((85467/100000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(381693/1000000)⟩, ⟨8,8,false,(551113/1000000)⟩, ⟨9,8,true,(67339/500000)⟩, ⟨10,7,true,(103283/250000)⟩, ⟨11,7,true,(209761/500000)⟩, ⟨12,9,true,(22201/62500)⟩, ⟨13,7,true,(131969/250000)⟩, ⟨14,8,true,(69377/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(144657/500000)), ((31/251),(138761/250000)), ((355343/500000),(424943/500000)), ((111239/250000),(92879/125000)), ((355343/500000),(220/251)), ((5091/10000),(220/251)), ((381693/1000000),(74633/100000)), ((131969/250000),(220/251)), ((69377/500000),(7199/15625)), ((92091/250000),(47811/62500)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(3213/6250)), ((85467/100000),1)]
def cutGroup2 : List Cut := [⟨15,6,false,(74633/100000)⟩, ⟨16,8,false,(7199/15625)⟩, ⟨17,9,false,(47811/62500)⟩, ⟨18,9,true,(92091/250000)⟩, ⟨19,2,true,(355343/500000)⟩, ⟨20,1,false,(138761/250000)⟩, ⟨21,2,false,(424943/500000)⟩, ⟨21,3,true,(111239/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(144657/500000)), ((62127/500000),(499349/1000000)), ((355343/500000),(424943/500000)), ((111239/250000),(92879/125000)), ((355343/500000),(424943/500000)), ((5091/10000),(27249/31250)), ((77153/200000),(74633/100000)), ((131969/250000),(220/251)), ((69377/500000),(7199/15625)), ((92091/250000),(711269/1000000)), ((702049/1000000),1), ((31/251),(210791/500000)), ((62127/500000),(3213/6250)), ((85467/100000),1)]
def cutGroup3 : List Cut := [⟨21,11,false,(210791/500000)⟩, ⟨22,4,false,(424943/500000)⟩, ⟨23,5,false,(27249/31250)⟩, ⟨24,12,true,(62127/500000)⟩, ⟨25,1,true,(62127/500000)⟩, ⟨26,6,true,(77153/200000)⟩, ⟨27,1,false,(499349/1000000)⟩, ⟨28,9,false,(711269/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32041/250000),(57257/200000)), ((28437/125000),(499349/1000000)), ((355343/500000),(424943/500000)), ((111239/250000),(92879/125000)), ((355343/500000),(424943/500000)), ((260981/500000),(27249/31250)), ((77153/200000),(74633/100000)), ((131969/250000),(220/251)), ((69377/500000),(7199/15625)), ((92091/250000),(711269/1000000)), ((750697/1000000),1), ((31/251),(210791/500000)), ((62127/500000),(3213/6250)), ((430763/500000),1)]
def cutGroup4 : List Cut := [⟨29,10,true,(149659/200000)⟩, ⟨30,10,true,(750697/1000000)⟩, ⟨31,0,true,(32041/250000)⟩, ⟨32,1,true,(201433/1000000)⟩, ⟨33,1,true,(28437/125000)⟩, ⟨0,5,true,(260981/500000)⟩, ⟨1,0,false,(57257/200000)⟩, ⟨1,13,true,(430763/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32041/250000),(57257/200000)), ((28437/125000),(499349/1000000)), ((355343/500000),(210833/250000)), ((470873/1000000),(92879/125000)), ((36129/50000),(424943/500000)), ((555293/1000000),(27249/31250)), ((77153/200000),(74633/100000)), ((131969/250000),(220/251)), ((69377/500000),(7199/15625)), ((92091/250000),(711269/1000000)), ((894029/1000000),1), ((149423/1000000),(210791/500000)), ((15629/125000),(15173/31250)), ((430763/500000),1)]
def cutGroup5 : List Cut := [⟨3,12,false,(15173/31250)⟩, ⟨34,12,true,(15629/125000)⟩, ⟨35,11,true,(149423/1000000)⟩, ⟨4,4,true,(36129/50000)⟩, ⟨4,5,true,(555293/1000000)⟩, ⟨36,2,false,(210833/250000)⟩, ⟨36,3,true,(470873/1000000)⟩, ⟨36,10,true,(894029/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((32041/250000),(57257/200000)), ((28437/125000),(499349/1000000)), ((355343/500000),(210833/250000)), ((470873/1000000),(721447/1000000)), ((36129/50000),(424943/500000)), ((555293/1000000),(108013/125000)), ((78107/200000),(74633/100000)), ((585287/1000000),(411369/500000)), ((141119/1000000),(7199/15625)), ((92091/250000),(711269/1000000)), ((894029/1000000),1), ((149423/1000000),(210791/500000)), ((15629/125000),(15173/31250)), ((430763/500000),1)]
def cutGroup6 : List Cut := [⟨5,3,false,(724227/1000000)⟩, ⟨6,3,false,(721447/1000000)⟩, ⟨37,5,false,(108013/125000)⟩, ⟨38,7,false,(871699/1000000)⟩, ⟨7,6,true,(78107/200000)⟩, ⟨39,7,false,(411369/500000)⟩, ⟨13,7,true,(585287/1000000)⟩, ⟨14,8,true,(141119/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((75507/500000),(57257/200000)), ((28437/125000),(499349/1000000)), ((36129/50000),(210833/250000)), ((470873/1000000),(721447/1000000)), ((36129/50000),(210833/250000)), ((555293/1000000),(108013/125000)), ((433019/1000000),(2779/4000)), ((585287/1000000),(411369/500000)), ((141119/1000000),(401261/1000000)), ((191177/500000),(711269/1000000)), ((894029/1000000),1), ((75507/500000),(210791/500000)), ((15629/125000),(15173/31250)), ((430763/500000),1)]
def cutGroup7 : List Cut := [⟨15,6,false,(2779/4000)⟩, ⟨16,8,false,(401261/1000000)⟩, ⟨18,9,true,(191177/500000)⟩, ⟨40,6,true,(433019/1000000)⟩, ⟨19,2,true,(36129/50000)⟩, ⟨19,4,false,(210833/250000)⟩, ⟨20,0,true,(75507/500000)⟩, ⟨41,11,true,(75507/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((152591/1000000),(57257/200000)), ((28437/125000),(48437/100000)), ((36129/50000),(418483/500000)), ((97249/200000),(721447/1000000)), ((36129/50000),(418483/500000)), ((555293/1000000),(108013/125000)), ((433019/1000000),(2779/4000)), ((585287/1000000),(411369/500000)), ((141119/1000000),(401261/1000000)), ((191177/500000),(340571/500000)), ((894029/1000000),1), ((75507/500000),(48277/125000)), ((65209/500000),(15173/31250)), ((430763/500000),1)]
def cutGroup8 : List Cut := [⟨21,2,false,(418483/500000)⟩, ⟨21,3,true,(97249/200000)⟩, ⟨21,11,false,(48277/125000)⟩, ⟨22,4,false,(418483/500000)⟩, ⟨24,12,true,(65209/500000)⟩, ⟨27,1,false,(48437/100000)⟩, ⟨28,9,false,(340571/500000)⟩, ⟨31,0,true,(152591/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((152591/1000000),(34871/125000)), ((120081/500000),(48437/100000)), ((36129/50000),(418483/500000)), ((97249/200000),(721447/1000000)), ((90871/125000),(418483/500000)), ((594533/1000000),(108013/125000)), ((433019/1000000),(2779/4000)), ((585287/1000000),(411369/500000)), ((141119/1000000),(401261/1000000)), ((191177/500000),(340571/500000)), ((894029/1000000),1), ((15583/100000),(48277/125000)), ((130707/1000000),(91957/200000)), ((178021/200000),1)]
def cutGroup9 : List Cut := [⟨33,1,true,(120081/500000)⟩, ⟨1,0,false,(34871/125000)⟩, ⟨1,12,false,(91957/200000)⟩, ⟨1,13,true,(178021/200000)⟩, ⟨34,12,true,(130707/1000000)⟩, ⟨35,11,true,(15583/100000)⟩, ⟨4,4,true,(90871/125000)⟩, ⟨4,5,true,(594533/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((152591/1000000),(34871/125000)), ((120081/500000),(48437/100000)), ((36129/50000),(417789/500000)), ((491061/1000000),(352853/500000)), ((90871/125000),(418483/500000)), ((594533/1000000),(828177/1000000)), ((433019/1000000),(2779/4000)), ((585287/1000000),(805149/1000000)), ((141119/1000000),(401261/1000000)), ((191177/500000),(340571/500000)), ((911409/1000000),1), ((15583/100000),(48277/125000)), ((138939/1000000),(91957/200000)), ((178021/200000),1)]
def cutGroup10 : List Cut := [⟨42,12,true,(138939/1000000)⟩, ⟨36,2,false,(417789/500000)⟩, ⟨36,3,true,(491061/1000000)⟩, ⟨36,10,true,(911409/1000000)⟩, ⟨5,3,false,(706381/1000000)⟩, ⟨6,3,false,(352853/500000)⟩, ⟨37,5,false,(828177/1000000)⟩, ⟨39,7,false,(805149/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((152591/1000000),(34871/125000)), ((120081/500000),(48437/100000)), ((36129/50000),(417789/500000)), ((491061/1000000),(352853/500000)), ((90871/125000),(418483/500000)), ((594533/1000000),(828177/1000000)), ((46843/100000),(675263/1000000)), ((123129/200000),(805149/1000000)), ((37527/250000),(38167/100000)), ((415687/1000000),(340571/500000)), ((911409/1000000),1), ((15583/100000),(48277/125000)), ((138939/1000000),(91957/200000)), ((178021/200000),1)]
def cutGroup11 : List Cut := [⟨9,8,true,(37527/250000)⟩, ⟨43,9,true,(98271/250000)⟩, ⟨12,9,true,(197291/500000)⟩, ⟨13,7,true,(123129/200000)⟩, ⟨15,6,false,(675263/1000000)⟩, ⟨16,8,false,(38167/100000)⟩, ⟨18,9,true,(415687/1000000)⟩, ⟨40,6,true,(46843/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((156193/1000000),(34871/125000)), ((120081/500000),(48437/100000)), ((90871/125000),(20769/25000)), ((124203/250000),(352853/500000)), ((90871/125000),(20769/25000)), ((594533/1000000),(828177/1000000)), ((46843/100000),(675263/1000000)), ((123129/200000),(805149/1000000)), ((37527/250000),(38167/100000)), ((415687/1000000),(340571/500000)), ((911409/1000000),1), ((156193/1000000),(365087/1000000)), ((138939/1000000),(91957/200000)), ((178021/200000),1)]
def cutGroup12 : List Cut := [⟨19,2,true,(90871/125000)⟩, ⟨19,4,false,(417789/500000)⟩, ⟨20,0,true,(156193/1000000)⟩, ⟨41,11,true,(156193/1000000)⟩, ⟨21,2,false,(20769/25000)⟩, ⟨21,3,true,(124203/250000)⟩, ⟨21,11,false,(365087/1000000)⟩, ⟨22,4,false,(20769/25000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨27,1,false,(472869/1000000)⟩, ⟨28,9,false,(653617/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hEPS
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  exact coordinate_bounds p hbox hs hstate37


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (5,0,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) true, Bracket.fact (2,7,9) false, Bracket.fact (4,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,7,9) false :: Bracket.fact (4,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-46928798197/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17658208317/125000000000))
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
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-62174368399/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1773790953/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-91737888341/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-40184269801/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-107995867029/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-30425462861/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-141783696667/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((35368870347/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-98046770011/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-180804959/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-196540022387/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-10341/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-172649/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((76994274603/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-21633238117/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-17191672489/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-283121415977/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((-43932487/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,6,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-567086461/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (7,8,9) true) :: tb20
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
  have hf23 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb24 := (Bracket.fact (5,0,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb24
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht24⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((24408124813/40000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb25 := (Bracket.fact (9,3,6) true) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨158, false, (962027923/1250000000)⟩, ⟨149, false, (90079529997/200000000000)⟩, ⟨145, false, (12166242449/25000000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨135, false, (20769/25000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨345, false, (34129/125000)⟩, ⟨126, false, (110741367003/200000000000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨59, false, (583763402547/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨49, false, (796481736759/1000000000000)⟩, ⟨45, false, (74523485851/125000000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨34, false, (7918560761/12500000000)⟩, ⟨29, false, (117706342697/250000000000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨23, false, (10297371429/62500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (90871/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12833757551/25000000000)⟩, ⟨345, true, (4231/25000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (334585329537/1000000000000)⟩, ⟨258, true, (307878648483/1000000000000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (548323768451/1000000000000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨239, true, (45234958079/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (31286955771/200000000000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (36600677103/62500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (63113/200000)⟩, ⟨45, true, (4581439239/12500000000)⟩, ⟨38, true, (142355705937/1000000000000)⟩, ⟨13, true, (5735141423/25000000000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨26, true, (91754199107/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (962027923/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((962027923/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (90079529997/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((90079529997/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (12166242449/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((12166242449/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (34129/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((34129/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (20769/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((20769/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (18754329177/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((18754329177/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (34129/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((34129/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (110741367003/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((110741367003/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (769266094707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((769266094707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (583763402547/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((583763402547/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (843807/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((843807/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (796481736759/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((796481736759/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (74523485851/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((74523485851/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (20769/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((20769/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (7918560761/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((7918560761/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (117706342697/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((117706342697/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (71588642061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((71588642061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (10297371429/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((10297371429/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (90871/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-90871/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (12833757551/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-12833757551/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (4231/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-4231/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (334585329537/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-334585329537/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (307878648483/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-307878648483/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (548323768451/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-548323768451/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (137282586977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-137282586977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (45234958079/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-45234958079/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (31286955771/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-31286955771/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (254099/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-254099/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (36600677103/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-36600677103/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (63113/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-63113/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (4581439239/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-4581439239/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (142355705937/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-142355705937/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (5735141423/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-5735141423/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (90871/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-90871/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (50476514149/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-50476514149/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (91754199107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-91754199107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(1,[25, 356]), (-1,[35, 256]), (-1,[56, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,4,6⟩
def clause : Clause := [[(1,[25, 456]), (-1,[45, 256]), (-1,[56, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(1,[25, 156]), (-1,[15, 256]), (-1,[56, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,6,8⟩
def clause : Clause := [[(1,[25, 568]), (-1,[56, 258]), (-1,[58, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (1,[126, 157]), (-1,[127, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 4 1 6 9
def clause : Clause := [[(-1,[146, 59]), (1,[169, 45]), (-1,[469, 15]), (-1,[149, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (-1,[256, 14]), (-1,[56, 124]), (1,[26, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 1 2 3 6 9
def clause : Clause := [[(-1,[236, 159]), (-1,[369, 125]), (1,[269, 135]), (-1,[239, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (1,[45, 367]), (-1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (-1,[256, 457]), (1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (-1,[256, 157]), (1,[257, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(-1,[567, 148]), (1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(1,[345, 168]), (-1,[458, 136]), (-1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [[(-1,[235, 158]), (-1,[125, 358]), (1,[258, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(-1,[256, 578]), (1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (-1,[56, 123]), (1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [[(-1,[236, 567]), (-1,[256, 367]), (1,[267, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (-1,[356, 467]), (1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (-1,[16, 238]), (1,[36, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 6 2 3 4 5
def clause : Clause := [[(-1,[234, 156]), (-1,[345, 126]), (1,[245, 136]), (-1,[235, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(-1,[235, 567]), (-1,[256, 357]), (1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (-1,[127, 567]), (1,[267, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(-1,[35, 168]), (-1,[358, 16]), (1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,3,5,8)
def clause : Clause := [[(1,[235]), (-1,[258]), (-1,[238]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    signed_clause hs C82.terms (by
      have h := p.upper_area.2
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 57, 42], ⟨25, true, (92377/250000)⟩⟩, ⟨.polynomial 1, [12, 51, 25], ⟨47, false, (212241/500000)⟩⟩, ⟨.polynomial 2, [70, 45, 69, 51, 18], ⟨123, true, (76979/500000)⟩⟩, ⟨.polynomial 3, [67, 38, 65, 40, 17], ⟨358, true, (28951/200000)⟩⟩, ⟨.polynomial 4, [53, 39, 51, 41, 7], ⟨234, true, (144197/1000000)⟩⟩, ⟨.polynomial 5, [65, 30, 64, 34, 6], ⟨46, true, (208459/1000000)⟩⟩, ⟨.polynomial 6, [70, 48, 63, 55, 22], ⟨356, true, (159311/1000000)⟩⟩, ⟨.polynomial 7, [68, 49, 64, 52, 23], ⟨456, true, (52051/500000)⟩⟩]
def state0 : List Endpoint := [⟨456, true, (52051/500000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨46, true, (208459/1000000)⟩, ⟨234, true, (144197/1000000)⟩, ⟨358, true, (28951/200000)⟩, ⟨123, true, (76979/500000)⟩, ⟨47, false, (212241/500000)⟩, ⟨25, true, (92377/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 50, 65, 51, 24], ⟨156, true, (158001/1000000)⟩⟩, ⟨.polynomial 9, [66, 49, 64, 51, 25], ⟨568, true, (14509/100000)⟩⟩, ⟨.polynomial 10, [7, 33, 53, 43, 14], ⟨127, true, (3797/40000)⟩⟩, ⟨.polynomial 11, [54, 30, 0, 2, 18], ⟨157, true, (2873/20000)⟩⟩, ⟨.polynomial 12, [68, 36, 62, 43, 10], ⟨579, true, (30563/250000)⟩⟩, ⟨.polynomial 13, [42, 67, 38, 71, 40, 70, 25], ⟨169, true, (32641/250000)⟩⟩, ⟨.polynomial 14, [40, 68, 38, 71, 39, 70, 26], ⟨679, true, (2031/20000)⟩⟩, ⟨.polynomial 15, [76, 48, 46, 78, 71, 51, 19], ⟨47, true, (8777/50000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (8777/50000)⟩, ⟨679, true, (2031/20000)⟩, ⟨169, true, (32641/250000)⟩, ⟨579, true, (30563/250000)⟩, ⟨157, true, (2873/20000)⟩, ⟨127, true, (3797/40000)⟩, ⟨568, true, (14509/100000)⟩, ⟨156, true, (158001/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 45, 58, 76, 73, 60, 18], ⟨26, true, (47141/200000)⟩⟩, ⟨.polynomial 17, [59, 45, 38, 61, 58, 46, 19], ⟨267, true, (43969/250000)⟩⟩, ⟨.polynomial 18, [66, 40, 50, 61, 64, 9, 22], ⟨269, true, (69109/500000)⟩⟩, ⟨.polynomial 19, [84, 40, 56, 70, 83, 45, 31], ⟨367, true, (202791/1000000)⟩⟩, ⟨.polynomial 20, [50, 0, 16, 46, 55, 41, 26], ⟨678, true, (75029/500000)⟩⟩, ⟨.polynomial 21, [89, 8, 70, 71, 85, 59, 37], ⟨379, true, (179163/1000000)⟩⟩, ⟨.polynomial 22, [5, 79, 64], ⟨25, true, (84341/200000)⟩⟩, ⟨.polynomial 23, [17, 80, 15], ⟨45, true, (405561/1000000)⟩⟩]
def state2 : List Endpoint := [⟨45, true, (405561/1000000)⟩, ⟨25, true, (84341/200000)⟩, ⟨379, true, (179163/1000000)⟩, ⟨678, true, (75029/500000)⟩, ⟨367, true, (202791/1000000)⟩, ⟨269, true, (69109/500000)⟩, ⟨267, true, (43969/250000)⟩, ⟨26, true, (47141/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 76, 52], ⟨14, true, (18077/50000)⟩⟩, ⟨.polynomial 25, [81, 77, 13], ⟨15, true, (6593/20000)⟩⟩, ⟨.polynomial 26, [82, 76, 13], ⟨59, true, (77063/250000)⟩⟩, ⟨.polynomial 27, [69, 9, 48], ⟨257, true, (90469/250000)⟩⟩, ⟨.polynomial 28, [70, 9, 48], ⟨259, true, (162109/500000)⟩⟩, ⟨.polynomial 29, [22, 9, 50], ⟨357, true, (227551/500000)⟩⟩, ⟨.polynomial 30, [23, 62, 50], ⟨359, true, (345311/1000000)⟩⟩, ⟨.polynomial 31, [64, 11, 50], ⟨136, true, (388791/1000000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (388791/1000000)⟩, ⟨359, true, (345311/1000000)⟩, ⟨357, true, (227551/500000)⟩, ⟨259, true, (162109/500000)⟩, ⟨257, true, (90469/250000)⟩, ⟨59, true, (77063/250000)⟩, ⟨15, true, (6593/20000)⟩, ⟨14, true, (18077/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 10, 50], ⟨139, true, (365163/1000000)⟩⟩, ⟨.polynomial 33, [25, 62, 24], ⟨145, true, (355103/1000000)⟩⟩, ⟨.polynomial 34, [63, 59, 20], ⟨149, true, (79141/250000)⟩⟩, ⟨.polynomial 35, [56, 25, 14], ⟨578, true, (97037/250000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (6593/20000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (644897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,3, true⟩, [54, 80, 95, 21, 106, 51], ⟨36, false, (545851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,9, false⟩, [55, 81, 96, 22, 54, 48], ⟨69, false, (470629/1000000)⟩⟩]
def state4 : List Endpoint := [⟨69, false, (470629/1000000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨134, false, (644897/1000000)⟩, ⟨13, true, (6593/20000)⟩, ⟨578, true, (97037/250000)⟩, ⟨149, true, (79141/250000)⟩, ⟨145, true, (355103/1000000)⟩, ⟨139, true, (365163/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨69, false, (470629/1000000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨134, false, (644897/1000000)⟩, ⟨13, true, (6593/20000)⟩, ⟨578, true, (97037/250000)⟩, ⟨149, true, (79141/250000)⟩, ⟨139, true, (365163/1000000)⟩, ⟨136, true, (388791/1000000)⟩, ⟨359, true, (345311/1000000)⟩, ⟨357, true, (227551/500000)⟩, ⟨259, true, (162109/500000)⟩, ⟨257, true, (90469/250000)⟩, ⟨59, true, (77063/250000)⟩, ⟨15, true, (6593/20000)⟩, ⟨14, true, (18077/50000)⟩, ⟨45, true, (405561/1000000)⟩, ⟨25, true, (84341/200000)⟩, ⟨367, true, (202791/1000000)⟩, ⟨26, true, (47141/200000)⟩, ⟨679, true, (2031/20000)⟩, ⟨157, true, (2873/20000)⟩, ⟨127, true, (3797/40000)⟩, ⟨568, true, (14509/100000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨46, true, (208459/1000000)⟩, ⟨234, true, (144197/1000000)⟩, ⟨358, true, (28951/200000)⟩, ⟨123, true, (76979/500000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨149, false, (90079529997/200000000000)⟩, ⟨145, false, (12166242449/25000000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨135, false, (20769/25000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨345, false, (34129/125000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨45, false, (74523485851/125000000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨23, false, (10297371429/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (90871/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12833757551/25000000000)⟩, ⟨345, true, (4231/25000)⟩, ⟨128, true, (334585329537/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (548323768451/1000000000000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨38, true, (142355705937/1000000000000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 25, 28, 29, 30, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 50, 52, 53, 56, 57, 59, 61, 62, 65, 66, 68, 69, 70, 73, 74, 75, 76, 77, 79, 82, 83, 84, 85, 87, 89, 90, 91, 93, 96, 97, 99, 102, 104, 105, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [39, 55, 65, 18, 3, 27, 32], ⟨136, false, (241211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,5, false⟩, [40, 56, 66, 19, 16, 59], ⟨456, true, (110443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [41, 57, 67, 20, 15, 58], ⟨156, true, (83113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,9, false⟩, [42, 58, 68, 21, 15, 13], ⟨569, true, (6419/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,4, false⟩, [4, 23, 65, 66, 28, 70], ⟨47, true, (178333/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [40, 25, 26, 16, 30, 58, 57], ⟨347, true, (320943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [8, 52, 55, 0, 66, 64, 41], ⟨257, false, (235579/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [9, 53, 56, 1, 60, 39], ⟨357, false, (141687/250000)⟩⟩]
def state5 : List Endpoint := [⟨357, false, (141687/250000)⟩, ⟨257, false, (235579/500000)⟩, ⟨347, true, (320943/1000000)⟩, ⟨47, true, (178333/1000000)⟩, ⟨569, true, (6419/62500)⟩, ⟨156, true, (83113/500000)⟩, ⟨456, true, (110443/1000000)⟩, ⟨136, false, (241211/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 54, 57, 2, 42, 38], ⟨457, false, (77133/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [11, 55, 58, 3, 15, 14], ⟨179, true, (98311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [42, 7, 17, 33, 81, 26, 80], ⟨26, true, (15427/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,5, true⟩, [3, 53, 28, 34, 71, 4], ⟨256, false, (183561/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 53, 29, 61, 15, 75], ⟨17, true, (117333/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [12, 54, 30, 62, 73, 48, 1], ⟨257, false, (229537/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 55, 31, 63, 64, 11], ⟨157, true, (172187/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 56, 32, 64, 23, 58, 11], ⟨579, true, (14351/100000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (14351/100000)⟩, ⟨157, true, (172187/1000000)⟩, ⟨257, false, (229537/500000)⟩, ⟨17, true, (117333/1000000)⟩, ⟨256, false, (183561/1000000)⟩, ⟨26, true, (15427/62500)⟩, ⟨179, true, (98311/1000000)⟩, ⟨457, false, (77133/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [7, 58, 61, 14, 21, 59, 6], ⟨169, true, (148431/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [46, 0, 61, 64, 31, 83], ⟨46, true, (6811/31250)⟩⟩, ⟨.polynomial 0, [7, 83, 73], ⟨25, true, (6763/15625)⟩⟩, ⟨.polynomial 38, [1, 84, 17], ⟨45, true, (84279/200000)⟩⟩, ⟨.polynomial 39, [15, 7, 66], ⟨14, true, (194333/500000)⟩⟩, ⟨.polynomial 40, [85, 8, 6], ⟨15, true, (9563/25000)⟩⟩, ⟨.polynomial 41, [86, 83, 6], ⟨59, true, (32951/100000)⟩⟩, ⟨.polynomial 42, [10, 85, 64], ⟨16, true, (303333/1000000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (303333/1000000)⟩, ⟨59, true, (32951/100000)⟩, ⟨15, true, (9563/25000)⟩, ⟨14, true, (194333/500000)⟩, ⟨45, true, (84279/200000)⟩, ⟨25, true, (6763/15625)⟩, ⟨46, true, (6811/31250)⟩, ⟨169, true, (148431/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨16, true, (303333/1000000)⟩, ⟨59, true, (32951/100000)⟩, ⟨15, true, (9563/25000)⟩, ⟨14, true, (194333/500000)⟩, ⟨45, true, (84279/200000)⟩, ⟨25, true, (6763/15625)⟩, ⟨169, true, (148431/1000000)⟩, ⟨157, true, (172187/1000000)⟩, ⟨257, false, (229537/500000)⟩, ⟨156, true, (83113/500000)⟩, ⟨456, true, (110443/1000000)⟩, ⟨136, false, (241211/500000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨134, false, (644897/1000000)⟩, ⟨13, true, (6593/20000)⟩, ⟨578, true, (97037/250000)⟩, ⟨136, true, (388791/1000000)⟩, ⟨357, true, (227551/500000)⟩, ⟨257, true, (90469/250000)⟩, ⟨568, true, (14509/100000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨234, true, (144197/1000000)⟩, ⟨358, true, (28951/200000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨149, false, (90079529997/200000000000)⟩, ⟨145, false, (12166242449/25000000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨135, false, (20769/25000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨345, false, (34129/125000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨45, false, (74523485851/125000000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨23, false, (10297371429/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (90871/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12833757551/25000000000)⟩, ⟨345, true, (4231/25000)⟩, ⟨128, true, (334585329537/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (548323768451/1000000000000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨38, true, (142355705937/1000000000000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 9, 10, 21, 22, 23, 25, 26, 27, 28, 31, 33, 35, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [10, 41, 9], ⟨145, true, (369669/1000000)⟩⟩, ⟨.polynomial 44, [11, 40, 38], ⟨457, true, (296443/1000000)⟩⟩, ⟨.polynomial 45, [43, 40, 8], ⟨149, true, (334431/1000000)⟩⟩, ⟨.polynomial 46, [66, 47, 17, 57, 36], ⟨123, true, (2847/15625)⟩⟩, ⟨.polynomial 47, [18, 26, 63, 48, 37], ⟨138, true, (182009/1000000)⟩⟩, ⟨.polynomial 48, [52, 0, 50, 49, 18], ⟨358, true, (152599/1000000)⟩⟩, ⟨.polynomial 49, [52, 48, 51, 5, 35], ⟨148, true, (300773/1000000)⟩⟩, ⟨.polynomial 50, [59, 44, 56, 5, 15], ⟨456, true, (4627/40000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (4627/40000)⟩, ⟨148, true, (300773/1000000)⟩, ⟨358, true, (152599/1000000)⟩, ⟨138, true, (182009/1000000)⟩, ⟨123, true, (2847/15625)⟩, ⟨149, true, (334431/1000000)⟩, ⟨457, true, (296443/1000000)⟩, ⟨145, true, (369669/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [58, 45, 57, 15, 16], ⟨156, true, (175473/1000000)⟩⟩, ⟨.polynomial 52, [23, 45, 9, 52, 20], ⟨17, true, (15253/125000)⟩⟩, ⟨.polynomial 10, [6, 17, 60, 53, 37], ⟨127, true, (23091/200000)⟩⟩, ⟨.polynomial 13, [52, 12, 49, 13, 8, 68, 43], ⟨169, true, (81619/500000)⟩⟩, ⟨.polynomial 15, [16, 55, 10, 26, 68, 58, 39], ⟨47, true, (22227/100000)⟩⟩, ⟨.polynomial 16, [18, 54, 62, 16, 70, 64, 38], ⟨26, true, (16361/62500)⟩⟩, ⟨.polynomial 17, [63, 54, 51, 65, 32, 55, 39], ⟨267, true, (95857/500000)⟩⟩, ⟨.polynomial 53, [35, 55, 52, 61, 32, 56, 40], ⟨367, true, (107759/500000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (107759/500000)⟩, ⟨267, true, (95857/500000)⟩, ⟨26, true, (16361/62500)⟩, ⟨47, true, (22227/100000)⟩, ⟨169, true, (81619/500000)⟩, ⟨127, true, (23091/200000)⟩, ⟨17, true, (15253/125000)⟩, ⟨156, true, (175473/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [53, 9, 31, 57, 35, 56, 41], ⟨678, true, (159381/1000000)⟩⟩, ⟨.polynomial 55, [59, 33, 11, 58, 62, 8, 46], ⟨168, true, (244177/1000000)⟩⟩, ⟨.polynomial 56, [78, 54, 38, 8, 75, 61, 30], ⟨157, true, (43829/250000)⟩⟩, ⟨.polynomial 57, [54, 24, 52], ⟨235, false, (281343/500000)⟩⟩, ⟨.polynomial 22, [6, 77, 69], ⟨25, true, (13993/31250)⟩⟩, ⟨.polynomial 24, [8, 11, 61], ⟨14, true, (218647/500000)⟩⟩, ⟨.polynomial 25, [78, 12, 3], ⟨15, true, (19517/50000)⟩⟩, ⟨.polynomial 58, [13, 78, 59], ⟨16, true, (38503/125000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (38503/125000)⟩, ⟨15, true, (19517/50000)⟩, ⟨14, true, (218647/500000)⟩, ⟨25, true, (13993/31250)⟩, ⟨235, false, (281343/500000)⟩, ⟨157, true, (43829/250000)⟩, ⟨168, true, (244177/1000000)⟩, ⟨678, true, (159381/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [73, 9, 61], ⟨257, true, (188857/500000)⟩⟩, ⟨.polynomial 59, [14, 10, 61], ⟨126, true, (400169/1000000)⟩⟩, ⟨.polynomial 29, [46, 10, 63], ⟨357, true, (467829/1000000)⟩⟩, ⟨.polynomial 31, [70, 11, 63], ⟨136, true, (200759/500000)⟩⟩, ⟨.polynomial 33, [20, 69, 19], ⟨145, true, (96037/250000)⟩⟩, ⟨.polynomial 60, [21, 68, 66], ⟨457, true, (12067/40000)⟩⟩, ⟨.polynomial 35, [67, 49, 13], ⟨578, true, (397471/1000000)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (19517/50000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (19517/50000)⟩, ⟨578, true, (397471/1000000)⟩, ⟨457, true, (12067/40000)⟩, ⟨145, true, (96037/250000)⟩, ⟨136, true, (200759/500000)⟩, ⟨357, true, (467829/1000000)⟩, ⟨126, true, (400169/1000000)⟩, ⟨257, true, (188857/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [3], ⟨134, false, (153963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [67, 82, 90, 19, 1, 29, 60], ⟨136, false, (467979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [68, 83, 91, 20, 11, 84], ⟨156, true, (176081/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [65, 0, 9, 84, 88, 29, 30], ⟨368, true, (134763/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 17, 25, 11, 57, 83, 82], ⟨347, true, (329211/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [45, 74, 22, 86, 89, 7], ⟨456, true, (23347/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [46, 75, 23, 87, 88, 19], ⟨156, true, (176107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [6, 79, 82, 2, 93, 91, 69], ⟨257, false, (457099/1000000)⟩⟩]
def state12 : List Endpoint := [⟨257, false, (457099/1000000)⟩, ⟨156, true, (176107/1000000)⟩, ⟨456, true, (23347/200000)⟩, ⟨347, true, (329211/1000000)⟩, ⟨368, true, (134763/1000000)⟩, ⟨156, true, (176081/1000000)⟩, ⟨136, false, (467979/1000000)⟩, ⟨134, false, (153963/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨257, false, (457099/1000000)⟩, ⟨156, true, (176107/1000000)⟩, ⟨456, true, (23347/200000)⟩, ⟨347, true, (329211/1000000)⟩, ⟨368, true, (134763/1000000)⟩, ⟨136, false, (467979/1000000)⟩, ⟨134, false, (153963/250000)⟩, ⟨13, true, (19517/50000)⟩, ⟨578, true, (397471/1000000)⟩, ⟨136, true, (200759/500000)⟩, ⟨357, true, (467829/1000000)⟩, ⟨257, true, (188857/500000)⟩, ⟨16, true, (38503/125000)⟩, ⟨14, true, (218647/500000)⟩, ⟨25, true, (13993/31250)⟩, ⟨235, false, (281343/500000)⟩, ⟨168, true, (244177/1000000)⟩, ⟨367, true, (107759/500000)⟩, ⟨169, true, (81619/500000)⟩, ⟨148, true, (300773/1000000)⟩, ⟨358, true, (152599/1000000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨568, true, (14509/100000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨234, true, (144197/1000000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨149, false, (90079529997/200000000000)⟩, ⟨145, false, (12166242449/25000000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨135, false, (20769/25000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨345, false, (34129/125000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨23, false, (10297371429/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (90871/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4231/25000)⟩, ⟨128, true, (334585329537/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (548323768451/1000000000000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 20, 22, 24, 28, 33, 34, 52, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [6, 41, 44, 3, 47, 29], ⟨357, false, (554297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [30, 2, 10, 24, 63, 15, 62], ⟨26, true, (66117/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,5, true⟩, [1, 40, 19, 25, 56, 2], ⟨256, false, (160049/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 40, 20, 47, 10, 15], ⟨17, true, (138783/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [9, 41, 21, 48, 58, 36, 1], ⟨257, false, (444829/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [10, 42, 22, 49, 10], ⟨367, false, (281979/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 43, 23, 50, 51, 7], ⟨157, true, (35893/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [33, 25, 46, 49, 20, 65], ⟨46, true, (116797/500000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (116797/500000)⟩, ⟨157, true, (35893/200000)⟩, ⟨367, false, (281979/1000000)⟩, ⟨257, false, (444829/1000000)⟩, ⟨17, true, (138783/1000000)⟩, ⟨256, false, (160049/1000000)⟩, ⟨26, true, (66117/250000)⟩, ⟨357, false, (554297/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [6, 65, 57], ⟨25, true, (112617/250000)⟩⟩, ⟨.polynomial 38, [1, 66, 11], ⟨45, true, (443329/1000000)⟩⟩, ⟨.polynomial 40, [66, 6, 3], ⟨15, true, (25703/62500)⟩⟩, ⟨.polynomial 42, [7, 66, 48], ⟨16, true, (324783/1000000)⟩⟩, ⟨.polynomial 61, [15, 56, 53], ⟨134, true, (515211/1000000)⟩⟩, ⟨.polynomial 62, [23, 57, 6], ⟨135, true, (370147/500000)⟩⟩, ⟨.polynomial 43, [16, 56, 15], ⟨145, true, (192921/500000)⟩⟩, ⟨.polynomial 44, [17, 55, 53], ⟨457, true, (60547/200000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (60547/200000)⟩, ⟨145, true, (192921/500000)⟩, ⟨135, true, (370147/500000)⟩, ⟨134, true, (515211/1000000)⟩, ⟨16, true, (324783/1000000)⟩, ⟨15, true, (25703/62500)⟩, ⟨45, true, (443329/1000000)⟩, ⟨25, true, (112617/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 63, [17, 38, 32], ⟨158, true, (282687/500000)⟩⟩, ⟨.polynomial 46, [79, 3, 24, 71, 51], ⟨123, true, (202263/1000000)⟩⟩, ⟨.polynomial 64, [80, 38, 77, 71, 33], ⟨38, true, (145373/1000000)⟩⟩, ⟨.polynomial 65, [26, 23, 0, 28, 40], ⟨138, true, (203303/1000000)⟩⟩, ⟨.polynomial 48, [67, 0, 66, 6, 26], ⟨358, true, (8383/50000)⟩⟩, ⟨.polynomial 66, [81, 64, 11, 67, 52], ⟨48, true, (36069/125000)⟩⟩, ⟨.polynomial 67, [46, 41, 73, 68, 28], ⟨248, true, (76613/500000)⟩⟩, ⟨.polynomial 49, [10, 66, 69, 8, 54], ⟨148, true, (76729/250000)⟩⟩]
def state15 : List Endpoint := [⟨148, true, (76729/250000)⟩, ⟨248, true, (76613/500000)⟩, ⟨48, true, (36069/125000)⟩, ⟨358, true, (8383/50000)⟩, ⟨138, true, (203303/1000000)⟩, ⟨38, true, (145373/1000000)⟩, ⟨123, true, (202263/1000000)⟩, ⟨158, true, (282687/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 68, [78, 7, 74, 3, 53], ⟨258, true, (156493/500000)⟩⟩, ⟨.polynomial 50, [77, 63, 74, 9, 20], ⟨456, true, (24139/200000)⟩⟩, ⟨.polynomial 69, [75, 34, 1, 64, 21], ⟨568, true, (74267/500000)⟩⟩, ⟨.polynomial 70, [13, 70, 6, 12, 52], ⟨345, true, (17351/100000)⟩⟩, ⟨.polynomial 71, [35, 11, 17, 8, 57], ⟨18, true, (183143/500000)⟩⟩, ⟨.polynomial 52, [36, 66, 17, 73, 34], ⟨17, true, (71057/500000)⟩⟩, ⟨.polynomial 10, [12, 23, 80, 74, 59], ⟨127, true, (15173/125000)⟩⟩, ⟨.polynomial 72, [54, 68, 40, 69, 25], ⟨156, true, (23121/125000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (23121/125000)⟩, ⟨127, true, (15173/125000)⟩, ⟨17, true, (71057/500000)⟩, ⟨18, true, (183143/500000)⟩, ⟨345, true, (17351/100000)⟩, ⟨568, true, (74267/500000)⟩, ⟨456, true, (24139/200000)⟩, ⟨258, true, (156493/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨156, true, (23121/125000)⟩, ⟨127, true, (15173/125000)⟩, ⟨17, true, (71057/500000)⟩, ⟨18, true, (183143/500000)⟩, ⟨345, true, (17351/100000)⟩, ⟨568, true, (74267/500000)⟩, ⟨456, true, (24139/200000)⟩, ⟨148, true, (76729/250000)⟩, ⟨248, true, (76613/500000)⟩, ⟨48, true, (36069/125000)⟩, ⟨358, true, (8383/50000)⟩, ⟨138, true, (203303/1000000)⟩, ⟨38, true, (145373/1000000)⟩, ⟨123, true, (202263/1000000)⟩, ⟨457, true, (60547/200000)⟩, ⟨145, true, (192921/500000)⟩, ⟨135, true, (370147/500000)⟩, ⟨134, true, (515211/1000000)⟩, ⟨15, true, (25703/62500)⟩, ⟨25, true, (112617/250000)⟩, ⟨367, false, (281979/1000000)⟩, ⟨257, false, (444829/1000000)⟩, ⟨368, true, (134763/1000000)⟩, ⟨134, false, (153963/250000)⟩, ⟨13, true, (19517/50000)⟩, ⟨136, true, (200759/500000)⟩, ⟨357, true, (467829/1000000)⟩, ⟨257, true, (188857/500000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨234, true, (144197/1000000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨145, false, (12166242449/25000000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨135, false, (20769/25000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨345, false, (34129/125000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨23, false, (10297371429/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (334585329537/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (548323768451/1000000000000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 26, 27, 36, 38, 39, 41, 42, 43, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 80, 81, 83, 84, 85, 86, 88, 89, 91, 92, 94] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 73, [26, 42, 48, 43, 20], ⟨157, true, (23121/125000)⟩⟩, ⟨.polynomial 74, [5, 51, 16, 55, 17, 9, 24], ⟨258, true, (336719/1000000)⟩⟩, ⟨.polynomial 75, [21, 27, 53, 26, 59, 15, 36], ⟨26, true, (35507/125000)⟩⟩, ⟨.polynomial 76, [60, 51, 46, 27, 59, 28, 37], ⟨67, true, (6191/62500)⟩⟩, ⟨.polynomial 77, [57, 52, 18, 17, 31, 21, 38], ⟨247, true, (5292/15625)⟩⟩, ⟨.polynomial 17, [56, 50, 48, 57, 32, 51, 37], ⟨267, true, (9737/50000)⟩⟩, ⟨.polynomial 53, [35, 51, 49, 23, 32, 52, 38], ⟨367, true, (109153/500000)⟩⟩, ⟨.polynomial 55, [54, 32, 17, 53, 56, 7, 43], ⟨168, true, (64219/250000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (64219/250000)⟩, ⟨367, true, (109153/500000)⟩, ⟨267, true, (9737/50000)⟩, ⟨247, true, (5292/15625)⟩, ⟨67, true, (6191/62500)⟩, ⟨26, true, (35507/125000)⟩, ⟨258, true, (336719/1000000)⟩, ⟨157, true, (23121/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [55, 1, 18, 52, 57, 51, 44], ⟨678, true, (32629/200000)⟩⟩, ⟨.polynomial 78, [67, 1, 27, 31, 33, 14, 43], ⟨68, true, (90321/250000)⟩⟩, ⟨.polynomial 57, [51, 29, 49], ⟨235, false, (10901/20000)⟩⟩, ⟨.polynomial 22, [8, 68, 62], ⟨25, true, (58757/125000)⟩⟩, ⟨.polynomial 25, [68, 14, 11], ⟨15, true, (210041/500000)⟩⟩, ⟨.polynomial 79, [70, 3, 18], ⟨58, true, (301409/500000)⟩⟩, ⟨.polynomial 58, [16, 10, 56], ⟨16, true, (33417/100000)⟩⟩, ⟨.polynomial 27, [66, 9, 58], ⟨257, true, (19037/50000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (19037/50000)⟩, ⟨16, true, (33417/100000)⟩, ⟨58, true, (301409/500000)⟩, ⟨15, true, (210041/500000)⟩, ⟨25, true, (58757/125000)⟩, ⟨235, false, (10901/20000)⟩, ⟨68, true, (90321/250000)⟩, ⟨678, true, (32629/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [17, 10, 58], ⟨126, true, (102281/250000)⟩⟩, ⟨.polynomial 80, [40, 52, 24], ⟨138, false, (458971/1000000)⟩⟩, ⟨.polynomial 81, [47, 43, 18], ⟨135, true, (745797/1000000)⟩⟩, ⟨.polynomial 29, [48, 12, 62], ⟨357, true, (470617/1000000)⟩⟩, ⟨.polynomial 31, [68, 13, 62], ⟨136, true, (202153/500000)⟩⟩, ⟨.polynomial 33, [27, 67, 21], ⟨145, true, (398663/1000000)⟩⟩, ⟨.polynomial 60, [28, 66, 65], ⟨457, true, (61339/200000)⟩⟩, ⟨.polynomial 35, [66, 28, 14], ⟨578, true, (404679/1000000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (404679/1000000)⟩, ⟨457, true, (61339/200000)⟩, ⟨145, true, (398663/1000000)⟩, ⟨136, true, (202153/500000)⟩, ⟨357, true, (470617/1000000)⟩, ⟨135, true, (745797/1000000)⟩, ⟨138, false, (458971/1000000)⟩, ⟨126, true, (102281/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [11], ⟨13, true, (210041/500000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (601337/1000000)⟩⟩, ⟨.polynomial 37, [43], ⟨145, false, (484789/1000000)⟩⟩, ⟨.polynomial 82, [31], ⟨135, false, (82649/100000)⟩⟩, ⟨.polynomial 82, [9], ⟨345, false, (254203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [69, 80, 86, 26, 4, 42, 1], ⟨136, false, (457009/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [67, 30, 13, 81, 60, 34, 47], ⟨346, true, (1279/6250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [68, 31, 14, 82, 85, 41, 42], ⟨368, true, (146041/1000000)⟩⟩]
def state20 : List Endpoint := [⟨368, true, (146041/1000000)⟩, ⟨346, true, (1279/6250)⟩, ⟨136, false, (457009/1000000)⟩, ⟨345, false, (254203/1000000)⟩, ⟨135, false, (82649/100000)⟩, ⟨145, false, (484789/1000000)⟩, ⟨134, false, (601337/1000000)⟩, ⟨13, true, (210041/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [69, 31, 33, 16, 62, 36, 49], ⟨347, true, (332451/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [54, 76, 27, 84, 86, 10], ⟨456, true, (121523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [55, 77, 28, 85, 32, 10], ⟨568, true, (155003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [9, 80, 83, 2, 39, 7], ⟨357, false, (272007/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,5, true⟩, [0, 79, 29, 65, 91, 57], ⟨256, false, (73421/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,5, true⟩, [1, 80, 30, 66, 1], ⟨356, false, (58177/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 80, 31, 86, 13, 23], ⟨17, true, (9593/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [9, 81, 32, 87, 94, 76, 2], ⟨257, false, (434353/1000000)⟩⟩]
def state21 : List Endpoint := [⟨257, false, (434353/1000000)⟩, ⟨17, true, (9593/62500)⟩, ⟨356, false, (58177/250000)⟩, ⟨256, false, (73421/500000)⟩, ⟨357, false, (272007/500000)⟩, ⟨568, true, (155003/1000000)⟩, ⟨456, true, (121523/1000000)⟩, ⟨347, true, (332451/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨257, false, (434353/1000000)⟩, ⟨17, true, (9593/62500)⟩, ⟨356, false, (58177/250000)⟩, ⟨568, true, (155003/1000000)⟩, ⟨456, true, (121523/1000000)⟩, ⟨347, true, (332451/1000000)⟩, ⟨368, true, (146041/1000000)⟩, ⟨346, true, (1279/6250)⟩, ⟨136, false, (457009/1000000)⟩, ⟨345, false, (254203/1000000)⟩, ⟨135, false, (82649/100000)⟩, ⟨145, false, (484789/1000000)⟩, ⟨134, false, (601337/1000000)⟩, ⟨13, true, (210041/500000)⟩, ⟨136, true, (202153/500000)⟩, ⟨357, true, (470617/1000000)⟩, ⟨135, true, (745797/1000000)⟩, ⟨138, false, (458971/1000000)⟩, ⟨126, true, (102281/250000)⟩, ⟨257, true, (19037/50000)⟩, ⟨58, true, (301409/500000)⟩, ⟨25, true, (58757/125000)⟩, ⟨235, false, (10901/20000)⟩, ⟨367, true, (109153/500000)⟩, ⟨267, true, (9737/50000)⟩, ⟨247, true, (5292/15625)⟩, ⟨67, true, (6191/62500)⟩, ⟨156, true, (23121/125000)⟩, ⟨18, true, (183143/500000)⟩, ⟨345, true, (17351/100000)⟩, ⟨148, true, (76729/250000)⟩, ⟨48, true, (36069/125000)⟩, ⟨358, true, (8383/50000)⟩, ⟨38, true, (145373/1000000)⟩, ⟨123, true, (202263/1000000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨234, true, (144197/1000000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33, 34, 35, 36, 40, 43, 44, 47, 49, 50, 52, 53, 68, 69, 70, 71, 73, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 45, 23, 51, 34, 18], ⟨127, true, (24883/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [9, 46, 24, 52, 11, 3], ⟨357, false, (537469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [10, 47, 25, 53, 10], ⟨367, false, (271009/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 48, 26, 54, 19, 30], ⟨157, true, (189407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,8, false⟩, [15, 31, 53, 8, 35, 24, 32], ⟨68, true, (14733/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [16, 32, 54, 9, 42, 61, 39], ⟨236, true, (35967/200000)⟩⟩, ⟨.polynomial 83, [64, 1, 9], ⟨58, true, (77041/125000)⟩⟩, ⟨.polynomial 42, [8, 33, 52], ⟨16, true, (43193/125000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (43193/125000)⟩, ⟨58, true, (77041/125000)⟩, ⟨236, true, (35967/200000)⟩, ⟨68, true, (14733/40000)⟩, ⟨157, true, (189407/1000000)⟩, ⟨367, false, (271009/1000000)⟩, ⟨357, false, (537469/1000000)⟩, ⟨127, true, (24883/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 84, [33, 7, 56], ⟨124, true, (556103/1000000)⟩⟩, ⟨.polynomial 85, [9, 62, 55], ⟨267, false, (248353/1000000)⟩⟩, ⟨.polynomial 86, [9, 34, 55], ⟨126, true, (82431/200000)⟩⟩, ⟨.polynomial 61, [16, 62, 59], ⟨134, true, (518451/1000000)⟩⟩, ⟨.polynomial 62, [27, 63, 8], ⟨135, true, (11766/15625)⟩⟩, ⟨.polynomial 87, [11, 36, 59], ⟨356, false, (226163/1000000)⟩⟩, ⟨.polynomial 43, [18, 63, 41], ⟨145, true, (399491/1000000)⟩⟩, ⟨.polynomial 44, [19, 62, 61], ⟨457, true, (307523/1000000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (307523/1000000)⟩, ⟨145, true, (399491/1000000)⟩, ⟨356, false, (226163/1000000)⟩, ⟨135, true, (11766/15625)⟩, ⟨134, true, (518451/1000000)⟩, ⟨126, true, (82431/200000)⟩, ⟨267, false, (248353/1000000)⟩, ⟨124, true, (556103/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 88, [77, 9, 37, 49, 59], ⟨28, true, (151249/1000000)⟩⟩, ⟨.polynomial 46, [78, 4, 30, 73, 60], ⟨123, true, (42557/200000)⟩⟩, ⟨.polynomial 64, [79, 50, 77, 73, 40], ⟨38, true, (152647/1000000)⟩⟩, ⟨.polynomial 65, [32, 25, 0, 33, 54], ⟨138, true, (45091/200000)⟩⟩, ⟨.polynomial 89, [2, 72, 75, 8, 37], ⟨234, true, (18521/125000)⟩⟩, ⟨.polynomial 48, [50, 1, 73, 8, 33], ⟨358, true, (22689/125000)⟩⟩, ⟨.polynomial 67, [1, 52, 13, 74, 34], ⟨248, true, (161627/1000000)⟩⟩, ⟨.polynomial 49, [11, 73, 75, 8, 32], ⟨148, true, (83957/250000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (83957/250000)⟩, ⟨248, true, (161627/1000000)⟩, ⟨358, true, (22689/125000)⟩, ⟨234, true, (18521/125000)⟩, ⟨138, true, (45091/200000)⟩, ⟨38, true, (152647/1000000)⟩, ⟨123, true, (42557/200000)⟩, ⟨28, true, (151249/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [11, 74, 2, 9, 62], ⟨345, true, (46303/250000)⟩⟩, ⟨.polynomial 52, [38, 70, 17, 76, 33], ⟨17, true, (77901/500000)⟩⟩, ⟨.polynomial 90, [8, 71, 15, 77, 34], ⟨127, true, (127173/1000000)⟩⟩, ⟨.polynomial 91, [17, 13, 80, 50, 73], ⟨236, false, (192827/500000)⟩⟩, ⟨.polynomial 92, [35, 74, 64, 75, 25], ⟨456, true, (62447/500000)⟩⟩, ⟨.polynomial 72, [65, 74, 43, 75, 26], ⟨156, true, (193411/1000000)⟩⟩, ⟨.polynomial 73, [45, 75, 81, 76, 27], ⟨157, true, (193411/1000000)⟩⟩, ⟨.polynomial 93, [6, 20, 16, 25, 19, 84, 41], ⟨246, true, (29703/125000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (29703/125000)⟩, ⟨157, true, (193411/1000000)⟩, ⟨156, true, (193411/1000000)⟩, ⟨456, true, (62447/500000)⟩, ⟨236, false, (192827/500000)⟩, ⟨127, true, (127173/1000000)⟩, ⟨17, true, (77901/500000)⟩, ⟨345, true, (46303/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨246, true, (29703/125000)⟩, ⟨157, true, (193411/1000000)⟩, ⟨156, true, (193411/1000000)⟩, ⟨456, true, (62447/500000)⟩, ⟨236, false, (192827/500000)⟩, ⟨127, true, (127173/1000000)⟩, ⟨17, true, (77901/500000)⟩, ⟨345, true, (46303/250000)⟩, ⟨148, true, (83957/250000)⟩, ⟨248, true, (161627/1000000)⟩, ⟨358, true, (22689/125000)⟩, ⟨234, true, (18521/125000)⟩, ⟨138, true, (45091/200000)⟩, ⟨123, true, (42557/200000)⟩, ⟨28, true, (151249/1000000)⟩, ⟨457, true, (307523/1000000)⟩, ⟨145, true, (399491/1000000)⟩, ⟨356, false, (226163/1000000)⟩, ⟨135, true, (11766/15625)⟩, ⟨134, true, (518451/1000000)⟩, ⟨126, true, (82431/200000)⟩, ⟨124, true, (556103/1000000)⟩, ⟨16, true, (43193/125000)⟩, ⟨236, true, (35967/200000)⟩, ⟨257, false, (434353/1000000)⟩, ⟨136, false, (457009/1000000)⟩, ⟨345, false, (254203/1000000)⟩, ⟨135, false, (82649/100000)⟩, ⟨145, false, (484789/1000000)⟩, ⟨134, false, (601337/1000000)⟩, ⟨13, true, (210041/500000)⟩, ⟨136, true, (202153/500000)⟩, ⟨357, true, (470617/1000000)⟩, ⟨257, true, (19037/50000)⟩, ⟨25, true, (58757/125000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨348, false, (18754329177/125000000000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (137282586977/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 32, 40, 41, 42, 43, 44, 45, 46, 47, 51, 53, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 94, [8, 23, 12, 0, 51, 20, 29], ⟨268, true, (15829/62500)⟩⟩, ⟨.polynomial 95, [31, 0, 32, 15, 23, 55, 36], ⟨128, true, (36581/100000)⟩⟩, ⟨.polynomial 74, [9, 0, 18, 56, 20, 11, 31], ⟨258, true, (7537/20000)⟩⟩, ⟨.polynomial 75, [37, 34, 55, 33, 60, 16, 30], ⟨26, true, (75289/250000)⟩⟩, ⟨.polynomial 76, [61, 54, 49, 34, 60, 35, 31], ⟨67, true, (25807/250000)⟩⟩, ⟨.polynomial 77, [58, 55, 20, 18, 38, 24, 32], ⟨247, true, (43613/125000)⟩⟩, ⟨.polynomial 17, [58, 53, 51, 27, 39, 54, 34], ⟨267, true, (4939/25000)⟩⟩, ⟨.polynomial 53, [43, 54, 52, 26, 39, 55, 35], ⟨367, true, (2203/10000)⟩⟩]
def state26 : List Endpoint := [⟨367, true, (2203/10000)⟩, ⟨267, true, (4939/25000)⟩, ⟨247, true, (43613/125000)⟩, ⟨67, true, (25807/250000)⟩, ⟨26, true, (75289/250000)⟩, ⟨258, true, (7537/20000)⟩, ⟨128, true, (36581/100000)⟩, ⟨268, true, (15829/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 96, [16, 44, 20, 11, 59, 10, 37], ⟨568, true, (165707/1000000)⟩⟩, ⟨.polynomial 97, [20, 11, 16, 29, 64, 57, 34], ⟨245, true, (35181/125000)⟩⟩, ⟨.polynomial 55, [59, 41, 20, 58, 61, 12, 36], ⟨168, true, (7127/25000)⟩⟩, ⟨.polynomial 20, [60, 3, 21, 57, 62, 56, 37], ⟨678, true, (90513/500000)⟩⟩, ⟨.polynomial 25, [68, 18, 13], ⟨15, true, (442213/1000000)⟩⟩, ⟨.polynomial 58, [19, 8, 57], ⟨16, true, (35203/100000)⟩⟩, ⟨.polynomial 98, [18, 66, 31], ⟨235, false, (518817/1000000)⟩⟩, ⟨.polynomial 27, [67, 8, 60], ⟨257, true, (9589/25000)⟩⟩]
def state27 : List Endpoint := [⟨257, true, (9589/25000)⟩, ⟨235, false, (518817/1000000)⟩, ⟨16, true, (35203/100000)⟩, ⟨15, true, (442213/1000000)⟩, ⟨678, true, (90513/500000)⟩, ⟨168, true, (7127/25000)⟩, ⟨245, true, (35181/125000)⟩, ⟨568, true, (165707/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [21, 9, 60], ⟨126, true, (417733/1000000)⟩⟩, ⟨.polynomial 80, [46, 56, 25], ⟨138, false, (51943/125000)⟩⟩, ⟨.polynomial 81, [54, 49, 20], ⟨135, true, (189257/250000)⟩⟩, ⟨.polynomial 29, [55, 11, 64], ⟨357, true, (472611/1000000)⟩⟩, ⟨.polynomial 31, [70, 12, 64], ⟨136, true, (4063/10000)⟩⟩, ⟨.polynomial 33, [24, 69, 23], ⟨145, true, (82261/200000)⟩⟩, ⟨.polynomial 60, [25, 68, 67], ⟨457, true, (155447/500000)⟩⟩, ⟨.polynomial 35, [68, 14, 11], ⟨578, true, (439733/1000000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (439733/1000000)⟩, ⟨457, true, (155447/500000)⟩, ⟨145, true, (82261/200000)⟩, ⟨136, true, (4063/10000)⟩, ⟨357, true, (472611/1000000)⟩, ⟨135, true, (189257/250000)⟩, ⟨138, false, (51943/125000)⟩, ⟨126, true, (417733/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨578, true, (439733/1000000)⟩, ⟨457, true, (155447/500000)⟩, ⟨145, true, (82261/200000)⟩, ⟨136, true, (4063/10000)⟩, ⟨357, true, (472611/1000000)⟩, ⟨135, true, (189257/250000)⟩, ⟨138, false, (51943/125000)⟩, ⟨126, true, (417733/1000000)⟩, ⟨257, true, (9589/25000)⟩, ⟨235, false, (518817/1000000)⟩, ⟨16, true, (35203/100000)⟩, ⟨15, true, (442213/1000000)⟩, ⟨168, true, (7127/25000)⟩, ⟨245, true, (35181/125000)⟩, ⟨367, true, (2203/10000)⟩, ⟨267, true, (4939/25000)⟩, ⟨247, true, (43613/125000)⟩, ⟨67, true, (25807/250000)⟩, ⟨26, true, (75289/250000)⟩, ⟨258, true, (7537/20000)⟩, ⟨157, true, (193411/1000000)⟩, ⟨156, true, (193411/1000000)⟩, ⟨127, true, (127173/1000000)⟩, ⟨345, true, (46303/250000)⟩, ⟨148, true, (83957/250000)⟩, ⟨358, true, (22689/125000)⟩, ⟨234, true, (18521/125000)⟩, ⟨138, true, (45091/200000)⟩, ⟨123, true, (42557/200000)⟩, ⟨134, true, (518451/1000000)⟩, ⟨257, false, (434353/1000000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨356, true, (159311/1000000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨25, false, (71588642061/125000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (90871/125000)⟩, ⟨34, true, (50476514149/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 25, 26, 29, 31, 32, 34, 35, 36, 37, 43, 48, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [11], ⟨13, true, (442213/1000000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (117739/200000)⟩⟩, ⟨.polynomial 37, [31], ⟨145, false, (481549/1000000)⟩⟩, ⟨.polynomial 82, [26], ⟨135, false, (203697/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [42, 50, 53, 22, 3, 32, 0], ⟨136, false, (88761/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [40, 26, 12, 51, 52, 30, 32], ⟨368, true, (157077/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [41, 26, 28, 14, 32, 29, 35], ⟨347, true, (338917/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [37, 47, 22, 53, 20, 8], ⟨456, true, (126827/1000000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (126827/1000000)⟩, ⟨347, true, (338917/1000000)⟩, ⟨368, true, (157077/1000000)⟩, ⟨136, false, (88761/200000)⟩, ⟨135, false, (203697/250000)⟩, ⟨145, false, (481549/1000000)⟩, ⟨134, false, (117739/200000)⟩, ⟨13, true, (442213/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [38, 48, 23, 54, 27, 8], ⟨568, true, (174839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [7, 50, 53, 2, 32, 5], ⟨357, false, (105619/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,5, true⟩, [0, 50, 24, 42, 58, 40], ⟨256, false, (131919/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 50, 25, 55, 10, 21], ⟨17, true, (83217/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [7, 51, 26, 56, 60, 47, 1], ⟨257, false, (210631/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 52, 27, 57, 41, 20], ⟨127, true, (1057/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [9, 53, 28, 58, 9], ⟨367, false, (51561/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 54, 29, 59, 20, 36], ⟨157, true, (39833/200000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (39833/200000)⟩, ⟨367, false, (51561/200000)⟩, ⟨127, true, (1057/8000)⟩, ⟨257, false, (210631/500000)⟩, ⟨17, true, (83217/500000)⟩, ⟨256, false, (131919/1000000)⟩, ⟨357, false, (105619/200000)⟩, ⟨568, true, (174839/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [13, 37, 58, 8, 67, 66, 15], ⟨36, true, (95267/200000)⟩⟩, ⟨.polynomial 99, [0, 66, 49], ⟨35, true, (364323/500000)⟩⟩, ⟨.polynomial 42, [6, 35, 57], ⟨16, true, (181331/500000)⟩⟩, ⟨.polynomial 84, [35, 5, 60], ⟨124, true, (574029/1000000)⟩⟩, ⟨.polynomial 100, [28, 6, 4], ⟨125, true, (14297/20000)⟩⟩, ⟨.polynomial 85, [8, 67, 61], ⟨267, false, (117631/500000)⟩⟩, ⟨.polynomial 61, [15, 66, 63], ⟨134, true, (524917/1000000)⟩⟩, ⟨.polynomial 62, [27, 67, 7], ⟨135, true, (95597/125000)⟩⟩]
def state31 : List Endpoint := [⟨135, true, (95597/125000)⟩, ⟨134, true, (524917/1000000)⟩, ⟨267, false, (117631/500000)⟩, ⟨125, true, (14297/20000)⟩, ⟨124, true, (574029/1000000)⟩, ⟨16, true, (181331/500000)⟩, ⟨35, true, (364323/500000)⟩, ⟨36, true, (95267/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨135, true, (95597/125000)⟩, ⟨134, true, (524917/1000000)⟩, ⟨267, false, (117631/500000)⟩, ⟨125, true, (14297/20000)⟩, ⟨124, true, (574029/1000000)⟩, ⟨16, true, (181331/500000)⟩, ⟨35, true, (364323/500000)⟩, ⟨157, true, (39833/200000)⟩, ⟨367, false, (51561/200000)⟩, ⟨257, false, (210631/500000)⟩, ⟨568, true, (174839/1000000)⟩, ⟨456, true, (126827/1000000)⟩, ⟨368, true, (157077/1000000)⟩, ⟨136, false, (88761/200000)⟩, ⟨135, false, (203697/250000)⟩, ⟨145, false, (481549/1000000)⟩, ⟨134, false, (117739/200000)⟩, ⟨13, true, (442213/1000000)⟩, ⟨136, true, (4063/10000)⟩, ⟨357, true, (472611/1000000)⟩, ⟨138, false, (51943/125000)⟩, ⟨257, true, (9589/25000)⟩, ⟨235, false, (518817/1000000)⟩, ⟨168, true, (7127/25000)⟩, ⟨156, true, (193411/1000000)⟩, ⟨345, true, (46303/250000)⟩, ⟨148, true, (83957/250000)⟩, ⟨358, true, (22689/125000)⟩, ⟨36, false, (545851/1000000)⟩, ⟨158, false, (962027923/1250000000)⟩, ⟨358, false, (34129/125000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨58, false, (843807/1000000)⟩, ⟨35, false, (20769/25000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (254099/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 15, 16, 18, 19, 20, 21, 22, 23, 27, 28, 30, 32, 33, 36, 45, 47, 48, 49, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [11, 37, 24], ⟨145, true, (206619/500000)⟩⟩, ⟨.polynomial 63, [25, 11, 24], ⟨158, true, (65333/100000)⟩⟩, ⟨.polynomial 46, [46, 2, 19, 45, 35], ⟨123, true, (22087/100000)⟩⟩, ⟨.polynomial 64, [47, 30, 9, 45, 25], ⟨38, true, (163149/1000000)⟩⟩, ⟨.polynomial 101, [37, 20, 21, 29, 4], ⟨34, false, (532393/1000000)⟩⟩, ⟨.polynomial 3, [11, 45, 1, 30, 0], ⟨358, true, (184039/1000000)⟩⟩, ⟨.polynomial 65, [23, 18, 2, 24, 34], ⟨138, true, (62173/250000)⟩⟩, ⟨.polynomial 89, [4, 47, 49, 8, 27], ⟨234, true, (166909/1000000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (166909/1000000)⟩, ⟨138, true, (62173/250000)⟩, ⟨358, true, (184039/1000000)⟩, ⟨34, false, (532393/1000000)⟩, ⟨38, true, (163149/1000000)⟩, ⟨123, true, (22087/100000)⟩, ⟨158, true, (65333/100000)⟩, ⟨145, true, (206619/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 102, [5, 2, 50, 8, 28], ⟨235, true, (268979/1000000)⟩⟩, ⟨.polynomial 48, [34, 2, 49, 9, 25], ⟨358, true, (99529/500000)⟩⟩, ⟨.polynomial 67, [2, 36, 14, 50, 26], ⟨248, true, (92949/500000)⟩⟩, ⟨.polynomial 68, [2, 9, 14, 1, 25], ⟨258, true, (4879/12500)⟩⟩, ⟨.polynomial 103, [3, 47, 53, 31, 21], ⟨356, true, (163717/1000000)⟩⟩, ⟨.polynomial 70, [13, 51, 3, 12, 42], ⟨345, true, (39859/200000)⟩⟩, ⟨.polynomial 10, [11, 21, 17, 53, 28], ⟨127, true, (67791/500000)⟩⟩, ⟨.polynomial 72, [2, 49, 33, 50, 23], ⟨156, true, (102813/500000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (102813/500000)⟩, ⟨127, true, (67791/500000)⟩, ⟨345, true, (39859/200000)⟩, ⟨356, true, (163717/1000000)⟩, ⟨258, true, (4879/12500)⟩, ⟨248, true, (92949/500000)⟩, ⟨358, true, (99529/500000)⟩, ⟨235, true, (268979/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 104, [37, 50, 1, 51, 18], ⟨157, true, (102609/500000)⟩⟩, ⟨.polynomial 105, [20, 13, 15, 61, 5, 34, 50], ⟨128, true, (42129/100000)⟩⟩, ⟨.polynomial 74, [4, 0, 17, 60, 18, 7, 34], ⟨258, true, (112351/250000)⟩⟩, ⟨.polynomial 17, [60, 55, 54, 23, 40, 56, 34], ⟨267, true, (12681/62500)⟩⟩, ⟨.polynomial 53, [7, 56, 55, 21, 39, 57, 35], ⟨367, true, (224267/1000000)⟩⟩, ⟨.polynomial 106, [53, 34, 11, 26, 17, 5, 27], ⟨168, false, (5763/15625)⟩⟩, ⟨.polynomial 55, [60, 40, 12, 59, 62, 6, 0], ⟨345, true, (204487/1000000)⟩⟩, ⟨.polynomial 107, [65, 4, 53], ⟨235, true, (67343/250000)⟩⟩]
def state34 : List Endpoint := [⟨235, true, (67343/250000)⟩, ⟨345, true, (204487/1000000)⟩, ⟨168, false, (5763/15625)⟩, ⟨367, true, (224267/1000000)⟩, ⟨267, true, (12681/62500)⟩, ⟨258, true, (112351/250000)⟩, ⟨128, true, (42129/100000)⟩, ⟨157, true, (102609/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨235, true, (67343/250000)⟩, ⟨345, true, (204487/1000000)⟩, ⟨367, true, (224267/1000000)⟩, ⟨267, true, (12681/62500)⟩, ⟨157, true, (102609/500000)⟩, ⟨156, true, (102813/500000)⟩, ⟨127, true, (67791/500000)⟩, ⟨356, true, (163717/1000000)⟩, ⟨136, true, (4063/10000)⟩, ⟨125, false, (769266094707/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 3, 4, 7, 8, 9, 11, 42, 55, 58, 59, 63, 65] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [6, 3, 10], ⟨126, true, (215739/500000)⟩⟩, ⟨.polynomial 81, [8, 9, 6], ⟨135, true, (775643/1000000)⟩⟩, ⟨.polynomial 29, [9, 4, 13], ⟨357, true, (60123/125000)⟩⟩, ⟨.polynomial 31, [15, 5, 13], ⟨136, true, (410267/1000000)⟩⟩, ⟨.polynomial 82, [5], ⟨135, false, (795513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [14, 10, 4, 18, 5, 3], ⟨356, true, (82887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [1, 11, 2, 0, 1], ⟨156, false, (13717/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [2, 11, 19, 4, 2], ⟨357, false, (99459/200000)⟩⟩]
def state35 : List Endpoint := [⟨357, false, (99459/200000)⟩, ⟨156, false, (13717/62500)⟩, ⟨356, true, (82887/500000)⟩, ⟨135, false, (795513/1000000)⟩, ⟨136, true, (410267/1000000)⟩, ⟨357, true, (60123/125000)⟩, ⟨135, true, (775643/1000000)⟩, ⟨126, true, (215739/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨357, false, (99459/200000)⟩, ⟨567, true, (93/1000)⟩, ⟨367, true, (224267/1000000)⟩, ⟨356, true, (82887/500000)⟩, ⟨136, true, (410267/1000000)⟩, ⟨156, false, (13717/62500)⟩, ⟨167, true, (93/1000)⟩]
def zeroTest : BaryTest := ⟨(3,5,7),6,1,6,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-50963837/20720625000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hEPS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate35 (⟨357, false, (99459/200000)⟩) (by decide +kernel), hstate35 (⟨567, true, (93/1000)⟩) (by decide +kernel), hstate35 (⟨367, true, (224267/1000000)⟩) (by decide +kernel), hstate35 (⟨356, true, (82887/500000)⟩) (by decide +kernel), hstate35 (⟨136, true, (410267/1000000)⟩) (by decide +kernel), hstate35 (⟨156, false, (13717/62500)⟩) (by decide +kernel), hstate35 (⟨167, true, (93/1000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hEPS
  exact Stage1.excluded p hc hbox hEHP hAQS hBFP hBQS hEPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmppmm
