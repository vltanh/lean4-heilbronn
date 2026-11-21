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

/-! The scalar contradiction of the EF/HA route Rmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmm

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

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf14 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb15 := (Bracket.fact (6,8,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb16 := (Bracket.fact (6,8,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb17 := (Bracket.fact (7,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,9,0) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (6,9,2) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,3)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,3) true
    change 0 < sarea (W 6) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (6,9,3) true) :: tb19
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
  exact ht23

def seeds : List Endpoint := [⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (35727641/62750000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27022359/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27022359/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (67424598147/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67424598147/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (-1,[124, 456]), (1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (-1,[134, 456]), (1,[346, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,6⟩
def clause : Clause := [[(1,[345, 156]), (-1,[135, 456]), (-1,[356, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(1,[345, 567]), (-1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(1,[46, 156]), (-1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (1,[45, 367]), (-1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (3,4,5,7,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(1,[45, 367]), (-1,[457, 36]), (-1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [[(-1,[35, 467]), (1,[357, 46]), (-1,[57, 346]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(-1,[35, 146]), (1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,2,4,7,9⟩
def clause : Clause := [[(-1,[24, 79]), (1,[27, 49]), (-1,[29, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 6 0 3 4 1
def clause : Clause := [[(-1,[34, 156]), (1,[134, 56]), (-1,[14, 356]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 6 0 4 5 9
def clause : Clause := [[(1,[45, 369]), (-1,[459, 36]), (-1,[59, 346]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,2,4,5,9⟩
def clause : Clause := [[(-1,[24, 59]), (1,[25, 49]), (-1,[29, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(-1,[134, 468]), (1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C22.terms (by
      have h := p.upper_area.1
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.2
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 4 5 7 0 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,7,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,7,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 32, 28], ⟨346, false, (284329/1000000)⟩⟩, ⟨.polynomial 1, [1, 29, 26], ⟨156, false, (76673/200000)⟩⟩, ⟨.polynomial 2, [56, 47, 55, 52, 7], ⟨37, true, (2279/20000)⟩⟩, ⟨.polynomial 3, [62, 34, 57, 46, 14], ⟨235, true, (102933/1000000)⟩⟩, ⟨.polynomial 4, [46, 29, 45, 32, 4], ⟨246, true, (23677/200000)⟩⟩, ⟨.polynomial 5, [41, 30, 40, 33, 5], ⟨346, true, (115911/1000000)⟩⟩, ⟨.polynomial 6, [60, 34, 58, 38, 10], ⟨56, true, (159901/1000000)⟩⟩, ⟨.polynomial 7, [61, 34, 57, 43, 16], ⟨357, true, (10071/40000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (10071/40000)⟩, ⟨56, true, (159901/1000000)⟩, ⟨346, true, (115911/1000000)⟩, ⟨246, true, (23677/200000)⟩, ⟨235, true, (102933/1000000)⟩, ⟨37, true, (2279/20000)⟩, ⟨156, false, (76673/200000)⟩, ⟨346, false, (284329/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 36, 40, 37, 12], ⟨156, true, (159901/1000000)⟩⟩, ⟨.polynomial 9, [41, 36, 1, 37, 13], ⟨567, true, (13119/125000)⟩⟩, ⟨.polynomial 10, [3, 35, 58, 38, 8], ⟨46, true, (13309/125000)⟩⟩, ⟨.polynomial 11, [47, 58, 40, 8, 46, 61, 14], ⟨47, true, (111567/1000000)⟩⟩, ⟨.polynomial 12, [67, 2, 48, 58, 66, 35, 21], ⟨367, true, (152023/1000000)⟩⟩, ⟨.polynomial 13, [72, 31, 9, 58, 67, 50, 28], ⟨379, true, (48899/500000)⟩⟩, ⟨.polynomial 14, [11, 59, 0], ⟨39, true, (76187/250000)⟩⟩, ⟨.polynomial 15, [3, 62, 39], ⟨14, true, (297567/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (297567/1000000)⟩, ⟨39, true, (76187/250000)⟩, ⟨379, true, (48899/500000)⟩, ⟨367, true, (152023/1000000)⟩, ⟨47, true, (111567/1000000)⟩, ⟨46, true, (13309/125000)⟩, ⟨567, true, (13119/125000)⟩, ⟨156, true, (159901/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 56, 44], ⟨245, true, (60877/200000)⟩⟩, ⟨.polynomial 17, [11, 49, 45], ⟨345, true, (301911/1000000)⟩⟩, ⟨.polynomial 18, [48, 5, 35], ⟨136, true, (338023/1000000)⟩⟩, ⟨.polynomial 19, [47, 44, 10], ⟨145, true, (345901/1000000)⟩⟩, ⟨.polynomial 20, [48, 43, 10], ⟨457, true, (36369/125000)⟩⟩, ⟨.polynomial 21, [72], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 22, [2], ⟨134, false, (654099/1000000)⟩⟩, ⟨.polynomial 23, [5], ⟨135, false, (698089/1000000)⟩⟩]
def state2 : List Endpoint := [⟨135, false, (698089/1000000)⟩, ⟨134, false, (654099/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨457, true, (36369/125000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨136, true, (338023/1000000)⟩, ⟨345, true, (301911/1000000)⟩, ⟨245, true, (60877/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [38, 61, 69, 81, 83, 34], ⟨37, false, (553073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, false⟩, [34, 53, 18, 14, 33, 31], ⟨16, false, (637149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [34, 50, 73, 14, 75, 52, 46], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [33, 48, 74, 77, 82, 9, 62], ⟨347, true, (306389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [33, 1, 73, 78, 82, 13], ⟨37, true, (117579/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [3, 46, 75, 76, 78, 49, 48], ⟨579, true, (120149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [34, 58, 62, 24, 8, 14, 81], ⟨16, true, (282671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [35, 59, 63, 25, 2, 19, 81], ⟨67, true, (101531/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (101531/1000000)⟩, ⟨16, true, (282671/1000000)⟩, ⟨579, true, (120149/1000000)⟩, ⟨37, true, (117579/1000000)⟩, ⟨347, true, (306389/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨16, false, (637149/1000000)⟩, ⟨37, false, (553073/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (101531/1000000)⟩, ⟨16, true, (282671/1000000)⟩, ⟨579, true, (120149/1000000)⟩, ⟨347, true, (306389/1000000)⟩, ⟨37, false, (553073/1000000)⟩, ⟨135, false, (698089/1000000)⟩, ⟨134, false, (654099/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨457, true, (36369/125000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨136, true, (338023/1000000)⟩, ⟨345, true, (301911/1000000)⟩, ⟨245, true, (60877/200000)⟩, ⟨379, true, (48899/500000)⟩, ⟨367, true, (152023/1000000)⟩, ⟨357, true, (10071/40000)⟩, ⟨346, true, (115911/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 24, 26, 31, 32, 33, 34, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 60, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 82, 86, 87, 88, 90, 91] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 3,1, false⟩, [21, 40, 42, 16, 6, 5], ⟨136, false, (110271/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [22, 41, 43, 17, 44, 10], ⟨156, true, (17313/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [23, 42, 44, 18, 17, 10], ⟨567, true, (21463/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [9, 40, 44, 6, 9], ⟨347, false, (468099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 41, 45, 7, 47, 13], ⟨157, true, (124489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [10, 0, 46, 20, 60, 12], ⟨37, true, (42797/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [5, 38, 20, 47, 13, 7], ⟨17, true, (4737/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [6, 39, 21, 48, 12, 49], ⟨357, false, (223451/500000)⟩⟩]
def state4 : List Endpoint := [⟨357, false, (223451/500000)⟩, ⟨17, true, (4737/50000)⟩, ⟨37, true, (42797/250000)⟩, ⟨157, true, (124489/1000000)⟩, ⟨347, false, (468099/1000000)⟩, ⟨567, true, (21463/200000)⟩, ⟨156, true, (17313/100000)⟩, ⟨136, false, (110271/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [27, 39, 21, 49, 67, 66, 65], ⟨27, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [27, 7, 47, 49, 65, 64, 16], ⟨36, true, (321127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [28, 8, 48, 50, 34, 32], ⟨16, false, (122961/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [29, 9, 49, 51, 23, 61], ⟨246, true, (30633/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [30, 10, 50, 52, 23, 57], ⟨346, true, (59827/500000)⟩⟩, ⟨.polynomial 24, [9, 17], ⟨34, false, (667781/1000000)⟩⟩, ⟨.polynomial 25, [5, 67, 60], ⟨29, true, (304069/1000000)⟩⟩, ⟨.polynomial 26, [69, 8, 10], ⟨15, true, (312229/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (312229/1000000)⟩, ⟨29, true, (304069/1000000)⟩, ⟨34, false, (667781/1000000)⟩, ⟨346, true, (59827/500000)⟩, ⟨246, true, (30633/250000)⟩, ⟨16, false, (122961/200000)⟩, ⟨36, true, (321127/1000000)⟩, ⟨27, true, (118069/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [70, 69, 18], ⟨59, true, (306149/1000000)⟩⟩, ⟨.polynomial 28, [10, 17, 49], ⟨16, true, (289271/1000000)⟩⟩, ⟨.polynomial 29, [6, 67, 58], ⟨245, true, (77133/250000)⟩⟩, ⟨.polynomial 0, [6, 61, 59], ⟨345, true, (152827/500000)⟩⟩, ⟨.polynomial 30, [23, 61, 57], ⟨134, true, (492389/1000000)⟩⟩, ⟨.polynomial 1, [61, 59, 19], ⟨145, true, (35913/100000)⟩⟩, ⟨.polynomial 31, [62, 58, 19], ⟨457, true, (58663/200000)⟩⟩, ⟨.polynomial 32, [82, 2, 30, 75, 9], ⟨123, true, (107429/1000000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (107429/1000000)⟩, ⟨457, true, (58663/200000)⟩, ⟨145, true, (35913/100000)⟩, ⟨134, true, (492389/1000000)⟩, ⟨345, true, (152827/500000)⟩, ⟨245, true, (77133/250000)⟩, ⟨16, true, (289271/1000000)⟩, ⟨59, true, (306149/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [76, 67, 0, 4, 30], ⟨235, true, (125509/1000000)⟩⟩, ⟨.polynomial 4, [6, 63, 75, 65, 43], ⟨246, true, (123209/1000000)⟩⟩, ⟨.polynomial 5, [6, 64, 5, 66, 44], ⟨346, true, (8147/62500)⟩⟩, ⟨.polynomial 34, [82, 5, 11, 7, 32], ⟨45, true, (81839/200000)⟩⟩, ⟨.polynomial 6, [83, 68, 0, 70, 49], ⟨56, true, (37129/200000)⟩⟩, ⟨.polynomial 7, [84, 6, 83, 9, 21], ⟨45, true, (82249/200000)⟩⟩, ⟨.polynomial 7, [85, 7, 84, 10, 55], ⟨357, true, (66589/250000)⟩⟩, ⟨.polynomial 8, [74, 71, 73, 9, 52], ⟨156, true, (87873/500000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (87873/500000)⟩, ⟨357, true, (66589/250000)⟩, ⟨45, true, (82249/200000)⟩, ⟨56, true, (37129/200000)⟩, ⟨45, true, (81839/200000)⟩, ⟨346, true, (8147/62500)⟩, ⟨246, true, (123209/1000000)⟩, ⟨235, true, (125509/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [74, 9, 1, 72, 53], ⟨567, true, (22133/200000)⟩⟩, ⟨.polynomial 35, [40, 65, 15, 74, 32], ⟨17, true, (95853/1000000)⟩⟩, ⟨.polynomial 36, [77, 71, 75, 12, 40], ⟨157, true, (12637/100000)⟩⟩, ⟨.polynomial 37, [5, 76, 12, 42, 89, 14, 40], ⟨47, true, (237609/1000000)⟩⟩, ⟨.polynomial 38, [7, 77, 3, 43, 90, 46, 41], ⟨67, true, (14249/125000)⟩⟩, ⟨.polynomial 39, [14, 27, 91, 10, 1, 79, 62], ⟨367, true, (186103/1000000)⟩⟩, ⟨.polynomial 40, [93, 74, 92, 11, 32, 78, 30], ⟨46, true, (86487/500000)⟩⟩, ⟨.polynomial 41, [91, 7, 89, 81, 15, 79, 45], ⟨256, true, (103643/1000000)⟩⟩]
def state8 : List Endpoint := [⟨256, true, (103643/1000000)⟩, ⟨46, true, (86487/500000)⟩, ⟨367, true, (186103/1000000)⟩, ⟨67, true, (14249/125000)⟩, ⟨47, true, (237609/1000000)⟩, ⟨157, true, (12637/100000)⟩, ⟨17, true, (95853/1000000)⟩, ⟨567, true, (22133/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨256, true, (103643/1000000)⟩, ⟨46, true, (86487/500000)⟩, ⟨367, true, (186103/1000000)⟩, ⟨67, true, (14249/125000)⟩, ⟨47, true, (237609/1000000)⟩, ⟨157, true, (12637/100000)⟩, ⟨17, true, (95853/1000000)⟩, ⟨567, true, (22133/200000)⟩, ⟨156, true, (87873/500000)⟩, ⟨357, true, (66589/250000)⟩, ⟨56, true, (37129/200000)⟩, ⟨346, true, (8147/62500)⟩, ⟨246, true, (123209/1000000)⟩, ⟨235, true, (125509/1000000)⟩, ⟨134, true, (492389/1000000)⟩, ⟨59, true, (306149/1000000)⟩, ⟨29, true, (304069/1000000)⟩, ⟨34, false, (667781/1000000)⟩, ⟨16, false, (122961/200000)⟩, ⟨357, false, (223451/500000)⟩, ⟨579, true, (120149/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 23, 25, 26, 29, 32, 42, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [59, 20, 13, 54, 56, 48, 33], ⟨379, true, (209/2000)⟩⟩, ⟨.polynomial 42, [57, 56, 20], ⟨37, true, (175769/1000000)⟩⟩, ⟨.polynomial 43, [3, 12, 45], ⟨45, true, (451619/1000000)⟩⟩, ⟨.polynomial 15, [7, 9, 43], ⟨14, true, (213231/500000)⟩⟩, ⟨.polynomial 44, [59, 10, 9], ⟨15, true, (315223/1000000)⟩⟩, ⟨.polynomial 16, [17, 5, 48], ⟨245, true, (79963/250000)⟩⟩, ⟨.polynomial 17, [17, 51, 49], ⟨345, true, (4943/15625)⟩⟩, ⟨.polynomial 45, [51, 6, 41], ⟨139, true, (581/2000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (581/2000)⟩, ⟨345, true, (4943/15625)⟩, ⟨245, true, (79963/250000)⟩, ⟨15, true, (315223/1000000)⟩, ⟨14, true, (213231/500000)⟩, ⟨45, true, (451619/1000000)⟩, ⟨37, true, (175769/1000000)⟩, ⟨379, true, (209/2000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [51, 49, 16], ⟨145, true, (180873/500000)⟩⟩, ⟨.polynomial 20, [52, 48, 16], ⟨457, true, (59333/200000)⟩⟩, ⟨.polynomial 21, [5], ⟨13, true, (315223/1000000)⟩⟩, ⟨.polynomial 22, [2], ⟨134, false, (319127/500000)⟩⟩, ⟨.polynomial 22, [26], ⟨145, false, (507611/1000000)⟩⟩, ⟨.polynomial 23, [6], ⟨135, false, (10682/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [42, 57, 24, 15, 3, 2, 0], ⟨136, false, (107361/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 20, 21, 70, 72, 8, 29], ⟨347, true, (31727/100000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (31727/100000)⟩, ⟨136, false, (107361/200000)⟩, ⟨135, false, (10682/15625)⟩, ⟨145, false, (507611/1000000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (315223/1000000)⟩, ⟨457, true, (59333/200000)⟩, ⟨145, true, (180873/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 51, 19, 22, 31, 53, 52], ⟨579, true, (62621/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, true⟩, [41, 60, 62, 28, 34, 48], ⟨36, false, (82739/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [42, 61, 63, 29, 74, 15], ⟨56, true, (97017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [43, 62, 64, 30, 8, 15, 14], ⟨16, true, (168609/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [44, 63, 65, 31, 18, 24, 75], ⟨67, true, (3449/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [45, 64, 66, 32, 67, 12], ⟨156, true, (176263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [46, 65, 67, 33, 31, 12], ⟨567, true, (3479/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,3, false⟩, [11, 63, 67, 7, 80, 12], ⟨37, true, (98957/500000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (98957/500000)⟩, ⟨567, true, (3479/31250)⟩, ⟨156, true, (176263/1000000)⟩, ⟨67, true, (3449/25000)⟩, ⟨16, true, (168609/500000)⟩, ⟨56, true, (97017/500000)⟩, ⟨36, false, (82739/125000)⟩, ⟨579, true, (62621/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [12, 64, 68, 8, 12], ⟨347, false, (226127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 65, 69, 9, 71, 16], ⟨157, true, (4059/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [11, 61, 28, 70, 56, 8], ⟨37, false, (136643/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 62, 29, 71, 16, 7], ⟨17, true, (113033/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [50, 62, 27, 72, 87, 86, 44], ⟨27, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [16, 7, 70, 72, 86, 85, 18], ⟨36, true, (334027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [17, 8, 71, 73, 57, 55], ⟨16, false, (298997/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [18, 9, 72, 74, 25, 82], ⟨246, true, (8767/62500)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (8767/62500)⟩, ⟨16, false, (298997/500000)⟩, ⟨36, true, (334027/1000000)⟩, ⟨27, true, (15181/125000)⟩, ⟨17, true, (113033/1000000)⟩, ⟨37, false, (136643/250000)⟩, ⟨157, true, (4059/31250)⟩, ⟨347, false, (226127/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [19, 10, 73, 75, 25, 46], ⟨346, true, (14817/100000)⟩⟩, ⟨.polynomial 24, [8, 6], ⟨34, false, (320979/500000)⟩⟩, ⟨.polynomial 25, [5, 88, 82], ⟨29, true, (38431/125000)⟩⟩, ⟨.polynomial 46, [36, 16, 78], ⟨45, true, (57501/125000)⟩⟩, ⟨.polynomial 26, [91, 8, 10], ⟨15, true, (335921/1000000)⟩⟩, ⟨.polynomial 27, [92, 91, 20], ⟨59, true, (155621/500000)⟩⟩, ⟨.polynomial 28, [10, 17, 73], ⟨16, true, (343993/1000000)⟩⟩, ⟨.polynomial 29, [7, 39, 82], ⟨245, true, (67383/200000)⟩⟩]
def state13 : List Endpoint := [⟨245, true, (67383/200000)⟩, ⟨16, true, (343993/1000000)⟩, ⟨59, true, (155621/500000)⟩, ⟨15, true, (335921/1000000)⟩, ⟨45, true, (57501/125000)⟩, ⟨29, true, (38431/125000)⟩, ⟨34, false, (320979/500000)⟩, ⟨346, true, (14817/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨245, true, (67383/200000)⟩, ⟨16, true, (343993/1000000)⟩, ⟨59, true, (155621/500000)⟩, ⟨15, true, (335921/1000000)⟩, ⟨45, true, (57501/125000)⟩, ⟨29, true, (38431/125000)⟩, ⟨34, false, (320979/500000)⟩, ⟨346, true, (14817/100000)⟩, ⟨16, false, (298997/500000)⟩, ⟨36, true, (334027/1000000)⟩, ⟨37, true, (98957/500000)⟩, ⟨567, true, (3479/31250)⟩, ⟨156, true, (176263/1000000)⟩, ⟨67, true, (3449/25000)⟩, ⟨579, true, (62621/500000)⟩, ⟨347, true, (31727/100000)⟩, ⟨136, false, (107361/200000)⟩, ⟨135, false, (10682/15625)⟩, ⟨145, false, (507611/1000000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (315223/1000000)⟩, ⟨139, true, (581/2000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 32, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [7, 46, 44], ⟨345, true, (33417/100000)⟩⟩, ⟨.polynomial 30, [16, 46, 42], ⟨134, true, (50327/100000)⟩⟩, ⟨.polynomial 1, [46, 44, 14], ⟨145, true, (362263/1000000)⟩⟩, ⟨.polynomial 31, [47, 43, 14], ⟨457, true, (18583/62500)⟩⟩, ⟨.polynomial 32, [64, 2, 24, 58, 10], ⟨123, true, (59287/500000)⟩⟩, ⟨.polynomial 33, [59, 52, 0, 4, 24], ⟨235, true, (6963/50000)⟩⟩, ⟨.polynomial 47, [0, 54, 59, 5, 30], ⟨234, true, (93613/1000000)⟩⟩, ⟨.polynomial 4, [7, 49, 59, 51, 25], ⟨246, true, (71699/500000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (71699/500000)⟩, ⟨234, true, (93613/1000000)⟩, ⟨235, true, (6963/50000)⟩, ⟨123, true, (59287/500000)⟩, ⟨457, true, (18583/62500)⟩, ⟨145, true, (362263/1000000)⟩, ⟨134, true, (50327/100000)⟩, ⟨345, true, (33417/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [7, 50, 6, 52, 26], ⟨346, true, (38357/250000)⟩⟩, ⟨.polynomial 6, [66, 53, 13, 55, 34], ⟨56, true, (195693/1000000)⟩⟩, ⟨.polynomial 7, [67, 6, 66, 9, 39], ⟨357, true, (854/3125)⟩⟩, ⟨.polynomial 48, [68, 54, 13, 10, 40], ⟨359, true, (111063/500000)⟩⟩, ⟨.polynomial 8, [59, 56, 58, 9, 37], ⟨156, true, (35273/200000)⟩⟩, ⟨.polynomial 9, [59, 9, 2, 57, 38], ⟨567, true, (28207/250000)⟩⟩, ⟨.polynomial 35, [34, 50, 15, 59, 30], ⟨17, true, (114207/1000000)⟩⟩, ⟨.polynomial 36, [62, 56, 60, 12, 34], ⟨157, true, (129963/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (129963/1000000)⟩, ⟨17, true, (114207/1000000)⟩, ⟨567, true, (28207/250000)⟩, ⟨156, true, (35273/200000)⟩, ⟨359, true, (111063/500000)⟩, ⟨357, true, (854/3125)⟩, ⟨56, true, (195693/1000000)⟩, ⟨346, true, (38357/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [20, 61, 12, 36, 72, 14, 33], ⟨47, true, (134067/500000)⟩⟩, ⟨.polynomial 39, [13, 26, 73, 8, 0, 63, 46], ⟨367, true, (100377/500000)⟩⟩, ⟨.polynomial 49, [75, 60, 21, 9, 38, 62, 35], ⟨46, true, (47581/250000)⟩⟩, ⟨.polynomial 50, [57, 34, 40, 15, 7, 60, 36], ⟨479, true, (199719/1000000)⟩⟩, ⟨.polynomial 41, [13, 7, 72, 66, 15, 64, 39], ⟨256, true, (108099/1000000)⟩⟩, ⟨.polynomial 13, [81, 35, 15, 76, 78, 70, 55], ⟨379, true, (669/6250)⟩⟩, ⟨.polynomial 43, [3, 12, 66], ⟨45, true, (479017/1000000)⟩⟩, ⟨.polynomial 15, [6, 8, 64], ⟨14, true, (475341/1000000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (475341/1000000)⟩, ⟨45, true, (479017/1000000)⟩, ⟨379, true, (669/6250)⟩, ⟨256, true, (108099/1000000)⟩, ⟨479, true, (199719/1000000)⟩, ⟨46, true, (47581/250000)⟩, ⟨367, true, (100377/500000)⟩, ⟨47, true, (134067/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [7, 79, 4], ⟨49, true, (560853/1000000)⟩⟩, ⟨.polynomial 44, [81, 10, 9], ⟨15, true, (33717/100000)⟩⟩, ⟨.polynomial 16, [18, 5, 70], ⟨245, true, (344497/1000000)⟩⟩, ⟨.polynomial 17, [18, 73, 71], ⟨345, true, (84857/250000)⟩⟩, ⟨.polynomial 45, [73, 6, 63], ⟨139, true, (3663/12500)⟩⟩, ⟨.polynomial 19, [73, 71, 16], ⟨145, true, (72473/200000)⟩⟩, ⟨.polynomial 20, [74, 70, 16], ⟨457, true, (74707/250000)⟩⟩, ⟨.polynomial 21, [5], ⟨13, true, (33717/100000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (33717/100000)⟩, ⟨457, true, (74707/250000)⟩, ⟨145, true, (72473/200000)⟩, ⟨139, true, (3663/12500)⟩, ⟨345, true, (84857/250000)⟩, ⟨245, true, (344497/1000000)⟩, ⟨15, true, (33717/100000)⟩, ⟨49, true, (560853/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [2], ⟨134, false, (127527/200000)⟩⟩, ⟨.polynomial 22, [31], ⟨145, false, (49673/100000)⟩⟩, ⟨.polynomial 23, [6], ⟨135, false, (165143/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [64, 79, 25, 16, 3, 2, 0], ⟨136, false, (519589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [62, 20, 21, 92, 94, 8, 34], ⟨347, true, (323727/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [45, 73, 50, 22, 39, 75, 74], ⟨579, true, (6347/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, true⟩, [63, 82, 84, 29, 44, 70], ⟨36, false, (328403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [64, 83, 85, 30, 96, 16], ⟨56, true, (199451/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (199451/1000000)⟩, ⟨36, false, (328403/500000)⟩, ⟨579, true, (6347/50000)⟩, ⟨347, true, (323727/1000000)⟩, ⟨136, false, (519589/1000000)⟩, ⟨135, false, (165143/250000)⟩, ⟨145, false, (49673/100000)⟩, ⟨134, false, (127527/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨56, true, (199451/1000000)⟩, ⟨36, false, (328403/500000)⟩, ⟨579, true, (6347/50000)⟩, ⟨347, true, (323727/1000000)⟩, ⟨136, false, (519589/1000000)⟩, ⟨135, false, (165143/250000)⟩, ⟨145, false, (49673/100000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (33717/100000)⟩, ⟨457, true, (74707/250000)⟩, ⟨145, true, (72473/200000)⟩, ⟨139, true, (3663/12500)⟩, ⟨345, true, (84857/250000)⟩, ⟨245, true, (344497/1000000)⟩, ⟨15, true, (33717/100000)⟩, ⟨49, true, (560853/1000000)⟩, ⟨14, true, (475341/1000000)⟩, ⟨379, true, (669/6250)⟩, ⟨256, true, (108099/1000000)⟩, ⟨46, true, (47581/250000)⟩, ⟨367, true, (100377/500000)⟩, ⟨47, true, (134067/500000)⟩, ⟨357, true, (854/3125)⟩, ⟨346, true, (38357/250000)⟩, ⟨234, true, (93613/1000000)⟩, ⟨134, true, (50327/100000)⟩, ⟨29, true, (38431/125000)⟩, ⟨37, true, (98957/500000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 29, 31, 33, 38, 45, 50, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [31, 49, 51, 23, 8, 16, 14], ⟨16, true, (364491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [32, 50, 52, 24, 28, 22, 61], ⟨67, true, (74187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [33, 51, 53, 25, 54, 12], ⟨156, true, (35277/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [34, 52, 54, 26, 25, 12], ⟨567, true, (181/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [11, 50, 54, 7, 11], ⟨347, false, (90327/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 51, 55, 8, 57, 15], ⟨157, true, (16263/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [10, 47, 26, 56, 43, 7], ⟨37, false, (54129/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 48, 27, 57, 15, 6], ⟨17, true, (31397/250000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (31397/250000)⟩, ⟨37, false, (54129/100000)⟩, ⟨157, true, (16263/125000)⟩, ⟨347, false, (90327/200000)⟩, ⟨567, true, (181/1600)⟩, ⟨156, true, (35277/200000)⟩, ⟨67, true, (74187/500000)⟩, ⟨16, true, (364491/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 49, 28, 58, 13, 59], ⟨357, false, (203729/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [13, 50, 29, 59, 13], ⟨367, false, (333589/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [39, 50, 27, 60, 74, 73, 36], ⟨27, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [17, 8, 58, 60, 73, 72, 19], ⟨36, true, (42407/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [18, 9, 59, 61, 46, 44], ⟨16, false, (594599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [19, 10, 60, 62, 26, 70], ⟨246, true, (147959/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [20, 11, 61, 63, 26, 39], ⟨346, true, (157773/1000000)⟩⟩, ⟨.polynomial 24, [10, 8], ⟨34, false, (638491/1000000)⟩⟩]
def state20 : List Endpoint := [⟨34, false, (638491/1000000)⟩, ⟨346, true, (157773/1000000)⟩, ⟨246, true, (147959/1000000)⟩, ⟨16, false, (594599/1000000)⟩, ⟨36, true, (42407/125000)⟩, ⟨27, true, (121903/1000000)⟩, ⟨367, false, (333589/1000000)⟩, ⟨357, false, (203729/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [5, 75, 70], ⟨29, true, (307903/1000000)⟩⟩, ⟨.polynomial 46, [36, 17, 66], ⟨45, true, (19311/40000)⟩⟩, ⟨.polynomial 26, [78, 10, 12], ⟨15, true, (87173/250000)⟩⟩, ⟨.polynomial 27, [79, 78, 21], ⟨59, true, (15647/50000)⟩⟩, ⟨.polynomial 28, [12, 18, 61], ⟨16, true, (183481/500000)⟩⟩, ⟨.polynomial 29, [7, 39, 70], ⟨245, true, (174529/500000)⟩⟩, ⟨.polynomial 0, [7, 73, 71], ⟨345, true, (343773/1000000)⟩⟩, ⟨.polynomial 30, [26, 73, 69], ⟨134, true, (509727/1000000)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (509727/1000000)⟩, ⟨345, true, (343773/1000000)⟩, ⟨245, true, (174529/500000)⟩, ⟨16, true, (183481/500000)⟩, ⟨59, true, (15647/50000)⟩, ⟨15, true, (87173/250000)⟩, ⟨45, true, (19311/40000)⟩, ⟨29, true, (307903/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [73, 71, 21], ⟨145, true, (72477/200000)⟩⟩, ⟨.polynomial 31, [74, 70, 21], ⟨457, true, (2393/8000)⟩⟩, ⟨.polynomial 52, [90, 41, 9, 88, 62], ⟨24, true, (1037/6250)⟩⟩, ⟨.polynomial 32, [91, 3, 35, 51, 11], ⟨123, true, (123679/1000000)⟩⟩, ⟨.polynomial 33, [52, 80, 0, 5, 35], ⟨235, true, (72221/500000)⟩⟩, ⟨.polynomial 47, [0, 82, 87, 6, 59], ⟨234, true, (12067/125000)⟩⟩, ⟨.polynomial 4, [8, 77, 87, 79, 36], ⟨246, true, (148813/1000000)⟩⟩, ⟨.polynomial 5, [8, 78, 7, 80, 37], ⟨346, true, (39949/250000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (39949/250000)⟩, ⟨246, true, (148813/1000000)⟩, ⟨234, true, (12067/125000)⟩, ⟨235, true, (72221/500000)⟩, ⟨123, true, (123679/1000000)⟩, ⟨24, true, (1037/6250)⟩, ⟨457, true, (2393/8000)⟩, ⟨145, true, (72477/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨346, true, (39949/250000)⟩, ⟨246, true, (148813/1000000)⟩, ⟨234, true, (12067/125000)⟩, ⟨235, true, (72221/500000)⟩, ⟨123, true, (123679/1000000)⟩, ⟨24, true, (1037/6250)⟩, ⟨457, true, (2393/8000)⟩, ⟨145, true, (72477/200000)⟩, ⟨134, true, (509727/1000000)⟩, ⟨345, true, (343773/1000000)⟩, ⟨16, true, (183481/500000)⟩, ⟨59, true, (15647/50000)⟩, ⟨15, true, (87173/250000)⟩, ⟨45, true, (19311/40000)⟩, ⟨29, true, (307903/1000000)⟩, ⟨16, false, (594599/1000000)⟩, ⟨36, true, (42407/125000)⟩, ⟨367, false, (333589/1000000)⟩, ⟨357, false, (203729/500000)⟩, ⟨67, true, (74187/500000)⟩, ⟨579, true, (6347/50000)⟩, ⟨347, true, (323727/1000000)⟩, ⟨136, false, (519589/1000000)⟩, ⟨135, false, (165143/250000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (33717/100000)⟩, ⟨139, true, (3663/12500)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 19, 20, 22, 23, 30, 34, 35, 36, 37, 39, 40, 43, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [59, 47, 13, 49, 29], ⟨56, true, (100097/500000)⟩⟩, ⟨.polynomial 7, [60, 7, 59, 10, 34], ⟨357, true, (137977/500000)⟩⟩, ⟨.polynomial 48, [61, 48, 13, 11, 35], ⟨359, true, (227303/1000000)⟩⟩, ⟨.polynomial 8, [53, 50, 52, 10, 32], ⟨156, true, (176389/1000000)⟩⟩, ⟨.polynomial 9, [53, 10, 2, 51, 33], ⟨567, true, (7107/62500)⟩⟩, ⟨.polynomial 35, [30, 44, 15, 53, 27], ⟨17, true, (12603/100000)⟩⟩, ⟨.polynomial 36, [56, 50, 54, 13, 30], ⟨157, true, (130107/1000000)⟩⟩, ⟨.polynomial 37, [20, 55, 13, 32, 65, 15, 30], ⟨47, true, (292411/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (292411/1000000)⟩, ⟨157, true, (130107/1000000)⟩, ⟨17, true, (12603/100000)⟩, ⟨567, true, (7107/62500)⟩, ⟨156, true, (176389/1000000)⟩, ⟨359, true, (227303/1000000)⟩, ⟨357, true, (137977/500000)⟩, ⟨56, true, (100097/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [14, 24, 66, 8, 0, 57, 41], ⟨367, true, (104011/500000)⟩⟩, ⟨.polynomial 39, [42, 26, 67, 9, 1, 58, 15], ⟨36, false, (125781/200000)⟩⟩, ⟨.polynomial 49, [69, 55, 22, 10, 35, 57, 33], ⟨46, true, (20639/100000)⟩⟩, ⟨.polynomial 50, [52, 32, 37, 17, 8, 55, 34], ⟨479, true, (105137/500000)⟩⟩, ⟨.polynomial 41, [14, 8, 67, 61, 16, 59, 36], ⟨256, true, (109761/1000000)⟩⟩, ⟨.polynomial 13, [74, 33, 16, 70, 72, 65, 50], ⟨379, true, (1687/15625)⟩⟩, ⟨.polynomial 42, [73, 72, 32], ⟨37, true, (215213/1000000)⟩⟩, ⟨.polynomial 43, [4, 14, 62], ⟨45, true, (7806/15625)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (7806/15625)⟩, ⟨37, true, (215213/1000000)⟩, ⟨379, true, (1687/15625)⟩, ⟨256, true, (109761/1000000)⟩, ⟨479, true, (105137/500000)⟩, ⟨46, true, (20639/100000)⟩, ⟨36, false, (125781/200000)⟩, ⟨367, true, (104011/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [8, 10, 60], ⟨14, true, (511441/1000000)⟩⟩, ⟨.polynomial 51, [9, 74, 5], ⟨49, true, (119137/200000)⟩⟩, ⟨.polynomial 44, [76, 12, 11], ⟨15, true, (349137/1000000)⟩⟩, ⟨.polynomial 16, [20, 6, 66], ⟨245, true, (175787/500000)⟩⟩, ⟨.polynomial 17, [20, 69, 67], ⟨345, true, (86449/250000)⟩⟩, ⟨.polynomial 45, [69, 7, 59], ⟨139, true, (18373/62500)⟩⟩, ⟨.polynomial 19, [69, 67, 18], ⟨145, true, (362389/1000000)⟩⟩, ⟨.polynomial 20, [70, 66, 18], ⟨457, true, (4683/15625)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (4683/15625)⟩, ⟨145, true, (362389/1000000)⟩, ⟨139, true, (18373/62500)⟩, ⟨345, true, (86449/250000)⟩, ⟨245, true, (175787/500000)⟩, ⟨15, true, (349137/1000000)⟩, ⟨49, true, (119137/200000)⟩, ⟨14, true, (511441/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [5], ⟨13, true, (349137/1000000)⟩⟩, ⟨.polynomial 22, [2], ⟨134, false, (637611/1000000)⟩⟩, ⟨.polynomial 22, [34], ⟨145, false, (490273/1000000)⟩⟩, ⟨.polynomial 23, [6], ⟨135, false, (163551/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [61, 75, 27, 17, 3, 2, 0], ⟨136, false, (514157/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [60, 17, 86, 21, 34, 43], ⟨27, true, (125653/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [60, 23, 24, 88, 90, 9, 38], ⟨347, true, (163433/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [46, 70, 50, 25, 42, 72, 71], ⟨579, true, (637/5000)⟩⟩]
def state26 : List Endpoint := [⟨579, true, (637/5000)⟩, ⟨347, true, (163433/500000)⟩, ⟨27, true, (125653/1000000)⟩, ⟨136, false, (514157/1000000)⟩, ⟨135, false, (163551/250000)⟩, ⟨145, false, (490273/1000000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (349137/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨579, true, (637/5000)⟩, ⟨347, true, (163433/500000)⟩, ⟨27, true, (125653/1000000)⟩, ⟨136, false, (514157/1000000)⟩, ⟨135, false, (163551/250000)⟩, ⟨145, false, (490273/1000000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (349137/1000000)⟩, ⟨457, true, (4683/15625)⟩, ⟨145, true, (362389/1000000)⟩, ⟨139, true, (18373/62500)⟩, ⟨345, true, (86449/250000)⟩, ⟨245, true, (175787/500000)⟩, ⟨15, true, (349137/1000000)⟩, ⟨49, true, (119137/200000)⟩, ⟨14, true, (511441/1000000)⟩, ⟨45, true, (7806/15625)⟩, ⟨37, true, (215213/1000000)⟩, ⟨256, true, (109761/1000000)⟩, ⟨46, true, (20639/100000)⟩, ⟨36, false, (125781/200000)⟩, ⟨367, true, (104011/500000)⟩, ⟨47, true, (292411/1000000)⟩, ⟨357, true, (137977/500000)⟩, ⟨346, true, (39949/250000)⟩, ⟨234, true, (12067/125000)⟩, ⟨134, true, (509727/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 30, 32, 34, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [29, 47, 49, 24, 59, 16], ⟨56, true, (101759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [30, 48, 50, 25, 8, 16, 14], ⟨16, true, (38123/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [31, 49, 51, 26, 19, 24, 60], ⟨67, true, (31319/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [32, 50, 52, 27, 53, 12], ⟨156, true, (17639/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [33, 51, 53, 28, 27, 12], ⟨567, true, (28457/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [11, 49, 53, 6, 11], ⟨347, false, (451611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 50, 54, 7, 56, 15], ⟨157, true, (130113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [11, 0, 55, 30, 66, 14], ⟨37, true, (27821/125000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (27821/125000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨347, false, (451611/1000000)⟩, ⟨567, true, (28457/250000)⟩, ⟨156, true, (17639/100000)⟩, ⟨67, true, (31319/200000)⟩, ⟨16, true, (38123/100000)⟩, ⟨56, true, (101759/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [11, 47, 29, 56, 43, 28], ⟨37, false, (53499/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 48, 30, 57, 16, 7], ⟨17, true, (132107/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [13, 49, 31, 58, 13], ⟨367, false, (328157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [16, 7, 56, 58, 71, 70, 18], ⟨36, true, (85567/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [17, 8, 57, 59, 44, 42], ⟨16, false, (592513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [18, 9, 58, 60, 25, 68], ⟨246, true, (121/800)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [19, 10, 59, 61, 25, 40], ⟨346, true, (40571/250000)⟩⟩, ⟨.polynomial 24, [9, 6], ⟨34, false, (317699/500000)⟩⟩]
def state28 : List Endpoint := [⟨34, false, (317699/500000)⟩, ⟨346, true, (40571/250000)⟩, ⟨246, true, (121/800)⟩, ⟨16, false, (592513/1000000)⟩, ⟨36, true, (85567/250000)⟩, ⟨367, false, (328157/1000000)⟩, ⟨17, true, (132107/1000000)⟩, ⟨37, false, (53499/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [18, 73, 68], ⟨29, true, (311653/1000000)⟩⟩, ⟨.polynomial 46, [36, 16, 64], ⟨45, true, (125727/250000)⟩⟩, ⟨.polynomial 53, [40, 8, 62], ⟨14, true, (258759/500000)⟩⟩, ⟨.polynomial 26, [77, 9, 12], ⟨15, true, (17761/50000)⟩⟩, ⟨.polynomial 27, [78, 77, 20], ⟨59, true, (1567/5000)⟩⟩, ⟨.polynomial 28, [11, 18, 60], ⟨16, true, (190851/500000)⟩⟩, ⟨.polynomial 29, [8, 40, 69], ⟨245, true, (354011/1000000)⟩⟩, ⟨.polynomial 0, [8, 72, 70], ⟨345, true, (87071/250000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (87071/250000)⟩, ⟨245, true, (354011/1000000)⟩, ⟨16, true, (190851/500000)⟩, ⟨59, true, (1567/5000)⟩, ⟨15, true, (17761/50000)⟩, ⟨14, true, (258759/500000)⟩, ⟨45, true, (125727/250000)⟩, ⟨29, true, (311653/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [25, 72, 68], ⟨134, true, (256433/500000)⟩⟩, ⟨.polynomial 1, [72, 70, 21], ⟨145, true, (36239/100000)⟩⟩, ⟨.polynomial 31, [73, 69, 21], ⟨457, true, (74957/250000)⟩⟩, ⟨.polynomial 52, [88, 41, 10, 87, 61], ⟨24, true, (42761/250000)⟩⟩, ⟨.polynomial 54, [0, 85, 11, 50, 59], ⟨27, true, (127527/1000000)⟩⟩, ⟨.polynomial 32, [90, 4, 36, 54, 13], ⟨123, true, (128109/1000000)⟩⟩, ⟨.polynomial 33, [55, 80, 0, 6, 36], ⟨235, true, (15017/100000)⟩⟩, ⟨.polynomial 47, [0, 82, 87, 7, 59], ⟨234, true, (98561/1000000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (98561/1000000)⟩, ⟨235, true, (15017/100000)⟩, ⟨123, true, (128109/1000000)⟩, ⟨27, true, (127527/1000000)⟩, ⟨24, true, (42761/250000)⟩, ⟨457, true, (74957/250000)⟩, ⟨145, true, (36239/100000)⟩, ⟨134, true, (256433/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [9, 77, 87, 79, 37], ⟨246, true, (151713/1000000)⟩⟩, ⟨.polynomial 5, [9, 78, 8, 80, 38], ⟨346, true, (163351/1000000)⟩⟩, ⟨.polynomial 7, [93, 7, 92, 10, 67], ⟨357, true, (138551/500000)⟩⟩, ⟨.polynomial 48, [94, 81, 14, 11, 68], ⟨359, true, (114791/500000)⟩⟩, ⟨.polynomial 9, [85, 9, 1, 83, 65], ⟨567, true, (57039/500000)⟩⟩, ⟨.polynomial 35, [44, 76, 15, 85, 40], ⟨17, true, (132193/1000000)⟩⟩, ⟨.polynomial 37, [20, 86, 11, 45, 96, 13, 42], ⟨47, true, (76103/250000)⟩⟩, ⟨.polynomial 39, [12, 27, 97, 5, 0, 88, 72], ⟨367, true, (211773/1000000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (211773/1000000)⟩, ⟨47, true, (76103/250000)⟩, ⟨17, true, (132193/1000000)⟩, ⟨567, true, (57039/500000)⟩, ⟨359, true, (114791/500000)⟩, ⟨357, true, (138551/500000)⟩, ⟨346, true, (163351/1000000)⟩, ⟨246, true, (151713/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨367, true, (211773/1000000)⟩, ⟨47, true, (76103/250000)⟩, ⟨17, true, (132193/1000000)⟩, ⟨567, true, (57039/500000)⟩, ⟨359, true, (114791/500000)⟩, ⟨357, true, (138551/500000)⟩, ⟨346, true, (163351/1000000)⟩, ⟨246, true, (151713/1000000)⟩, ⟨234, true, (98561/1000000)⟩, ⟨235, true, (15017/100000)⟩, ⟨123, true, (128109/1000000)⟩, ⟨27, true, (127527/1000000)⟩, ⟨24, true, (42761/250000)⟩, ⟨457, true, (74957/250000)⟩, ⟨145, true, (36239/100000)⟩, ⟨134, true, (256433/500000)⟩, ⟨59, true, (1567/5000)⟩, ⟨15, true, (17761/50000)⟩, ⟨14, true, (258759/500000)⟩, ⟨16, false, (592513/1000000)⟩, ⟨367, false, (328157/1000000)⟩, ⟨37, true, (27821/125000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨67, true, (31319/200000)⟩, ⟨579, true, (637/5000)⟩, ⟨347, true, (163433/500000)⟩, ⟨135, false, (163551/250000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (349137/1000000)⟩, ⟨139, true, (18373/62500)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 27, 29, 32, 33, 36, 37, 40, 41, 44, 46, 47, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 39, [37, 20, 62, 6, 1, 53, 13], ⟨36, false, (122021/200000)⟩⟩, ⟨.polynomial 49, [64, 50, 18, 7, 30, 52, 28], ⟨46, true, (1709/8000)⟩⟩, ⟨.polynomial 50, [47, 28, 32, 15, 6, 50, 29], ⟨479, true, (213831/1000000)⟩⟩, ⟨.polynomial 55, [67, 26, 21, 56, 32, 54, 31], ⟨56, true, (204667/1000000)⟩⟩, ⟨.polynomial 41, [12, 27, 63, 57, 14, 55, 32], ⟨256, true, (27743/250000)⟩⟩, ⟨.polynomial 13, [70, 30, 14, 66, 68, 61, 46], ⟨379, true, (54401/500000)⟩⟩, ⟨.polynomial 56, [17, 67, 62], ⟨29, true, (313527/1000000)⟩⟩, ⟨.polynomial 43, [5, 3, 58], ⟨45, true, (127823/250000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (127823/250000)⟩, ⟨29, true, (313527/1000000)⟩, ⟨379, true, (54401/500000)⟩, ⟨256, true, (27743/250000)⟩, ⟨56, true, (204667/1000000)⟩, ⟨479, true, (213831/1000000)⟩, ⟨46, true, (1709/8000)⟩, ⟨36, false, (122021/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [9, 10, 56], ⟨14, true, (105921/200000)⟩⟩, ⟨.polynomial 51, [10, 70, 6], ⟨49, true, (611243/1000000)⟩⟩, ⟨.polynomial 44, [72, 12, 32], ⟨15, true, (177653/500000)⟩⟩, ⟨.polynomial 16, [18, 6, 62], ⟨245, true, (71137/200000)⟩⟩, ⟨.polynomial 17, [18, 65, 63], ⟨345, true, (349351/1000000)⟩⟩, ⟨.polynomial 45, [65, 7, 55], ⟨139, true, (147401/500000)⟩⟩, ⟨.polynomial 20, [65, 61, 17], ⟨457, true, (150039/500000)⟩⟩, ⟨.polynomial 21, [4], ⟨13, true, (177653/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (177653/500000)⟩, ⟨457, true, (150039/500000)⟩, ⟨139, true, (147401/500000)⟩, ⟨345, true, (349351/1000000)⟩, ⟨245, true, (71137/200000)⟩, ⟨15, true, (177653/500000)⟩, ⟨49, true, (611243/1000000)⟩, ⟨14, true, (105921/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [30], ⟨134, false, (63761/100000)⟩⟩, ⟨.polynomial 22, [32], ⟨145, false, (243567/500000)⟩⟩, ⟨.polynomial 23, [5], ⟨135, false, (650649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [56, 70, 15, 17, 3, 2, 0], ⟨136, false, (511197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [55, 17, 81, 21, 32, 13], ⟨27, true, (132663/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 43, 23, 83, 85, 8, 36], ⟨347, true, (10269/31250)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [41, 65, 46, 24, 38, 67, 66], ⟨579, true, (127593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [56, 74, 76, 29, 86, 15], ⟨56, true, (205833/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (205833/1000000)⟩, ⟨579, true, (127593/1000000)⟩, ⟨347, true, (10269/31250)⟩, ⟨27, true, (132663/1000000)⟩, ⟨136, false, (511197/1000000)⟩, ⟨135, false, (650649/1000000)⟩, ⟨145, false, (243567/500000)⟩, ⟨134, false, (63761/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 75, 77, 30, 8, 15, 13], ⟨16, true, (38977/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [58, 76, 78, 31, 46, 26, 87], ⟨67, true, (160423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [59, 77, 79, 32, 31, 11], ⟨567, true, (7133/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [10, 75, 79, 5, 10], ⟨347, false, (45161/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [9, 50, 80, 33, 91, 12], ⟨37, true, (227027/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [9, 72, 29, 81, 68, 28], ⟨37, false, (265423/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 73, 30, 82, 14, 5], ⟨17, true, (33887/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [11, 74, 31, 83, 11], ⟨367, false, (325197/1000000)⟩⟩]
def state35 : List Endpoint := [⟨367, false, (325197/1000000)⟩, ⟨17, true, (33887/250000)⟩, ⟨37, false, (265423/500000)⟩, ⟨37, true, (227027/1000000)⟩, ⟨347, false, (45161/100000)⟩, ⟨567, true, (7133/62500)⟩, ⟨67, true, (160423/1000000)⟩, ⟨16, true, (38977/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨367, false, (325197/1000000)⟩, ⟨17, true, (33887/250000)⟩, ⟨37, false, (265423/500000)⟩, ⟨37, true, (227027/1000000)⟩, ⟨347, false, (45161/100000)⟩, ⟨567, true, (7133/62500)⟩, ⟨67, true, (160423/1000000)⟩, ⟨56, true, (205833/1000000)⟩, ⟨579, true, (127593/1000000)⟩, ⟨347, true, (10269/31250)⟩, ⟨27, true, (132663/1000000)⟩, ⟨135, false, (650649/1000000)⟩, ⟨145, false, (243567/500000)⟩, ⟨134, false, (63761/100000)⟩, ⟨13, true, (177653/500000)⟩, ⟨139, true, (147401/500000)⟩, ⟨345, true, (349351/1000000)⟩, ⟨245, true, (71137/200000)⟩, ⟨49, true, (611243/1000000)⟩, ⟨256, true, (27743/250000)⟩, ⟨46, true, (1709/8000)⟩, ⟨47, true, (76103/250000)⟩, ⟨234, true, (98561/1000000)⟩, ⟨145, true, (36239/100000)⟩, ⟨134, true, (256433/500000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 27, 30, 33, 40, 46, 47, 54, 55, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [12, 26, 45, 47, 60, 59, 14], ⟨36, true, (85957/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [13, 27, 46, 48, 33, 31], ⟨16, false, (591479/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [14, 28, 47, 49, 19, 57], ⟨246, true, (15301/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [15, 29, 48, 50, 19, 27], ⟨346, true, (2572/15625)⟩⟩, ⟨.polynomial 24, [8, 6], ⟨34, false, (3167/5000)⟩⟩, ⟨.polynomial 25, [15, 62, 57], ⟨29, true, (318663/1000000)⟩⟩, ⟨.polynomial 46, [26, 13, 53], ⟨45, true, (256229/500000)⟩⟩, ⟨.polynomial 53, [28, 8, 51], ⟨14, true, (3331/6250)⟩⟩]
def state36 : List Endpoint := [⟨14, true, (3331/6250)⟩, ⟨45, true, (256229/500000)⟩, ⟨29, true, (318663/1000000)⟩, ⟨34, false, (3167/5000)⟩, ⟨346, true, (2572/15625)⟩, ⟨246, true, (15301/100000)⟩, ⟨16, false, (591479/1000000)⟩, ⟨36, true, (85957/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [66, 9, 33], ⟨15, true, (358661/1000000)⟩⟩, ⟨.polynomial 27, [67, 66, 17], ⟨59, true, (313593/1000000)⟩⟩, ⟨.polynomial 29, [7, 29, 57], ⟨245, true, (178491/500000)⟩⟩, ⟨.polynomial 0, [7, 60, 58], ⟨345, true, (21913/62500)⟩⟩, ⟨.polynomial 30, [21, 60, 56], ⟨134, true, (32163/62500)⟩⟩, ⟨.polynomial 31, [60, 56, 18], ⟨457, true, (9379/31250)⟩⟩, ⟨.polynomial 52, [75, 32, 8, 74, 48], ⟨24, true, (17513/100000)⟩⟩, ⟨.polynomial 54, [0, 72, 9, 36, 46], ⟨27, true, (134979/1000000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (134979/1000000)⟩, ⟨24, true, (17513/100000)⟩, ⟨457, true, (9379/31250)⟩, ⟨134, true, (32163/62500)⟩, ⟨345, true, (21913/62500)⟩, ⟨245, true, (178491/500000)⟩, ⟨59, true, (313593/1000000)⟩, ⟨15, true, (358661/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [77, 3, 30, 38, 11], ⟨123, true, (65423/500000)⟩⟩, ⟨.polynomial 33, [39, 67, 0, 5, 30], ⟨235, true, (6153/40000)⟩⟩, ⟨.polynomial 47, [0, 69, 74, 6, 46], ⟨234, true, (99743/1000000)⟩⟩, ⟨.polynomial 4, [8, 64, 74, 66, 31], ⟨246, true, (153257/1000000)⟩⟩, ⟨.polynomial 5, [8, 65, 7, 67, 32], ⟨346, true, (8259/50000)⟩⟩, ⟨.polynomial 7, [80, 7, 79, 9, 54], ⟨357, true, (55529/200000)⟩⟩, ⟨.polynomial 48, [81, 68, 12, 10, 55], ⟨359, true, (46147/200000)⟩⟩, ⟨.polynomial 37, [16, 71, 9, 37, 81, 10, 34], ⟨47, true, (38837/125000)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (38837/125000)⟩, ⟨359, true, (46147/200000)⟩, ⟨357, true, (55529/200000)⟩, ⟨346, true, (8259/50000)⟩, ⟨246, true, (153257/1000000)⟩, ⟨234, true, (99743/1000000)⟩, ⟨235, true, (6153/40000)⟩, ⟨123, true, (65423/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [10, 23, 82, 3, 0, 73, 57], ⟨367, true, (106847/500000)⟩⟩, ⟨.polynomial 39, [58, 25, 83, 4, 1, 74, 11], ⟨36, false, (37511/62500)⟩⟩, ⟨.polynomial 57, [72, 25, 16, 5, 44, 75, 59], ⟨369, true, (101899/500000)⟩⟩, ⟨.polynomial 49, [86, 72, 18, 6, 41, 74, 38], ⟨46, true, (108773/500000)⟩⟩, ⟨.polynomial 50, [69, 37, 43, 14, 5, 72, 39], ⟨479, true, (215933/1000000)⟩⟩, ⟨.polynomial 55, [89, 55, 21, 78, 43, 76, 42], ⟨56, true, (207819/1000000)⟩⟩, ⟨.polynomial 41, [11, 56, 85, 79, 13, 77, 43], ⟨256, true, (55849/500000)⟩⟩, ⟨.polynomial 13, [92, 39, 13, 88, 90, 83, 68], ⟨379, true, (2733/25000)⟩⟩]
def state39 : List Endpoint := [⟨379, true, (2733/25000)⟩, ⟨256, true, (55849/500000)⟩, ⟨56, true, (207819/1000000)⟩, ⟨479, true, (215933/1000000)⟩, ⟨46, true, (108773/500000)⟩, ⟨369, true, (101899/500000)⟩, ⟨36, false, (37511/62500)⟩, ⟨367, true, (106847/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [16, 89, 84], ⟨29, true, (320979/1000000)⟩⟩, ⟨.polynomial 43, [5, 3, 80], ⟨45, true, (103673/200000)⟩⟩, ⟨.polynomial 15, [10, 35, 78], ⟨14, true, (134811/250000)⟩⟩, ⟨.polynomial 51, [11, 92, 6], ⟨49, true, (619629/1000000)⟩⟩, ⟨.polynomial 16, [16, 5, 83], ⟨245, true, (71591/200000)⟩⟩, ⟨.polynomial 17, [16, 86, 84], ⟨345, true, (17559/50000)⟩⟩, ⟨.polynomial 45, [86, 6, 76], ⟨139, true, (7383/25000)⟩⟩, ⟨.polynomial 21, [30], ⟨13, true, (358661/1000000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (358661/1000000)⟩, ⟨139, true, (7383/25000)⟩, ⟨345, true, (17559/50000)⟩, ⟨245, true, (71591/200000)⟩, ⟨49, true, (619629/1000000)⟩, ⟨14, true, (134811/250000)⟩, ⟨45, true, (103673/200000)⟩, ⟨29, true, (320979/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨13, true, (358661/1000000)⟩, ⟨139, true, (7383/25000)⟩, ⟨345, true, (17559/50000)⟩, ⟨245, true, (71591/200000)⟩, ⟨49, true, (619629/1000000)⟩, ⟨14, true, (134811/250000)⟩, ⟨45, true, (103673/200000)⟩, ⟨29, true, (320979/1000000)⟩, ⟨256, true, (55849/500000)⟩, ⟨56, true, (207819/1000000)⟩, ⟨479, true, (215933/1000000)⟩, ⟨46, true, (108773/500000)⟩, ⟨369, true, (101899/500000)⟩, ⟨36, false, (37511/62500)⟩, ⟨367, true, (106847/500000)⟩, ⟨47, true, (38837/125000)⟩, ⟨357, true, (55529/200000)⟩, ⟨346, true, (8259/50000)⟩, ⟨234, true, (99743/1000000)⟩, ⟨235, true, (6153/40000)⟩, ⟨123, true, (65423/500000)⟩, ⟨27, true, (134979/1000000)⟩, ⟨24, true, (17513/100000)⟩, ⟨134, true, (32163/62500)⟩, ⟨59, true, (313593/1000000)⟩, ⟨15, true, (358661/1000000)⟩, ⟨16, false, (591479/1000000)⟩, ⟨17, true, (33887/250000)⟩, ⟨37, true, (227027/1000000)⟩, ⟨347, false, (45161/100000)⟩, ⟨67, true, (160423/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 30, 31, 38, 41, 43, 44, 46, 53, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [23], ⟨145, false, (30337/62500)⟩⟩, ⟨.polynomial 23, [3], ⟨135, false, (32441/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [46, 62, 67, 23, 11, 10, 50], ⟨567, true, (114573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [44, 58, 12, 14, 3, 34, 1], ⟨136, false, (509653/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [43, 14, 69, 19, 26, 11], ⟨27, true, (69111/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 38, 32, 71, 73, 7, 28], ⟨347, true, (329567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [32, 53, 36, 33, 30, 55, 54], ⟨579, true, (31921/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [44, 62, 64, 24, 7, 12, 32], ⟨16, true, (6162/15625)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (6162/15625)⟩, ⟨579, true, (31921/250000)⟩, ⟨347, true, (329567/1000000)⟩, ⟨27, true, (69111/500000)⟩, ⟨136, false, (509653/1000000)⟩, ⟨567, true, (114573/1000000)⟩, ⟨135, false, (32441/50000)⟩, ⟨145, false, (30337/62500)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [45, 63, 65, 25, 36, 23, 74], ⟨67, true, (162547/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 42, 65, 25, 76, 9], ⟨37, true, (1147/5000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [6, 57, 24, 66, 53, 23], ⟨37, false, (264321/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 58, 25, 67, 11, 3], ⟨17, true, (13741/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [8, 59, 26, 68, 8], ⟨367, false, (323653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [12, 47, 66, 68, 81, 80, 13], ⟨36, true, (34469/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [13, 48, 67, 69, 54, 52], ⟨16, false, (590899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [14, 49, 68, 70, 33, 34, 35], ⟨236, true, (3627/31250)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (3627/31250)⟩, ⟨16, false, (590899/1000000)⟩, ⟨36, true, (34469/100000)⟩, ⟨367, false, (323653/1000000)⟩, ⟨17, true, (13741/100000)⟩, ⟨37, false, (264321/500000)⟩, ⟨37, true, (1147/5000)⟩, ⟨67, true, (162547/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [15, 50, 69, 71, 19, 79], ⟨246, true, (76997/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [16, 51, 70, 72, 19, 40], ⟨346, true, (165883/1000000)⟩⟩, ⟨.polynomial 24, [47, 7], ⟨34, false, (632343/1000000)⟩⟩, ⟨.polynomial 25, [14, 84, 79], ⟨29, true, (162111/500000)⟩⟩, ⟨.polynomial 53, [35, 8, 72], ⟨14, true, (270553/500000)⟩⟩, ⟨.polynomial 26, [87, 9, 54], ⟨15, true, (360523/1000000)⟩⟩, ⟨.polynomial 27, [88, 87, 15], ⟨59, true, (78421/250000)⟩⟩, ⟨.polynomial 29, [6, 31, 78], ⟨245, true, (89673/250000)⟩⟩]
def state43 : List Endpoint := [⟨245, true, (89673/250000)⟩, ⟨59, true, (78421/250000)⟩, ⟨15, true, (360523/1000000)⟩, ⟨14, true, (270553/500000)⟩, ⟨29, true, (162111/500000)⟩, ⟨34, false, (632343/1000000)⟩, ⟨346, true, (165883/1000000)⟩, ⟨246, true, (76997/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 0, [6, 81, 79], ⟨345, true, (351883/1000000)⟩⟩, ⟨.polynomial 30, [19, 81, 77], ⟨134, true, (515567/1000000)⟩⟩, ⟨.polynomial 31, [81, 77, 23], ⟨457, true, (300573/1000000)⟩⟩, ⟨.polynomial 52, [96, 31, 7, 95, 69], ⟨24, true, (177933/1000000)⟩⟩, ⟨.polynomial 58, [0, 5, 8, 34, 67], ⟨25, true, (16671/62500)⟩⟩, ⟨.polynomial 54, [1, 94, 9, 44, 68], ⟨27, true, (139733/1000000)⟩⟩, ⟨.polynomial 32, [99, 4, 30, 48, 11], ⟨123, true, (132399/1000000)⟩⟩, ⟨.polynomial 33, [49, 89, 0, 6, 62], ⟨235, true, (6237/40000)⟩⟩]
def state44 : List Endpoint := [⟨235, true, (6237/40000)⟩, ⟨123, true, (132399/1000000)⟩, ⟨27, true, (139733/1000000)⟩, ⟨25, true, (16671/62500)⟩, ⟨24, true, (177933/1000000)⟩, ⟨457, true, (300573/1000000)⟩, ⟨134, true, (515567/1000000)⟩, ⟨345, true, (351883/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨235, true, (6237/40000)⟩, ⟨123, true, (132399/1000000)⟩, ⟨27, true, (139733/1000000)⟩, ⟨25, true, (16671/62500)⟩, ⟨24, true, (177933/1000000)⟩, ⟨457, true, (300573/1000000)⟩, ⟨134, true, (515567/1000000)⟩, ⟨345, true, (351883/1000000)⟩, ⟨245, true, (89673/250000)⟩, ⟨59, true, (78421/250000)⟩, ⟨15, true, (360523/1000000)⟩, ⟨14, true, (270553/500000)⟩, ⟨29, true, (162111/500000)⟩, ⟨236, true, (3627/31250)⟩, ⟨16, false, (590899/1000000)⟩, ⟨36, true, (34469/100000)⟩, ⟨367, false, (323653/1000000)⟩, ⟨17, true, (13741/100000)⟩, ⟨37, true, (1147/5000)⟩, ⟨67, true, (162547/1000000)⟩, ⟨579, true, (31921/250000)⟩, ⟨347, true, (329567/1000000)⟩, ⟨136, false, (509653/1000000)⟩, ⟨135, false, (32441/50000)⟩, ⟨145, false, (30337/62500)⟩, ⟨13, true, (358661/1000000)⟩, ⟨139, true, (7383/25000)⟩, ⟨45, true, (103673/200000)⟩, ⟨369, true, (101899/500000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 30, 31, 32, 33, 38, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [0, 56, 61, 7, 34], ⟨234, true, (10041/100000)⟩⟩, ⟨.polynomial 59, [2, 29, 14, 27, 23], ⟨239, true, (30049/250000)⟩⟩, ⟨.polynomial 4, [10, 52, 62, 54, 26], ⟨246, true, (30827/200000)⟩⟩, ⟨.polynomial 5, [10, 53, 9, 55, 27], ⟨346, true, (166201/1000000)⟩⟩, ⟨.polynomial 60, [7, 55, 13, 12, 43], ⟨259, true, (199017/1000000)⟩⟩, ⟨.polynomial 7, [69, 10, 68, 12, 44], ⟨357, true, (278159/1000000)⟩⟩, ⟨.polynomial 48, [70, 57, 15, 13, 45], ⟨359, true, (231361/1000000)⟩⟩, ⟨.polynomial 61, [14, 65, 37, 5, 13, 2, 30], ⟨249, true, (376591/1000000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (376591/1000000)⟩, ⟨359, true, (231361/1000000)⟩, ⟨357, true, (278159/1000000)⟩, ⟨259, true, (199017/1000000)⟩, ⟨346, true, (166201/1000000)⟩, ⟨246, true, (30827/200000)⟩, ⟨239, true, (30049/250000)⟩, ⟨234, true, (10041/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 37, [35, 61, 13, 33, 71, 14, 31], ⟨47, true, (157177/500000)⟩⟩, ⟨.polynomial 39, [14, 24, 72, 5, 0, 63, 48], ⟨367, true, (214921/1000000)⟩⟩, ⟨.polynomial 39, [49, 26, 73, 6, 1, 64, 15], ⟨36, false, (118859/200000)⟩⟩, ⟨.polynomial 49, [75, 61, 21, 7, 36, 63, 34], ⟨46, true, (109841/500000)⟩⟩, ⟨.polynomial 50, [58, 33, 38, 17, 5, 61, 35], ⟨479, true, (54303/250000)⟩⟩, ⟨.polynomial 55, [78, 45, 24, 67, 38, 65, 42], ⟨56, true, (26187/125000)⟩⟩, ⟨.polynomial 41, [13, 46, 74, 68, 15, 66, 43], ⟨256, true, (112109/1000000)⟩⟩, ⟨.polynomial 62, [19, 35, 7, 78, 27, 20, 52], ⟨257, true, (92451/500000)⟩⟩]
def state46 : List Endpoint := [⟨257, true, (92451/500000)⟩, ⟨256, true, (112109/1000000)⟩, ⟨56, true, (26187/125000)⟩, ⟨479, true, (54303/250000)⟩, ⟨46, true, (109841/500000)⟩, ⟨36, false, (118859/200000)⟩, ⟨367, true, (214921/1000000)⟩, ⟨47, true, (157177/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 13, [82, 36, 16, 78, 80, 73, 58], ⟨379, true, (6851/62500)⟩⟩, ⟨.polynomial 56, [19, 79, 74], ⟨29, true, (325733/1000000)⟩⟩, ⟨.polynomial 43, [6, 4, 70], ⟨45, true, (261089/500000)⟩⟩, ⟨.polynomial 15, [10, 36, 68], ⟨14, true, (136191/250000)⟩⟩, ⟨.polynomial 51, [11, 82, 7], ⟨49, true, (312283/500000)⟩⟩, ⟨.polynomial 16, [18, 6, 73], ⟨245, true, (89811/250000)⟩⟩, ⟨.polynomial 17, [18, 76, 74], ⟨345, true, (352201/1000000)⟩⟩, ⟨.polynomial 18, [76, 13, 67], ⟨136, true, (400921/1000000)⟩⟩]
def state47 : List Endpoint := [⟨136, true, (400921/1000000)⟩, ⟨345, true, (352201/1000000)⟩, ⟨245, true, (89811/250000)⟩, ⟨49, true, (312283/500000)⟩, ⟨14, true, (136191/250000)⟩, ⟨45, true, (261089/500000)⟩, ⟨29, true, (325733/1000000)⟩, ⟨379, true, (6851/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [77, 7, 67], ⟨139, true, (4619/15625)⟩⟩, ⟨.polynomial 21, [35], ⟨13, true, (360523/1000000)⟩⟩, ⟨.polynomial 22, [32], ⟨145, false, (484433/1000000)⟩⟩, ⟨.polynomial 23, [4], ⟨135, false, (647799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [69, 85, 90, 30, 14, 13, 73], ⟨567, true, (11491/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [68, 81, 15, 17, 3, 58, 1], ⟨136, false, (254401/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [67, 17, 92, 21, 34, 12], ⟨27, true, (8857/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 62, 48, 94, 96, 8, 37], ⟨347, true, (330107/1000000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (330107/1000000)⟩, ⟨27, true, (8857/62500)⟩, ⟨136, false, (254401/500000)⟩, ⟨567, true, (11491/100000)⟩, ⟨135, false, (647799/1000000)⟩, ⟨145, false, (484433/1000000)⟩, ⟨13, true, (360523/1000000)⟩, ⟨139, true, (4619/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [46, 76, 51, 49, 41, 78, 77], ⟨579, true, (31933/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [68, 85, 87, 29, 7, 13, 43], ⟨16, true, (396953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [69, 86, 88, 30, 52, 25, 97], ⟨67, true, (8187/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 66, 88, 29, 99, 9], ⟨37, true, (115423/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 80, 26, 89, 10, 2], ⟨17, true, (138453/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [7, 81, 27, 90, 7], ⟨367, false, (161401/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [11, 70, 88, 90, 103, 102, 12], ⟨36, true, (34517/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [12, 71, 89, 91, 77, 75], ⟨16, false, (590579/1000000)⟩⟩]
def state49 : List Endpoint := [⟨16, false, (590579/1000000)⟩, ⟨36, true, (34517/100000)⟩, ⟨367, false, (161401/500000)⟩, ⟨17, true, (138453/1000000)⟩, ⟨37, true, (115423/500000)⟩, ⟨67, true, (8187/50000)⟩, ⟨16, true, (396953/1000000)⟩, ⟨579, true, (31933/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨16, false, (590579/1000000)⟩, ⟨36, true, (34517/100000)⟩, ⟨367, false, (161401/500000)⟩, ⟨17, true, (138453/1000000)⟩, ⟨37, true, (115423/500000)⟩, ⟨67, true, (8187/50000)⟩, ⟨579, true, (31933/250000)⟩, ⟨347, true, (330107/1000000)⟩, ⟨27, true, (8857/62500)⟩, ⟨567, true, (11491/100000)⟩, ⟨135, false, (647799/1000000)⟩, ⟨145, false, (484433/1000000)⟩, ⟨13, true, (360523/1000000)⟩, ⟨139, true, (4619/15625)⟩, ⟨136, true, (400921/1000000)⟩, ⟨345, true, (352201/1000000)⟩, ⟨245, true, (89811/250000)⟩, ⟨49, true, (312283/500000)⟩, ⟨45, true, (261089/500000)⟩, ⟨257, true, (92451/500000)⟩, ⟨256, true, (112109/1000000)⟩, ⟨36, false, (118859/200000)⟩, ⟨47, true, (157177/500000)⟩, ⟨234, true, (10041/100000)⟩, ⟨235, true, (6237/40000)⟩, ⟨123, true, (132399/1000000)⟩, ⟨134, true, (515567/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 29, 31, 39, 40, 41, 46, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [11, 30, 48, 50, 23, 24, 25], ⟨236, true, (14651/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [12, 31, 49, 51, 17, 59], ⟨246, true, (77273/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [13, 32, 50, 52, 17, 28], ⟨346, true, (166591/1000000)⟩⟩, ⟨.polynomial 25, [11, 63, 58], ⟨29, true, (10241/31250)⟩⟩, ⟨.polynomial 53, [26, 7, 51], ⟨14, true, (545807/1000000)⟩⟩, ⟨.polynomial 26, [66, 8, 34], ⟨15, true, (180783/500000)⟩⟩, ⟨.polynomial 27, [67, 66, 12], ⟨59, true, (78433/250000)⟩⟩, ⟨.polynomial 29, [5, 27, 57], ⟨245, true, (71931/200000)⟩⟩]
def state50 : List Endpoint := [⟨245, true, (71931/200000)⟩, ⟨59, true, (78433/250000)⟩, ⟨15, true, (180783/500000)⟩, ⟨14, true, (545807/1000000)⟩, ⟨29, true, (10241/31250)⟩, ⟨346, true, (166591/1000000)⟩, ⟨246, true, (77273/500000)⟩, ⟨236, true, (14651/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 0, [5, 60, 58], ⟨345, true, (352591/1000000)⟩⟩, ⟨.polynomial 30, [16, 60, 56], ⟨134, true, (516107/1000000)⟩⟩, ⟨.polynomial 31, [60, 56, 19], ⟨457, true, (30091/100000)⟩⟩, ⟨.polynomial 52, [75, 28, 7, 74, 49], ⟨24, true, (22457/125000)⟩⟩, ⟨.polynomial 54, [0, 72, 8, 34, 47], ⟨27, true, (35661/250000)⟩⟩, ⟨.polynomial 63, [77, 27, 25, 12, 34], ⟨123, true, (66921/500000)⟩⟩, ⟨.polynomial 33, [37, 67, 0, 5, 41], ⟨235, true, (9839/62500)⟩⟩, ⟨.polynomial 47, [0, 69, 74, 6, 47], ⟨234, true, (100847/1000000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (100847/1000000)⟩, ⟨235, true, (9839/62500)⟩, ⟨123, true, (66921/500000)⟩, ⟨27, true, (35661/250000)⟩, ⟨24, true, (22457/125000)⟩, ⟨457, true, (30091/100000)⟩, ⟨134, true, (516107/1000000)⟩, ⟨345, true, (352591/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 5, [7, 64, 6, 66, 27], ⟨346, true, (16677/100000)⟩⟩, ⟨.polynomial 7, [79, 6, 78, 8, 54], ⟨357, true, (278513/1000000)⟩⟩, ⟨.polynomial 48, [80, 67, 11, 9, 55], ⟨359, true, (231707/1000000)⟩⟩, ⟨.polynomial 37, [37, 70, 8, 31, 80, 9, 29], ⟨47, true, (158263/500000)⟩⟩, ⟨.polynomial 64, [12, 71, 9, 6, 39, 10, 30], ⟨247, true, (261117/1000000)⟩⟩, ⟨.polynomial 39, [10, 22, 82, 4, 1, 73, 58], ⟨367, true, (215669/1000000)⟩⟩, ⟨.polynomial 39, [59, 24, 83, 5, 2, 74, 11], ⟨36, false, (590831/1000000)⟩⟩, ⟨.polynomial 49, [85, 71, 17, 6, 35, 73, 33], ⟨46, true, (2761/12500)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (2761/12500)⟩, ⟨36, false, (590831/1000000)⟩, ⟨367, true, (215669/1000000)⟩, ⟨247, true, (261117/1000000)⟩, ⟨47, true, (158263/500000)⟩, ⟨359, true, (231707/1000000)⟩, ⟨357, true, (278513/1000000)⟩, ⟨346, true, (16677/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [68, 31, 37, 13, 5, 71, 34], ⟨479, true, (54493/250000)⟩⟩, ⟨.polynomial 55, [88, 55, 20, 77, 37, 75, 52], ⟨56, true, (105227/500000)⟩⟩, ⟨.polynomial 41, [10, 56, 84, 78, 12, 76, 53], ⟨256, true, (2811/25000)⟩⟩, ⟨.polynomial 13, [91, 33, 12, 87, 89, 82, 67], ⟨379, true, (1716/15625)⟩⟩, ⟨.polynomial 56, [15, 88, 83], ⟨29, true, (82161/250000)⟩⟩, ⟨.polynomial 43, [5, 3, 79], ⟨45, true, (262167/500000)⟩⟩, ⟨.polynomial 15, [10, 33, 77], ⟨14, true, (547979/1000000)⟩⟩, ⟨.polynomial 51, [11, 91, 6], ⟨49, true, (313749/500000)⟩⟩]
def state53 : List Endpoint := [⟨49, true, (313749/500000)⟩, ⟨14, true, (547979/1000000)⟩, ⟨45, true, (262167/500000)⟩, ⟨29, true, (82161/250000)⟩, ⟨379, true, (1716/15625)⟩, ⟨256, true, (2811/25000)⟩, ⟨56, true, (105227/500000)⟩, ⟨479, true, (54493/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨49, true, (313749/500000)⟩, ⟨14, true, (547979/1000000)⟩, ⟨45, true, (262167/500000)⟩, ⟨29, true, (82161/250000)⟩, ⟨379, true, (1716/15625)⟩, ⟨256, true, (2811/25000)⟩, ⟨56, true, (105227/500000)⟩, ⟨479, true, (54493/250000)⟩, ⟨46, true, (2761/12500)⟩, ⟨36, false, (590831/1000000)⟩, ⟨367, true, (215669/1000000)⟩, ⟨247, true, (261117/1000000)⟩, ⟨47, true, (158263/500000)⟩, ⟨357, true, (278513/1000000)⟩, ⟨346, true, (16677/100000)⟩, ⟨234, true, (100847/1000000)⟩, ⟨235, true, (9839/62500)⟩, ⟨123, true, (66921/500000)⟩, ⟨27, true, (35661/250000)⟩, ⟨24, true, (22457/125000)⟩, ⟨134, true, (516107/1000000)⟩, ⟨59, true, (78433/250000)⟩, ⟨15, true, (180783/500000)⟩, ⟨16, false, (590579/1000000)⟩, ⟨17, true, (138453/1000000)⟩, ⟨37, true, (115423/500000)⟩, ⟨67, true, (8187/50000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 32, 35, 36, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 65, [11, 57, 47], ⟨124, true, (447117/1000000)⟩⟩, ⟨.polynomial 17, [15, 53, 51], ⟨345, true, (35277/100000)⟩⟩, ⟨.polynomial 18, [53, 12, 44], ⟨136, true, (401669/1000000)⟩⟩, ⟨.polynomial 45, [54, 7, 44], ⟨139, true, (18489/62500)⟩⟩, ⟨.polynomial 21, [26], ⟨13, true, (180783/500000)⟩⟩, ⟨.polynomial 22, [25], ⟨145, false, (483893/1000000)⟩⟩, ⟨.polynomial 23, [4], ⟨135, false, (64723/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [46, 62, 66, 25, 13, 12, 50], ⟨567, true, (57559/500000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (57559/500000)⟩, ⟨135, false, (64723/100000)⟩, ⟨145, false, (483893/1000000)⟩, ⟨13, true, (180783/500000)⟩, ⟨139, true, (18489/62500)⟩, ⟨136, true, (401669/1000000)⟩, ⟨345, true, (35277/100000)⟩, ⟨124, true, (447117/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [45, 58, 14, 16, 3, 35, 1], ⟨136, false, (63541/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [44, 16, 68, 21, 28, 12], ⟨27, true, (143843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 39, 34, 70, 72, 8, 30], ⟨347, true, (82603/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 53, 37, 35, 32, 55, 54], ⟨579, true, (127759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [45, 62, 64, 26, 7, 13, 34], ⟨16, true, (199213/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [46, 63, 65, 27, 38, 25, 73], ⟨67, true, (32891/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 43, 65, 27, 75, 9], ⟨37, true, (46339/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 57, 25, 66, 10, 2], ⟨17, true, (69521/500000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (69521/500000)⟩, ⟨37, true, (46339/200000)⟩, ⟨67, true, (32891/200000)⟩, ⟨16, true, (199213/500000)⟩, ⟨579, true, (127759/1000000)⟩, ⟨347, true, (82603/250000)⟩, ⟨27, true, (143843/1000000)⟩, ⟨136, false, (63541/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [10, 46, 64, 66, 78, 77, 11], ⟨36, true, (2159/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [11, 47, 65, 67, 53, 51], ⟨16, false, (590397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [12, 48, 66, 68, 33, 34, 35], ⟨236, true, (118061/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [13, 49, 67, 69, 17, 39], ⟨346, true, (16699/100000)⟩⟩, ⟨.polynomial 25, [10, 79, 75], ⟨29, true, (329843/1000000)⟩⟩, ⟨.polynomial 53, [33, 5, 68], ⟨14, true, (68571/125000)⟩⟩, ⟨.polynomial 26, [82, 6, 51], ⟨15, true, (72431/200000)⟩⟩, ⟨.polynomial 27, [83, 82, 11], ⟨59, true, (313759/1000000)⟩⟩]
def state56 : List Endpoint := [⟨59, true, (313759/1000000)⟩, ⟨15, true, (72431/200000)⟩, ⟨14, true, (68571/125000)⟩, ⟨29, true, (329843/1000000)⟩, ⟨346, true, (16699/100000)⟩, ⟨236, true, (118061/1000000)⟩, ⟨16, false, (590397/1000000)⟩, ⟨36, true, (2159/6250)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 0, [4, 76, 74], ⟨345, true, (35299/100000)⟩⟩, ⟨.polynomial 30, [14, 76, 72], ⟨134, true, (129103/250000)⟩⟩, ⟨.polynomial 31, [76, 72, 18], ⟨457, true, (150559/500000)⟩⟩, ⟨.polynomial 52, [90, 27, 6, 89, 65], ⟨24, true, (180699/1000000)⟩⟩, ⟨.polynomial 54, [0, 87, 7, 40, 63], ⟨27, true, (144411/1000000)⟩⟩, ⟨.polynomial 63, [92, 26, 24, 10, 38], ⟨123, true, (135473/1000000)⟩⟩, ⟨.polynomial 33, [45, 83, 0, 5, 57], ⟨235, true, (79387/500000)⟩⟩, ⟨.polynomial 47, [0, 85, 89, 6, 63], ⟨234, true, (101193/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (101193/1000000)⟩, ⟨235, true, (79387/500000)⟩, ⟨123, true, (135473/1000000)⟩, ⟨27, true, (144411/1000000)⟩, ⟨24, true, (180699/1000000)⟩, ⟨457, true, (150559/500000)⟩, ⟨134, true, (129103/250000)⟩, ⟨345, true, (35299/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨234, true, (101193/1000000)⟩, ⟨235, true, (79387/500000)⟩, ⟨123, true, (135473/1000000)⟩, ⟨27, true, (144411/1000000)⟩, ⟨24, true, (180699/1000000)⟩, ⟨457, true, (150559/500000)⟩, ⟨134, true, (129103/250000)⟩, ⟨345, true, (35299/100000)⟩, ⟨59, true, (313759/1000000)⟩, ⟨15, true, (72431/200000)⟩, ⟨14, true, (68571/125000)⟩, ⟨16, false, (590397/1000000)⟩, ⟨36, true, (2159/6250)⟩, ⟨17, true, (69521/500000)⟩, ⟨37, true, (46339/200000)⟩, ⟨67, true, (32891/200000)⟩, ⟨579, true, (127759/1000000)⟩, ⟨347, true, (82603/250000)⟩, ⟨135, false, (64723/100000)⟩, ⟨145, false, (483893/1000000)⟩, ⟨13, true, (180783/500000)⟩, ⟨139, true, (18489/62500)⟩, ⟨124, true, (447117/1000000)⟩, ⟨45, true, (262167/500000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21, 25, 26, 27, 28, 31, 34, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 5, [7, 44, 6, 46, 19], ⟨346, true, (167091/1000000)⟩⟩, ⟨.polynomial 7, [56, 6, 55, 8, 34], ⟨357, true, (139363/500000)⟩⟩, ⟨.polynomial 48, [57, 47, 10, 9, 35], ⟨359, true, (231903/1000000)⟩⟩, ⟨.polynomial 37, [26, 50, 8, 23, 57, 9, 21], ⟨47, true, (317759/1000000)⟩⟩, ⟨.polynomial 39, [9, 16, 58, 3, 0, 52, 37], ⟨367, true, (2161/10000)⟩⟩, ⟨.polynomial 49, [60, 49, 14, 4, 25, 51, 23], ⟨46, true, (55389/250000)⟩⟩, ⟨.polynomial 50, [46, 23, 27, 11, 3, 49, 24], ⟨479, true, (54607/250000)⟩⟩, ⟨.polynomial 55, [63, 34, 17, 55, 27, 53, 31], ⟨56, true, (211009/1000000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (211009/1000000)⟩, ⟨479, true, (54607/250000)⟩, ⟨46, true, (55389/250000)⟩, ⟨367, true, (2161/10000)⟩, ⟨47, true, (317759/1000000)⟩, ⟨359, true, (231903/1000000)⟩, ⟨357, true, (139363/500000)⟩, ⟨346, true, (167091/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 41, [8, 35, 30, 56, 10, 54, 32], ⟨256, true, (112969/1000000)⟩⟩, ⟨.polynomial 13, [66, 25, 10, 62, 64, 59, 45], ⟨379, true, (11001/100000)⟩⟩, ⟨.polynomial 56, [13, 63, 60], ⟨29, true, (330411/1000000)⟩⟩, ⟨.polynomial 43, [5, 3, 57], ⟨45, true, (105113/200000)⟩⟩, ⟨.polynomial 15, [8, 25, 55], ⟨14, true, (549801/1000000)⟩⟩, ⟨.polynomial 51, [9, 66, 6], ⟨49, true, (629187/1000000)⟩⟩, ⟨.polynomial 17, [13, 62, 60], ⟨345, true, (353091/1000000)⟩⟩, ⟨.polynomial 45, [62, 5, 52], ⟨139, true, (29601/100000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (29601/100000)⟩, ⟨345, true, (353091/1000000)⟩, ⟨49, true, (629187/1000000)⟩, ⟨14, true, (549801/1000000)⟩, ⟨45, true, (105113/200000)⟩, ⟨29, true, (330411/1000000)⟩, ⟨379, true, (11001/100000)⟩, ⟨256, true, (112969/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 21, [25], ⟨13, true, (72431/200000)⟩⟩, ⟨.polynomial 22, [23], ⟨145, false, (120897/250000)⟩⟩, ⟨.polynomial 23, [3], ⟨135, false, (646909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [54, 69, 72, 22, 11, 10, 58], ⟨567, true, (115293/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [53, 66, 12, 14, 3, 44, 1], ⟨136, false, (508061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [52, 14, 74, 17, 25, 10], ⟨27, true, (145111/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [52, 48, 35, 76, 78, 7, 28], ⟨347, true, (66117/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 61, 38, 36, 31, 63, 62], ⟨579, true, (63887/500000)⟩⟩]
def state60 : List Endpoint := [⟨579, true, (63887/500000)⟩, ⟨347, true, (66117/200000)⟩, ⟨27, true, (145111/1000000)⟩, ⟨136, false, (508061/1000000)⟩, ⟨567, true, (115293/1000000)⟩, ⟨135, false, (646909/1000000)⟩, ⟨145, false, (120897/250000)⟩, ⟨13, true, (72431/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 70, 72, 23, 7, 11, 33], ⟨16, true, (199629/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [54, 71, 73, 24, 39, 21, 79], ⟨67, true, (164867/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 52, 73, 24, 81, 9], ⟨37, true, (232183/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 65, 22, 74, 10, 2], ⟨17, true, (223/1600)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [10, 55, 72, 74, 84, 83, 11], ⟨36, true, (43199/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [11, 56, 73, 75, 61, 59], ⟨16, false, (118059/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [12, 57, 74, 76, 15, 36], ⟨346, true, (10451/62500)⟩⟩, ⟨.polynomial 25, [9, 84, 81], ⟨29, true, (331111/1000000)⟩⟩]
def state61 : List Endpoint := [⟨29, true, (331111/1000000)⟩, ⟨346, true, (10451/62500)⟩, ⟨16, false, (118059/200000)⟩, ⟨36, true, (43199/125000)⟩, ⟨17, true, (223/1600)⟩, ⟨37, true, (232183/1000000)⟩, ⟨67, true, (164867/1000000)⟩, ⟨16, true, (199629/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨29, true, (331111/1000000)⟩, ⟨346, true, (10451/62500)⟩, ⟨16, false, (118059/200000)⟩, ⟨36, true, (43199/125000)⟩, ⟨17, true, (223/1600)⟩, ⟨37, true, (232183/1000000)⟩, ⟨67, true, (164867/1000000)⟩, ⟨579, true, (63887/500000)⟩, ⟨347, true, (66117/200000)⟩, ⟨567, true, (115293/1000000)⟩, ⟨135, false, (646909/1000000)⟩, ⟨145, false, (120897/250000)⟩, ⟨13, true, (72431/200000)⟩, ⟨139, true, (29601/100000)⟩, ⟨49, true, (629187/1000000)⟩, ⟨45, true, (105113/200000)⟩, ⟨47, true, (317759/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 18, 20, 28, 56, 57, 58, 59, 60, 61, 63, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [16, 4, 32], ⟨14, true, (275067/500000)⟩⟩, ⟨.polynomial 26, [44, 5, 20], ⟨15, true, (45311/125000)⟩⟩, ⟨.polynomial 27, [45, 44, 9], ⟨59, true, (156887/500000)⟩⟩, ⟨.polynomial 0, [4, 40, 38], ⟨345, true, (5519/15625)⟩⟩, ⟨.polynomial 30, [12, 40, 36], ⟨134, true, (103317/200000)⟩⟩, ⟨.polynomial 31, [40, 36, 14], ⟨457, true, (301293/1000000)⟩⟩, ⟨.polynomial 52, [52, 20, 6, 51, 31], ⟨24, true, (90657/500000)⟩⟩, ⟨.polynomial 54, [0, 49, 7, 23, 30], ⟨27, true, (36361/250000)⟩⟩]
def state62 : List Endpoint := [⟨27, true, (36361/250000)⟩, ⟨24, true, (90657/500000)⟩, ⟨457, true, (301293/1000000)⟩, ⟨134, true, (103317/200000)⟩, ⟨345, true, (5519/15625)⟩, ⟨59, true, (156887/500000)⟩, ⟨15, true, (45311/125000)⟩, ⟨14, true, (275067/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 5, [4, 41, 3, 43, 19], ⟨346, true, (167273/1000000)⟩⟩, ⟨.polynomial 66, [4, 39, 47, 42, 30], ⟨148, true, (99693/500000)⟩⟩, ⟨.polynomial 48, [54, 44, 7, 6, 34], ⟨359, true, (232013/1000000)⟩⟩, ⟨.polynomial 67, [6, 40, 24, 29, 21], ⟨149, true, (48017/200000)⟩⟩, ⟨.polynomial 37, [27, 48, 6, 24, 55, 7, 22], ⟨47, true, (318491/1000000)⟩⟩, ⟨.polynomial 39, [7, 16, 56, 4, 0, 50, 37], ⟨367, true, (216377/1000000)⟩⟩, ⟨.polynomial 49, [58, 47, 12, 5, 26, 49, 24], ⟨46, true, (110969/500000)⟩⟩, ⟨.polynomial 50, [44, 23, 28, 9, 4, 47, 25], ⟨479, true, (218743/1000000)⟩⟩]
def state63 : List Endpoint := [⟨479, true, (218743/1000000)⟩, ⟨46, true, (110969/500000)⟩, ⟨367, true, (216377/1000000)⟩, ⟨47, true, (318491/1000000)⟩, ⟨149, true, (48017/200000)⟩, ⟨359, true, (232013/1000000)⟩, ⟨148, true, (99693/500000)⟩, ⟨346, true, (167273/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [61, 36, 15, 53, 28, 51, 33], ⟨56, true, (211323/1000000)⟩⟩, ⟨.polynomial 56, [9, 59, 56], ⟨29, true, (82861/250000)⟩⟩, ⟨.polynomial 43, [3, 1, 53], ⟨45, true, (526261/1000000)⟩⟩, ⟨.polynomial 15, [6, 23, 51], ⟨14, true, (275433/500000)⟩⟩, ⟨.polynomial 51, [7, 62, 4], ⟨49, true, (315117/500000)⟩⟩, ⟨.polynomial 17, [12, 58, 56], ⟨345, true, (353273/1000000)⟩⟩, ⟨.polynomial 21, [20], ⟨13, true, (45311/125000)⟩⟩, ⟨.polynomial 22, [18], ⟨145, false, (96683/200000)⟩⟩]
def state64 : List Endpoint := [⟨145, false, (96683/200000)⟩, ⟨13, true, (45311/125000)⟩, ⟨345, true, (353273/1000000)⟩, ⟨49, true, (315117/500000)⟩, ⟨14, true, (275433/500000)⟩, ⟨45, true, (526261/1000000)⟩, ⟨29, true, (82861/250000)⟩, ⟨56, true, (211323/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 23, [2], ⟨135, false, (646727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [49, 60, 8, 10, 2, 42, 0], ⟨136, false, (507911/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [28, 53, 32, 30, 23, 55, 54], ⟨579, true, (63891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [49, 62, 64, 18, 4, 7, 25], ⟨16, true, (49967/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [50, 63, 65, 19, 33, 15, 71], ⟨67, true, (41277/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 56, 15, 65, 6, 1], ⟨17, true, (27913/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [6, 50, 63, 65, 6], ⟨156, false, (59483/200000)⟩⟩]
def state65 : List Endpoint := [⟨156, false, (59483/200000)⟩, ⟨17, true, (27913/200000)⟩, ⟨67, true, (41277/250000)⟩, ⟨16, true, (49967/125000)⟩, ⟨579, true, (63891/500000)⟩, ⟨136, false, (507911/1000000)⟩, ⟨135, false, (646727/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-45311/125000),[])]
def factor1 : Polynomial := [((473739/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-315117/500000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-275433/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-156887/500000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((646727/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((63761/100000),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((646727/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-99693/500000),[])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((63761/100000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-49967/125000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((59483/200000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((698707/1000000),[]), (1,[3, 8])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-63891/500000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-27913/200000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-41277/250000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-318491/1000000),[])]
def factor22 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-82861/250000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((907/1000),[]), (1,[3, 6])]
def factor38 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-93/1000),[])]
namespace CoordinateRelation39
def terms : SignedPoly := [((-279/500),[]), (1,[(3,4,5)]), (1,[(3,5,1)]), (-1,[(3,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation39
def factor39 : Polynomial := [((221/500),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 5]), (-1,[2, 5]), (1,[2, 9]), (-1,[2, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor41 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-48017/200000),[])]
def factor42 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((507911/1000000),[])]
def factor43 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (45311/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((45311/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (526261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((526261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (315117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((315117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (275433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((275433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (156887/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((156887/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (353273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((353273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (63761/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((63761/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (646727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((646727/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (99693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((99693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (36239/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((36239/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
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
  · have he := hb (⟨16, true, (49967/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((49967/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (59483/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((59483/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (301293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((301293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (63891/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((63891/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (27913/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((27913/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (41277/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((41277/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (318491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((318491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (82861/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((82861/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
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
  · have hr := signed_clause hs CoordinateRelation39.terms (by
      have hSpread := p.quad_spread (i := 7) (j := 2) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 1) (b := 3)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 3) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 3) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (3,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (3,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (1,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (1,4,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.2.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨149, true, (48017/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((48017/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, false, (507911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,6)) ≤ (((507911/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((203377/1000000),(50461/200000)), ((328077/1000000),(395941/1000000)), ((153963/250000),(86813/125000)), ((523809/1000000),(576663/1000000)), ((309659/500000),(164197/250000)), ((754243/1000000),(155277/200000)), ((697609/1000000),(191219/250000)), ((670989/1000000),(363979/500000)), ((48713/200000),(69239/250000)), ((299957/500000),(39961/62500)), ((905313/1000000),1), ((110973/500000),(373739/1000000)), ((3764/15625),(139183/500000)), ((985979/1000000),1)]

def box0 : Box := [((31/251),(325629/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(392367/500000)), ((529671/1000000),(220/251)), ((674371/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(518507/1000000)), ((98863/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(462929/1000000)⟩, ⟨0,5,true,(537071/1000000)⟩, ⟨1,3,false,(392367/500000)⟩, ⟨2,0,false,(181033/500000)⟩, ⟨2,13,true,(98863/125000)⟩, ⟨3,0,false,(325629/1000000)⟩, ⟨3,5,true,(674371/1000000)⟩, ⟨4,12,false,(518507/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(325629/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(859353/1000000)), ((23343/55000),(311049/500000)), ((529671/1000000),(2813/4000)), ((674371/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((144441/200000),1), ((31/251),(500241/1000000)), ((135791/1000000),(518507/1000000)), ((98863/125000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(135791/1000000)⟩, ⟨6,2,false,(859353/1000000)⟩, ⟨6,10,true,(144441/200000)⟩, ⟨7,4,false,(32219/40000)⟩, ⟨8,3,false,(315797/500000)⟩, ⟨9,4,false,(2813/4000)⟩, ⟨10,11,false,(500241/1000000)⟩, ⟨11,3,false,(311049/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(325629/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(859353/1000000)), ((23343/55000),(311049/500000)), ((529671/1000000),(2813/4000)), ((674371/1000000),(52257/62500)), ((560949/1000000),(220/251)), ((56021/125000),(220/251)), ((195851/1000000),(134373/250000)), ((88279/250000),(387409/500000)), ((144441/200000),1), ((31/251),(500241/1000000)), ((135791/1000000),(417649/1000000)), ((86949/100000),1)]
def cutGroup2 : List Cut := [⟨12,5,false,(52257/62500)⟩, ⟨12,12,false,(417649/1000000)⟩, ⟨12,13,true,(86949/100000)⟩, ⟨13,6,true,(560949/1000000)⟩, ⟨14,7,true,(56021/125000)⟩, ⟨15,8,false,(134373/250000)⟩, ⟨16,9,false,(387409/500000)⟩, ⟨17,8,true,(195851/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(325629/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(859353/1000000)), ((23343/55000),(311049/500000)), ((529671/1000000),(2813/4000)), ((674371/1000000),(52257/62500)), ((622671/1000000),(220/251)), ((8567/15625),(220/251)), ((195851/1000000),(403469/1000000)), ((50093/100000),(350599/500000)), ((144441/200000),1), ((31/251),(500241/1000000)), ((135791/1000000),(417649/1000000)), ((86949/100000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(48053/125000)⟩, ⟨19,7,true,(64779/125000)⟩, ⟨20,9,false,(754771/1000000)⟩, ⟨21,9,true,(50093/100000)⟩, ⟨22,7,true,(8567/15625)⟩, ⟨23,8,false,(403469/1000000)⟩, ⟨24,6,true,(622671/1000000)⟩, ⟨25,9,false,(350599/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((7899/62500),(325629/1000000)), ((32759/250000),(50253/125000)), ((529671/1000000),(101549/125000)), ((23343/55000),(311049/500000)), ((529671/1000000),(2813/4000)), ((674371/1000000),(52257/62500)), ((622671/1000000),(220/251)), ((8567/15625),(220/251)), ((195851/1000000),(89351/250000)), ((50093/100000),(350599/500000)), ((144441/200000),1), ((7899/62500),(84873/200000)), ((135791/1000000),(417649/1000000)), ((86949/100000),1)]
def cutGroup4 : List Cut := [⟨26,8,false,(89351/250000)⟩, ⟨27,0,true,(7899/62500)⟩, ⟨27,1,false,(71719/125000)⟩, ⟨28,11,true,(7899/62500)⟩, ⟨29,2,false,(101549/125000)⟩, ⟨29,11,false,(84873/200000)⟩, ⟨30,1,true,(32759/250000)⟩, ⟨31,1,false,(50253/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((34123/250000),(142623/500000)), ((144909/500000),(50253/125000)), ((539429/1000000),(101549/125000)), ((85619/200000),(311049/500000)), ((539429/1000000),(2813/4000)), ((343679/500000),(52257/62500)), ((622671/1000000),(220/251)), ((8567/15625),(220/251)), ((195851/1000000),(89351/250000)), ((50093/100000),(350599/500000)), ((144441/200000),1), ((7899/62500),(84873/200000)), ((135791/1000000),(339879/1000000)), ((86949/100000),1)]
def cutGroup5 : List Cut := [⟨31,3,true,(85619/200000)⟩, ⟨32,4,true,(539429/1000000)⟩, ⟨33,2,true,(539429/1000000)⟩, ⟨34,0,true,(34123/250000)⟩, ⟨35,1,true,(144909/500000)⟩, ⟨3,0,false,(142623/500000)⟩, ⟨3,5,true,(343679/500000)⟩, ⟨4,12,false,(339879/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((34123/250000),(142623/500000)), ((144909/500000),(50253/125000)), ((539429/1000000),(197651/250000)), ((85619/200000),(615833/1000000)), ((539429/1000000),(173883/250000)), ((343679/500000),(803171/1000000)), ((622671/1000000),(220/251)), ((8567/15625),(220/251)), ((195851/1000000),(89351/250000)), ((50093/100000),(350599/500000)), ((820679/1000000),1), ((35593/200000),(16807/40000)), ((223043/1000000),(339879/1000000)), ((86949/100000),1)]
def cutGroup6 : List Cut := [⟨36,11,true,(35593/200000)⟩, ⟨5,12,true,(223043/1000000)⟩, ⟨6,2,false,(197651/250000)⟩, ⟨6,10,true,(820679/1000000)⟩, ⟨6,11,false,(16807/40000)⟩, ⟨9,4,false,(173883/250000)⟩, ⟨11,3,false,(615833/1000000)⟩, ⟨12,5,false,(803171/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((34123/250000),(142623/500000)), ((144909/500000),(50253/125000)), ((539429/1000000),(197651/250000)), ((85619/200000),(615833/1000000)), ((539429/1000000),(173883/250000)), ((343679/500000),(803171/1000000)), ((622671/1000000),(838897/1000000)), ((562863/1000000),(413521/500000)), ((209343/1000000),(89351/250000)), ((129007/250000),(350599/500000)), ((820679/1000000),1), ((35593/200000),(16807/40000)), ((223043/1000000),(339879/1000000)), ((460663/500000),1)]
def cutGroup7 : List Cut := [⟨12,13,true,(460663/500000)⟩, ⟨37,6,false,(838897/1000000)⟩, ⟨37,7,false,(83141/100000)⟩, ⟨38,7,false,(413521/500000)⟩, ⟨17,8,true,(209343/1000000)⟩, ⟨19,7,true,(560559/1000000)⟩, ⟨21,9,true,(129007/250000)⟩, ⟨22,7,true,(562863/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((46427/250000),(142623/500000)), ((144909/500000),(50253/125000)), ((153963/250000),(97973/125000)), ((85619/200000),(615833/1000000)), ((539429/1000000),(173883/250000)), ((343679/500000),(803171/1000000)), ((632429/1000000),(838897/1000000)), ((562863/1000000),(413521/500000)), ((209343/1000000),(69239/250000)), ((530103/1000000),(335477/500000)), ((820679/1000000),1), ((46427/250000),(16807/40000)), ((223043/1000000),(339879/1000000)), ((460663/500000),1)]
def cutGroup8 : List Cut := [⟨23,8,false,(69239/250000)⟩, ⟨24,6,true,(632429/1000000)⟩, ⟨25,9,false,(335477/500000)⟩, ⟨26,9,true,(530103/1000000)⟩, ⟨27,0,true,(46427/250000)⟩, ⟨27,2,true,(153963/250000)⟩, ⟨28,11,true,(46427/250000)⟩, ⟨29,2,false,(97973/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((203377/1000000),(142623/500000)), ((144909/500000),(395941/1000000)), ((153963/250000),(93387/125000)), ((523809/1000000),(615833/1000000)), ((9458/15625),(173883/250000)), ((343679/500000),(803171/1000000)), ((632429/1000000),(191219/250000)), ((562863/1000000),(413521/500000)), ((209343/1000000),(69239/250000)), ((530103/1000000),(335477/500000)), ((826461/1000000),1), ((46427/250000),(373739/1000000)), ((223043/1000000),(339879/1000000)), ((460663/500000),1)]
def cutGroup9 : List Cut := [⟨29,11,false,(373739/1000000)⟩, ⟨31,1,false,(395941/1000000)⟩, ⟨31,3,true,(523809/1000000)⟩, ⟨32,4,true,(9458/15625)⟩, ⟨39,6,false,(191219/250000)⟩, ⟨40,2,false,(93387/125000)⟩, ⟨40,10,true,(826461/1000000)⟩, ⟨34,0,true,(203377/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((203377/1000000),(50461/200000)), ((328077/1000000),(395941/1000000)), ((153963/250000),(93387/125000)), ((523809/1000000),(615833/1000000)), ((616923/1000000),(173883/250000)), ((754243/1000000),(803171/1000000)), ((632429/1000000),(191219/250000)), ((562863/1000000),(413521/500000)), ((209343/1000000),(69239/250000)), ((530103/1000000),(335477/500000)), ((826461/1000000),1), ((110973/500000),(373739/1000000)), ((3764/15625),(75413/250000)), ((460663/500000),1)]
def cutGroup10 : List Cut := [⟨35,1,true,(328077/1000000)⟩, ⟨0,5,true,(688573/1000000)⟩, ⟨3,0,false,(50461/200000)⟩, ⟨3,5,true,(754243/1000000)⟩, ⟨4,4,true,(616923/1000000)⟩, ⟨4,12,false,(75413/250000)⟩, ⟨36,11,true,(110973/500000)⟩, ⟨5,12,true,(3764/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((203377/1000000),(50461/200000)), ((328077/1000000),(395941/1000000)), ((153963/250000),(86813/125000)), ((523809/1000000),(576663/1000000)), ((309659/500000),(164197/250000)), ((754243/1000000),(803171/1000000)), ((632429/1000000),(191219/250000)), ((562863/1000000),(413521/500000)), ((209343/1000000),(69239/250000)), ((530103/1000000),(335477/500000)), ((905313/1000000),1), ((110973/500000),(373739/1000000)), ((3764/15625),(75413/250000)), ((924817/1000000),1)]
def cutGroup11 : List Cut := [⟨6,10,true,(905313/1000000)⟩, ⟨7,2,false,(86813/125000)⟩, ⟨7,4,false,(168699/250000)⟩, ⟨8,3,false,(293153/500000)⟩, ⟨9,4,false,(164197/250000)⟩, ⟨11,3,false,(576663/1000000)⟩, ⟨41,13,true,(924817/1000000)⟩, ⟨12,4,true,(309659/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((203377/1000000),(50461/200000)), ((328077/1000000),(395941/1000000)), ((153963/250000),(86813/125000)), ((523809/1000000),(576663/1000000)), ((309659/500000),(164197/250000)), ((754243/1000000),(155277/200000)), ((697609/1000000),(191219/250000)), ((562863/1000000),(363979/500000)), ((48713/200000),(69239/250000)), ((530103/1000000),(26591/40000)), ((905313/1000000),1), ((110973/500000),(373739/1000000)), ((3764/15625),(139183/500000)), ((985979/1000000),1)]
def cutGroup12 : List Cut := [⟨12,5,false,(155277/200000)⟩, ⟨12,12,false,(139183/500000)⟩, ⟨12,13,true,(985979/1000000)⟩, ⟨37,7,false,(190707/250000)⟩, ⟨13,6,true,(697609/1000000)⟩, ⟨42,7,false,(363979/500000)⟩, ⟨43,9,false,(26591/40000)⟩, ⟨17,8,true,(48713/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨44,9,true,(566061/1000000)⟩, ⟨19,7,true,(659887/1000000)⟩, ⟨20,9,false,(39961/62500)⟩, ⟨21,9,true,(299957/500000)⟩, ⟨22,7,true,(670989/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor23.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor23 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact coordinate_false p hbox hs hstate65


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmm
