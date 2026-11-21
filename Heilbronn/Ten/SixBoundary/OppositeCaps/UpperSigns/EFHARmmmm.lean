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

/-! The scalar contradiction of the EF/HA route Rmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmmmm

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

def facts : List SFact := [Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (5,7,0) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩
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
  have hf20 : SFact.Holds W (Bracket.fact (6,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,3)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,3) true
    change 0 < sarea (W 6) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (6,9,3) true) :: tb20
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
  exact ht24

def seeds : List Endpoint := [⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (279/1000)⟩, ⟨249, true, (34995012/196878125)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (27022359/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27022359/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (34995012/196878125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-34995012/196878125))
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
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (-1,[134, 456]), (1,[346, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,6⟩
def clause : Clause := [[(1,[345, 156]), (-1,[135, 456]), (-1,[356, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(1,[345, 567]), (-1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,6,9⟩
def clause : Clause := [[(-1,[135, 569]), (-1,[356, 159]), (1,[359, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (-1,[569, 134]), (1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (1,[45, 367]), (-1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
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
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (3,0,1,6,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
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
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 6 0 3 4 1
def clause : Clause := [[(-1,[34, 156]), (1,[134, 56]), (-1,[14, 356]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 6 3 4 1 9
def clause : Clause := [[(-1,[134, 569]), (-1,[149, 356]), (-1,[139, 456]), (1,[349, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (-1,[134, 79]), (1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (1,9,5,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,5,1,7,9⟩
def clause : Clause := [[(-1,[15, 79]), (1,[57, 19]), (-1,[59, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [[(1,[57, 179]), (-1,[17, 579]), (-1,[79, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 9 3 4 5 7
def clause : Clause := [[(-1,[345, 79]), (-1,[457, 39]), (1,[357, 49]), (-1,[347, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (-1,[137, 49]), (1,[347, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 5 0 1 7 9
def clause : Clause := [[(-1,[17, 359]), (-1,[179, 35]), (-1,[79, 135]), (1,[19, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 6 0 4 1 9
def clause : Clause := [[(-1,[14, 569]), (-1,[149, 56]), (-1,[19, 456]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,6,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.2
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,6,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 24, 21], ⟨346, false, (284329/1000000)⟩⟩, ⟨.polynomial 1, [1, 22, 19], ⟨156, false, (76673/200000)⟩⟩, ⟨.polynomial 2, [45, 37, 44, 41, 11], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [30, 21, 29, 24, 3], ⟨346, true, (115911/1000000)⟩⟩, ⟨.polynomial 4, [43, 25, 41, 28, 6], ⟨56, true, (159901/1000000)⟩⟩, ⟨.polynomial 5, [44, 25, 39, 32, 13], ⟨357, true, (10071/40000)⟩⟩, ⟨.polynomial 6, [31, 27, 30, 28, 8], ⟨156, true, (159901/1000000)⟩⟩, ⟨.polynomial 7, [31, 27, 1, 28, 9], ⟨567, true, (13119/125000)⟩⟩]
def state0 : List Endpoint := [⟨567, true, (13119/125000)⟩, ⟨156, true, (159901/1000000)⟩, ⟨357, true, (10071/40000)⟩, ⟨56, true, (159901/1000000)⟩, ⟨346, true, (115911/1000000)⟩, ⟨13, true, (54497/500000)⟩, ⟨156, false, (76673/200000)⟩, ⟨346, false, (284329/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [33, 21, 32, 22, 6], ⟨359, true, (37763/250000)⟩⟩, ⟨.polynomial 9, [45, 23, 41, 31, 14], ⟨149, true, (157257/1000000)⟩⟩, ⟨.polynomial 10, [39, 40, 0, 51, 38, 43, 13], ⟨47, true, (31539/250000)⟩⟩, ⟨.polynomial 11, [36, 41, 25, 49, 2, 44, 12], ⟨57, true, (26071/250000)⟩⟩, ⟨.polynomial 12, [36, 2, 25, 38, 3, 30, 12], ⟨369, true, (120699/1000000)⟩⟩, ⟨.polynomial 13, [53, 5, 40, 44, 52, 29, 21], ⟨367, true, (152023/1000000)⟩⟩, ⟨.polynomial 14, [53, 24, 39, 44, 11, 26, 19], ⟨379, true, (164631/1000000)⟩⟩, ⟨.polynomial 15, [4, 48, 32], ⟨14, true, (78039/250000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (78039/250000)⟩, ⟨379, true, (164631/1000000)⟩, ⟨367, true, (152023/1000000)⟩, ⟨369, true, (120699/1000000)⟩, ⟨57, true, (26071/250000)⟩, ⟨47, true, (31539/250000)⟩, ⟨149, true, (157257/1000000)⟩, ⟨359, true, (37763/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 49, 31], ⟨15, true, (72571/250000)⟩⟩, ⟨.polynomial 17, [13, 41, 38], ⟨345, true, (301911/1000000)⟩⟩, ⟨.polynomial 18, [41, 4, 29], ⟨136, true, (338023/1000000)⟩⟩, ⟨.polynomial 19, [42, 4, 29], ⟨139, true, (350631/1000000)⟩⟩, ⟨.polynomial 20, [41, 38, 13], ⟨145, true, (345901/1000000)⟩⟩, ⟨.polynomial 21, [61, 20], ⟨36, true, (25533/125000)⟩⟩, ⟨.polynomial 22, [5], ⟨13, true, (72571/250000)⟩⟩, ⟨.polynomial 23, [2], ⟨134, false, (654099/1000000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (654099/1000000)⟩, ⟨13, true, (72571/250000)⟩, ⟨36, true, (25533/125000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨139, true, (350631/1000000)⟩, ⟨136, true, (338023/1000000)⟩, ⟨345, true, (301911/1000000)⟩, ⟨15, true, (72571/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6], ⟨135, false, (698089/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, false⟩, [30, 40, 58, 13, 64, 2], ⟨37, true, (15063/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [31, 41, 59, 14, 66, 8, 52], ⟨347, true, (61783/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [31, 37, 57, 60, 66, 52, 18], ⟨357, true, (313539/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [32, 38, 58, 61, 6, 9, 15], ⟨367, true, (185263/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [33, 39, 59, 62, 24, 22, 42], ⟨567, true, (121711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [32, 51, 54, 26, 7, 14, 13], ⟨16, true, (18413/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [33, 52, 55, 27, 5, 20, 19], ⟨67, true, (13977/125000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (13977/125000)⟩, ⟨16, true, (18413/62500)⟩, ⟨567, true, (121711/1000000)⟩, ⟨367, true, (185263/1000000)⟩, ⟨357, true, (313539/1000000)⟩, ⟨347, true, (61783/200000)⟩, ⟨37, true, (15063/125000)⟩, ⟨135, false, (698089/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (13977/125000)⟩, ⟨16, true, (18413/62500)⟩, ⟨567, true, (121711/1000000)⟩, ⟨367, true, (185263/1000000)⟩, ⟨357, true, (313539/1000000)⟩, ⟨347, true, (61783/200000)⟩, ⟨135, false, (698089/1000000)⟩, ⟨134, false, (654099/1000000)⟩, ⟨13, true, (72571/250000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨139, true, (350631/1000000)⟩, ⟨345, true, (301911/1000000)⟩, ⟨57, true, (26071/250000)⟩, ⟨359, true, (37763/250000)⟩, ⟨346, true, (115911/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 20, 23, 28, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 48, 49, 50, 51, 53, 55, 56, 57, 62, 71, 72] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 3,1, false⟩, [17, 31, 33, 14, 7, 6], ⟨136, false, (110271/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [18, 32, 34, 15, 35, 10], ⟨156, true, (17313/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 30, 34, 7, 19, 17], ⟨457, false, (118583/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 31, 35, 8, 37, 12], ⟨157, true, (124489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [10, 0, 36, 8, 40, 12], ⟨37, true, (200941/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 29, 8, 37, 13, 6], ⟨17, true, (3083/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [5, 30, 9, 38, 12, 39], ⟨357, false, (223451/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [6, 31, 10, 39, 20, 33, 32], ⟨579, true, (102791/1000000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (102791/1000000)⟩, ⟨357, false, (223451/500000)⟩, ⟨17, true, (3083/31250)⟩, ⟨37, true, (200941/1000000)⟩, ⟨157, true, (124489/1000000)⟩, ⟨457, false, (118583/250000)⟩, ⟨156, true, (17313/100000)⟩, ⟨136, false, (110271/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [23, 6, 37, 39, 45, 44, 16], ⟨36, true, (324407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,5, false⟩, [6, 11, 36, 40, 31, 21], ⟨56, false, (49873/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,4, false⟩, [7, 12, 37, 41, 21, 15], ⟨346, true, (119761/1000000)⟩⟩, ⟨.polynomial 25, [23, 5, 7], ⟨15, true, (327429/1000000)⟩⟩, ⟨.polynomial 26, [6, 12, 36], ⟨16, true, (18967/62500)⟩⟩, ⟨.polynomial 0, [2, 46, 44], ⟨345, true, (305761/1000000)⟩⟩, ⟨.polynomial 27, [19, 46, 42], ⟨134, true, (98983/200000)⟩⟩, ⟨.polynomial 28, [19, 47, 11], ⟨135, true, (132757/250000)⟩⟩]
def state5 : List Endpoint := [⟨135, true, (132757/250000)⟩, ⟨134, true, (98983/200000)⟩, ⟨345, true, (305761/1000000)⟩, ⟨16, true, (18967/62500)⟩, ⟨15, true, (327429/1000000)⟩, ⟨346, true, (119761/1000000)⟩, ⟨56, false, (49873/125000)⟩, ⟨36, true, (324407/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 1, [47, 45, 14], ⟨145, true, (35913/100000)⟩⟩, ⟨.polynomial 29, [48, 44, 19], ⟨457, true, (307711/1000000)⟩⟩, ⟨.polynomial 3, [4, 47, 3, 49, 33], ⟨346, true, (65391/500000)⟩⟩, ⟨.polynomial 30, [55, 2, 7, 5, 25], ⟨45, true, (4159/10000)⟩⟩, ⟨.polynomial 4, [56, 51, 0, 53, 37], ⟨56, true, (186971/1000000)⟩⟩, ⟨.polynomial 5, [57, 3, 33, 7, 14], ⟨45, true, (436049/1000000)⟩⟩, ⟨.polynomial 31, [58, 48, 10, 35, 28], ⟨59, true, (35353/250000)⟩⟩, ⟨.polynomial 32, [59, 48, 0, 56, 13], ⟨359, true, (19553/125000)⟩⟩]
def state6 : List Endpoint := [⟨359, true, (19553/125000)⟩, ⟨59, true, (35353/250000)⟩, ⟨45, true, (436049/1000000)⟩, ⟨56, true, (186971/1000000)⟩, ⟨45, true, (4159/10000)⟩, ⟨346, true, (65391/500000)⟩, ⟨457, true, (307711/1000000)⟩, ⟨145, true, (35913/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [60, 16, 36, 0, 17], ⟨59, true, (158329/1000000)⟩⟩, ⟨.polynomial 6, [9, 56, 58, 8, 42], ⟨156, true, (88007/500000)⟩⟩, ⟨.polynomial 34, [34, 50, 13, 58, 25], ⟨17, true, (12519/125000)⟩⟩, ⟨.polynomial 35, [11, 55, 59, 10, 34], ⟨157, true, (63281/500000)⟩⟩, ⟨.polynomial 36, [13, 54, 38, 11, 34], ⟨149, true, (123157/500000)⟩⟩, ⟨.polynomial 11, [13, 64, 55, 24, 5, 2, 45], ⟨57, true, (121361/1000000)⟩⟩, ⟨.polynomial 37, [8, 62, 12, 38, 0, 15, 36], ⟨47, true, (68021/250000)⟩⟩, ⟨.polynomial 38, [23, 39, 66, 15, 6, 63, 47], ⟨57, true, (136157/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (136157/1000000)⟩, ⟨47, true, (68021/250000)⟩, ⟨57, true, (121361/1000000)⟩, ⟨149, true, (123157/500000)⟩, ⟨157, true, (63281/500000)⟩, ⟨17, true, (12519/125000)⟩, ⟨156, true, (88007/500000)⟩, ⟨59, true, (158329/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [14, 23, 0, 13, 1, 65, 54], ⟨367, true, (207151/1000000)⟩⟩, ⟨.polynomial 12, [66, 4, 58, 18, 9, 62, 48], ⟨369, true, (73311/500000)⟩⟩, ⟨.polynomial 40, [70, 61, 2, 15, 29, 65, 27], ⟨46, true, (38377/200000)⟩⟩, ⟨.polynomial 14, [71, 58, 19, 70, 43, 27, 54], ⟨379, true, (7787/40000)⟩⟩, ⟨.polynomial 41, [72, 4, 29], ⟨37, true, (109463/500000)⟩⟩, ⟨.polynomial 15, [6, 10, 65], ⟨14, true, (116309/250000)⟩⟩, ⟨.polynomial 16, [6, 11, 10], ⟨15, true, (362871/1000000)⟩⟩, ⟨.polynomial 17, [20, 72, 70], ⟨345, true, (158391/500000)⟩⟩]
def state8 : List Endpoint := [⟨345, true, (158391/500000)⟩, ⟨15, true, (362871/1000000)⟩, ⟨14, true, (116309/250000)⟩, ⟨37, true, (109463/500000)⟩, ⟨379, true, (7787/40000)⟩, ⟨46, true, (38377/200000)⟩, ⟨369, true, (73311/500000)⟩, ⟨367, true, (207151/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨345, true, (158391/500000)⟩, ⟨15, true, (362871/1000000)⟩, ⟨14, true, (116309/250000)⟩, ⟨37, true, (109463/500000)⟩, ⟨379, true, (7787/40000)⟩, ⟨46, true, (38377/200000)⟩, ⟨369, true, (73311/500000)⟩, ⟨367, true, (207151/1000000)⟩, ⟨57, true, (136157/1000000)⟩, ⟨47, true, (68021/250000)⟩, ⟨149, true, (123157/500000)⟩, ⟨157, true, (63281/500000)⟩, ⟨17, true, (12519/125000)⟩, ⟨156, true, (88007/500000)⟩, ⟨359, true, (19553/125000)⟩, ⟨56, true, (186971/1000000)⟩, ⟨346, true, (65391/500000)⟩, ⟨134, true, (98983/200000)⟩, ⟨36, true, (324407/1000000)⟩, ⟨357, true, (313539/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 19, 21, 25, 31, 44, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [19, 35, 11], ⟨135, true, (533101/1000000)⟩⟩, ⟨.polynomial 18, [36, 8, 28], ⟨136, true, (393151/1000000)⟩⟩, ⟨.polynomial 19, [37, 6, 28], ⟨139, true, (15227/40000)⟩⟩, ⟨.polynomial 20, [37, 35, 16], ⟨145, true, (181007/500000)⟩⟩, ⟨.polynomial 22, [5], ⟨13, true, (362871/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨134, false, (318993/500000)⟩⟩, ⟨.polynomial 23, [23], ⟨145, false, (101017/200000)⟩⟩, ⟨.polynomial 24, [7], ⟨135, false, (341609/500000)⟩⟩]
def state9 : List Endpoint := [⟨135, false, (341609/500000)⟩, ⟨145, false, (101017/200000)⟩, ⟨134, false, (318993/500000)⟩, ⟨13, true, (362871/1000000)⟩, ⟨145, true, (181007/500000)⟩, ⟨139, true, (15227/40000)⟩, ⟨136, true, (393151/1000000)⟩, ⟨135, true, (533101/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [7], ⟨345, false, (466899/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [34, 43, 24, 14, 4, 3, 1], ⟨136, false, (529967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 21, 22, 18, 49, 10, 27], ⟨347, true, (165887/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [32, 37, 48, 23, 49, 10, 25], ⟨357, true, (158671/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [33, 38, 49, 24, 30, 10, 18], ⟨367, true, (23767/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [34, 39, 50, 25, 28, 26, 41], ⟨567, true, (130977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [5, 48, 50, 30, 9, 16, 15], ⟨16, true, (19163/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [6, 49, 51, 31, 18, 24, 23], ⟨67, true, (89859/500000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (89859/500000)⟩, ⟨16, true, (19163/50000)⟩, ⟨567, true, (130977/1000000)⟩, ⟨367, true, (23767/100000)⟩, ⟨357, true, (158671/500000)⟩, ⟨347, true, (165887/500000)⟩, ⟨136, false, (529967/1000000)⟩, ⟨345, false, (466899/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [7, 50, 52, 32, 15, 12], ⟨156, true, (89147/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [8, 51, 53, 33, 14, 27, 46], ⟨169, true, (180839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 49, 53, 7, 9, 11], ⟨457, false, (106473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 50, 54, 8, 18, 15], ⟨157, true, (65241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [12, 0, 55, 8, 58, 15], ⟨37, true, (48129/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 48, 8, 56, 16, 6], ⟨17, true, (130933/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 49, 9, 57, 14, 58], ⟨357, false, (427113/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 50, 10, 58, 37, 52, 51], ⟨579, true, (104129/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (104129/1000000)⟩, ⟨357, false, (427113/1000000)⟩, ⟨17, true, (130933/1000000)⟩, ⟨37, true, (48129/200000)⟩, ⟨157, true, (65241/500000)⟩, ⟨457, false, (106473/250000)⟩, ⟨169, true, (180839/1000000)⟩, ⟨156, true, (89147/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [14, 51, 11, 59, 21, 6], ⟨179, true, (19707/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [18, 8, 57, 59, 64, 63, 20], ⟨36, true, (21441/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [19, 9, 58, 60, 26, 43], ⟨346, true, (29891/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [20, 10, 59, 61, 20], ⟨156, false, (63817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,5, false⟩, [9, 14, 58, 62, 53, 36], ⟨56, false, (14357/40000)⟩⟩, ⟨.polynomial 25, [37, 7, 9], ⟨15, true, (99393/250000)⟩⟩, ⟨.polynomial 26, [8, 14, 57], ⟨16, true, (403651/1000000)⟩⟩, ⟨.polynomial 0, [4, 67, 65], ⟨345, true, (67091/200000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (67091/200000)⟩, ⟨16, true, (403651/1000000)⟩, ⟨15, true, (99393/250000)⟩, ⟨56, false, (14357/40000)⟩, ⟨156, false, (63817/200000)⟩, ⟨346, true, (29891/200000)⟩, ⟨36, true, (21441/62500)⟩, ⟨179, true, (19707/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [21, 67, 63], ⟨134, true, (258887/500000)⟩⟩, ⟨.polynomial 28, [21, 68, 13], ⟨135, true, (67603/125000)⟩⟩, ⟨.polynomial 43, [69, 38, 9], ⟨139, true, (38621/100000)⟩⟩, ⟨.polynomial 1, [69, 67, 18], ⟨145, true, (182147/500000)⟩⟩, ⟨.polynomial 29, [70, 66, 22], ⟨457, true, (316977/1000000)⟩⟩, ⟨.polynomial 3, [5, 69, 4, 71, 30], ⟨346, true, (78551/500000)⟩⟩, ⟨.polynomial 5, [76, 1, 46, 6, 15], ⟨45, true, (500027/1000000)⟩⟩, ⟨.polynomial 31, [77, 68, 9, 53, 31], ⟨59, true, (163123/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (163123/1000000)⟩, ⟨45, true, (500027/1000000)⟩, ⟨346, true, (78551/500000)⟩, ⟨457, true, (316977/1000000)⟩, ⟨145, true, (182147/500000)⟩, ⟨139, true, (38621/100000)⟩, ⟨135, true, (67603/125000)⟩, ⟨134, true, (258887/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (163123/1000000)⟩, ⟨45, true, (500027/1000000)⟩, ⟨346, true, (78551/500000)⟩, ⟨457, true, (316977/1000000)⟩, ⟨145, true, (182147/500000)⟩, ⟨139, true, (38621/100000)⟩, ⟨135, true, (67603/125000)⟩, ⟨134, true, (258887/500000)⟩, ⟨16, true, (403651/1000000)⟩, ⟨56, false, (14357/40000)⟩, ⟨156, false, (63817/200000)⟩, ⟨36, true, (21441/62500)⟩, ⟨579, true, (104129/1000000)⟩, ⟨357, false, (427113/1000000)⟩, ⟨37, true, (48129/200000)⟩, ⟨169, true, (180839/1000000)⟩, ⟨357, true, (158671/500000)⟩, ⟨347, true, (165887/500000)⟩, ⟨136, false, (529967/1000000)⟩, ⟨345, false, (466899/1000000)⟩, ⟨135, false, (341609/500000)⟩, ⟨145, false, (101017/200000)⟩, ⟨134, false, (318993/500000)⟩, ⟨13, true, (362871/1000000)⟩, ⟨57, true, (136157/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 17, 19, 22, 28, 29, 30, 31, 32, 33, 34, 35, 48, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [41, 31, 0, 39, 9], ⟨359, true, (179507/1000000)⟩⟩, ⟨.polynomial 33, [42, 13, 25, 0, 14], ⟨59, true, (46589/250000)⟩⟩, ⟨.polynomial 6, [8, 39, 41, 6, 21], ⟨156, true, (180287/1000000)⟩⟩, ⟨.polynomial 8, [9, 34, 42, 35, 13], ⟨359, true, (184733/1000000)⟩⟩, ⟨.polynomial 34, [27, 34, 12, 42, 22], ⟨17, true, (134511/1000000)⟩⟩, ⟨.polynomial 35, [11, 39, 43, 9, 27], ⟨157, true, (6597/50000)⟩⟩, ⟨.polynomial 36, [13, 38, 11, 10, 26], ⟨149, true, (34551/125000)⟩⟩, ⟨.polynomial 44, [45, 22, 12, 37, 25], ⟨179, true, (99507/1000000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (99507/1000000)⟩, ⟨149, true, (34551/125000)⟩, ⟨157, true, (6597/50000)⟩, ⟨17, true, (134511/1000000)⟩, ⟨359, true, (184733/1000000)⟩, ⟨156, true, (180287/1000000)⟩, ⟨59, true, (46589/250000)⟩, ⟨359, true, (179507/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [14, 48, 40, 22, 4, 3, 33], ⟨57, true, (7067/50000)⟩⟩, ⟨.polynomial 37, [10, 47, 12, 32, 0, 16, 29], ⟨47, true, (34353/100000)⟩⟩, ⟨.polynomial 38, [22, 33, 50, 16, 8, 48, 35], ⟨57, true, (38193/250000)⟩⟩, ⟨.polynomial 39, [14, 22, 0, 13, 1, 50, 40], ⟨367, true, (238681/1000000)⟩⟩, ⟨.polynomial 45, [53, 46, 1, 19, 26, 16, 25], ⟨14, true, (252891/500000)⟩⟩, ⟨.polynomial 12, [52, 6, 44, 20, 9, 48, 34], ⟨369, true, (36049/200000)⟩⟩, ⟨.polynomial 40, [55, 47, 3, 16, 28, 51, 27], ⟨46, true, (111961/500000)⟩⟩, ⟨.polynomial 46, [47, 32, 20, 18, 11, 49, 35], ⟨479, true, (15593/62500)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (15593/62500)⟩, ⟨46, true, (111961/500000)⟩, ⟨369, true, (36049/200000)⟩, ⟨14, true, (252891/500000)⟩, ⟨367, true, (238681/1000000)⟩, ⟨57, true, (38193/250000)⟩, ⟨47, true, (34353/100000)⟩, ⟨57, true, (7067/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [58, 13, 3, 55, 39, 53, 38], ⟨56, true, (41313/200000)⟩⟩, ⟨.polynomial 48, [24, 48, 10, 56, 22, 54, 27], ⟨349, true, (68807/200000)⟩⟩, ⟨.polynomial 49, [46, 31, 60, 12, 25, 7, 21], ⟨13, false, (647319/1000000)⟩⟩, ⟨.polynomial 50, [61, 11, 26, 59, 42, 3, 47], ⟨379, true, (221563/1000000)⟩⟩, ⟨.polynomial 41, [61, 9, 33], ⟨37, true, (25533/100000)⟩⟩, ⟨.polynomial 51, [6, 4, 58], ⟨45, true, (523487/1000000)⟩⟩, ⟨.polynomial 15, [12, 17, 56], ⟨14, true, (571041/1000000)⟩⟩, ⟨.polynomial 16, [12, 18, 17], ⟨15, true, (419223/1000000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (419223/1000000)⟩, ⟨14, true, (571041/1000000)⟩, ⟨45, true, (523487/1000000)⟩, ⟨37, true, (25533/100000)⟩, ⟨379, true, (221563/1000000)⟩, ⟨13, false, (647319/1000000)⟩, ⟨349, true, (68807/200000)⟩, ⟨56, true, (41313/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [26, 63, 61], ⟨345, true, (171551/500000)⟩⟩, ⟨.polynomial 42, [41, 63, 19], ⟨135, true, (271141/500000)⟩⟩, ⟨.polynomial 18, [64, 14, 56], ⟨136, true, (424681/1000000)⟩⟩, ⟨.polynomial 19, [65, 7, 19], ⟨139, true, (41407/100000)⟩⟩, ⟨.polynomial 20, [65, 63, 25], ⟨145, true, (366287/1000000)⟩⟩, ⟨.polynomial 52, [1, 47], ⟨169, true, (4989/25000)⟩⟩, ⟨.polynomial 22, [6], ⟨13, true, (419223/1000000)⟩⟩, ⟨.polynomial 22, [12], ⟨15, false, (647319/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, false, (647319/1000000)⟩, ⟨13, true, (419223/1000000)⟩, ⟨169, true, (4989/25000)⟩, ⟨145, true, (366287/1000000)⟩, ⟨139, true, (41407/100000)⟩, ⟨136, true, (424681/1000000)⟩, ⟨135, true, (271141/500000)⟩, ⟨345, true, (171551/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [3], ⟨134, false, (633713/1000000)⟩⟩, ⟨.polynomial 23, [40], ⟨145, false, (241113/500000)⟩⟩, ⟨.polynomial 24, [9], ⟨135, false, (328449/500000)⟩⟩, ⟨.polynomial 24, [9], ⟨345, false, (228859/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [65, 73, 19, 21, 5, 3, 1], ⟨136, false, (100983/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [63, 29, 77, 32, 79, 44, 19], ⟨347, true, (88067/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [64, 30, 78, 33, 79, 12, 34], ⟨357, true, (6813/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [65, 31, 79, 34, 50, 12, 25], ⟨367, true, (67519/250000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (67519/250000)⟩, ⟨357, true, (6813/20000)⟩, ⟨347, true, (88067/250000)⟩, ⟨136, false, (100983/200000)⟩, ⟨345, false, (228859/500000)⟩, ⟨135, false, (328449/500000)⟩, ⟨145, false, (241113/500000)⟩, ⟨134, false, (633713/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨367, true, (67519/250000)⟩, ⟨357, true, (6813/20000)⟩, ⟨347, true, (88067/250000)⟩, ⟨136, false, (100983/200000)⟩, ⟨345, false, (228859/500000)⟩, ⟨135, false, (328449/500000)⟩, ⟨145, false, (241113/500000)⟩, ⟨134, false, (633713/1000000)⟩, ⟨15, false, (647319/1000000)⟩, ⟨13, true, (419223/1000000)⟩, ⟨169, true, (4989/25000)⟩, ⟨145, true, (366287/1000000)⟩, ⟨139, true, (41407/100000)⟩, ⟨135, true, (271141/500000)⟩, ⟨345, true, (171551/500000)⟩, ⟨15, true, (419223/1000000)⟩, ⟨14, true, (571041/1000000)⟩, ⟨45, true, (523487/1000000)⟩, ⟨37, true, (25533/100000)⟩, ⟨379, true, (221563/1000000)⟩, ⟨56, true, (41313/200000)⟩, ⟨57, true, (38193/250000)⟩, ⟨47, true, (34353/100000)⟩, ⟨179, true, (99507/1000000)⟩, ⟨17, true, (134511/1000000)⟩, ⟨359, true, (184733/1000000)⟩, ⟨156, true, (180287/1000000)⟩, ⟨59, true, (46589/250000)⟩, ⟨346, true, (78551/500000)⟩, ⟨134, true, (258887/500000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 29, 30, 32, 35, 36, 37, 38, 42, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [30, 23, 44, 24, 20, 26, 35], ⟨567, true, (137803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,4, true⟩, [5, 42, 44, 29, 47, 34], ⟨46, false, (352131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [6, 43, 45, 30, 47, 19], ⟨56, true, (106991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [7, 44, 46, 31, 12, 19, 18], ⟨16, true, (450069/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [8, 45, 47, 32, 22, 26, 25], ⟨67, true, (13273/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [9, 46, 48, 33, 18, 16], ⟨156, true, (46151/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 44, 48, 8, 10, 12], ⟨457, false, (407861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 45, 49, 9, 20, 18], ⟨157, true, (16667/125000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (16667/125000)⟩, ⟨457, false, (407861/1000000)⟩, ⟨156, true, (46151/250000)⟩, ⟨67, true, (13273/62500)⟩, ⟨16, true, (450069/1000000)⟩, ⟨56, true, (106991/500000)⟩, ⟨46, false, (352131/1000000)⟩, ⟨567, true, (137803/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [13, 0, 50, 9, 53, 17], ⟨37, true, (58477/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [12, 43, 9, 51, 55, 41, 7], ⟨47, false, (488357/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,5, true⟩, [13, 44, 10, 52, 55, 18, 7], ⟨57, false, (16993/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 45, 11, 53, 20, 7], ⟨17, true, (80057/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [15, 46, 12, 54, 17, 55], ⟨357, false, (198891/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 47, 13, 55, 26, 7], ⟨157, true, (33471/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 48, 14, 56, 39, 50, 49], ⟨579, true, (13737/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 49, 15, 57, 27, 25], ⟨179, true, (1766/15625)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (1766/15625)⟩, ⟨579, true, (13737/125000)⟩, ⟨157, true, (33471/250000)⟩, ⟨357, false, (198891/500000)⟩, ⟨17, true, (80057/500000)⟩, ⟨57, false, (16993/62500)⟩, ⟨47, false, (488357/1000000)⟩, ⟨37, true, (58477/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [22, 10, 55, 57, 30, 45], ⟨346, true, (20753/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [23, 11, 56, 58, 23], ⟨156, false, (148113/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,5, false⟩, [11, 17, 55, 59, 51, 39], ⟨56, false, (681/2000)⟩⟩, ⟨.polynomial 25, [40, 7, 5], ⟨15, true, (44677/100000)⟩⟩, ⟨.polynomial 26, [8, 15, 54], ⟨16, true, (232741/500000)⟩⟩, ⟨.polynomial 53, [51, 9, 65], ⟨179, false, (180293/1000000)⟩⟩, ⟨.polynomial 0, [5, 65, 63], ⟨345, true, (44003/125000)⟩⟩, ⟨.polynomial 27, [25, 65, 61], ⟨134, true, (134567/250000)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (134567/250000)⟩, ⟨345, true, (44003/125000)⟩, ⟨179, false, (180293/1000000)⟩, ⟨16, true, (232741/500000)⟩, ⟨15, true, (44677/100000)⟩, ⟨56, false, (681/2000)⟩, ⟨156, false, (148113/500000)⟩, ⟨346, true, (20753/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 28, [25, 66, 10], ⟨135, true, (283767/500000)⟩⟩, ⟨.polynomial 54, [67, 25, 59], ⟨136, true, (114019/250000)⟩⟩, ⟨.polynomial 43, [68, 45, 10], ⟨139, true, (427587/1000000)⟩⟩, ⟨.polynomial 1, [68, 66, 21], ⟨145, true, (92651/250000)⟩⟩, ⟨.polynomial 29, [69, 65, 27], ⟨457, true, (323803/1000000)⟩⟩, ⟨.polynomial 55, [9, 73, 56, 17, 59], ⟨57, true, (164713/1000000)⟩⟩, ⟨.polynomial 56, [75, 3, 39, 55, 35], ⟨39, true, (231333/500000)⟩⟩, ⟨.polynomial 5, [76, 2, 1, 8, 18], ⟨45, true, (576929/1000000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (576929/1000000)⟩, ⟨39, true, (231333/500000)⟩, ⟨57, true, (164713/1000000)⟩, ⟨457, true, (323803/1000000)⟩, ⟨145, true, (92651/250000)⟩, ⟨139, true, (427587/1000000)⟩, ⟨136, true, (114019/250000)⟩, ⟨135, true, (283767/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨45, true, (576929/1000000)⟩, ⟨39, true, (231333/500000)⟩, ⟨57, true, (164713/1000000)⟩, ⟨457, true, (323803/1000000)⟩, ⟨145, true, (92651/250000)⟩, ⟨139, true, (427587/1000000)⟩, ⟨136, true, (114019/250000)⟩, ⟨135, true, (283767/500000)⟩, ⟨134, true, (134567/250000)⟩, ⟨345, true, (44003/125000)⟩, ⟨179, false, (180293/1000000)⟩, ⟨16, true, (232741/500000)⟩, ⟨15, true, (44677/100000)⟩, ⟨56, false, (681/2000)⟩, ⟨156, false, (148113/500000)⟩, ⟨579, true, (13737/125000)⟩, ⟨357, false, (198891/500000)⟩, ⟨57, false, (16993/62500)⟩, ⟨47, false, (488357/1000000)⟩, ⟨37, true, (58477/200000)⟩, ⟨357, true, (6813/20000)⟩, ⟨347, true, (88067/250000)⟩, ⟨136, false, (100983/200000)⟩, ⟨345, false, (228859/500000)⟩, ⟨135, false, (328449/500000)⟩, ⟨134, false, (633713/1000000)⟩, ⟨13, true, (419223/1000000)⟩, ⟨169, true, (4989/25000)⟩, ⟨359, true, (184733/1000000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 21, 22, 23, 33, 34, 35, 36, 37, 39, 41, 42, 57, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [42, 34, 12, 28, 24], ⟨59, true, (50157/250000)⟩⟩, ⟨.polynomial 32, [43, 34, 0, 41, 14], ⟨359, true, (24933/125000)⟩⟩, ⟨.polynomial 33, [44, 17, 4, 0, 18], ⟨59, true, (114463/500000)⟩⟩, ⟨.polynomial 6, [10, 41, 43, 7, 26], ⟨156, true, (47653/250000)⟩⟩, ⟨.polynomial 8, [11, 37, 44, 38, 18], ⟨359, true, (103687/500000)⟩⟩, ⟨.polynomial 34, [31, 37, 16, 44, 27], ⟨17, true, (162953/1000000)⟩⟩, ⟨.polynomial 57, [13, 38, 45, 2, 28], ⟨157, true, (69821/500000)⟩⟩, ⟨.polynomial 44, [46, 34, 12, 39, 29], ⟨179, true, (115513/1000000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (115513/1000000)⟩, ⟨157, true, (69821/500000)⟩, ⟨17, true, (162953/1000000)⟩, ⟨359, true, (103687/500000)⟩, ⟨156, true, (47653/250000)⟩, ⟨59, true, (114463/500000)⟩, ⟨359, true, (24933/125000)⟩, ⟨59, true, (50157/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [48, 44, 14, 46, 22], ⟨346, true, (86191/500000)⟩⟩, ⟨.polynomial 59, [28, 24, 50, 29, 26], ⟨379, true, (234701/1000000)⟩⟩, ⟨.polynomial 60, [4, 25, 51, 3, 20], ⟨57, true, (171357/1000000)⟩⟩, ⟨.polynomial 61, [20, 52, 14, 12, 32, 8, 27], ⟨49, true, (330827/500000)⟩⟩, ⟨.polynomial 62, [20, 53, 47, 13, 51, 0, 41], ⟨347, true, (89189/250000)⟩⟩, ⟨.polynomial 63, [7, 8, 5, 55, 54, 20, 29], ⟨19, true, (371451/1000000)⟩⟩, ⟨.polynomial 37, [14, 53, 17, 40, 3, 22, 38], ⟨47, true, (6699/15625)⟩⟩, ⟨.polynomial 37, [15, 54, 18, 41, 4, 23, 33], ⟨135, true, (576701/1000000)⟩⟩]
def state24 : List Endpoint := [⟨135, true, (576701/1000000)⟩, ⟨47, true, (6699/15625)⟩, ⟨19, true, (371451/1000000)⟩, ⟨347, true, (89189/250000)⟩, ⟨49, true, (330827/500000)⟩, ⟨57, true, (171357/1000000)⟩, ⟨379, true, (234701/1000000)⟩, ⟨346, true, (86191/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [46, 40, 53, 42, 13, 24, 16], ⟨139, false, (674507/1000000)⟩⟩, ⟨.polynomial 38, [32, 43, 58, 1, 14, 56, 0], ⟨57, true, (179381/1000000)⟩⟩, ⟨.polynomial 65, [22, 8, 52, 5, 55, 57, 34], ⟨149, true, (40477/125000)⟩⟩, ⟨.polynomial 45, [61, 54, 1, 27, 38, 23, 35], ⟨14, true, (9984/15625)⟩⟩, ⟨.polynomial 47, [63, 16, 0, 60, 46, 58, 45], ⟨56, true, (3756/15625)⟩⟩, ⟨.polynomial 66, [1, 54, 2, 0, 7, 59, 51], ⟨156, true, (102349/500000)⟩⟩, ⟨.polynomial 49, [53, 38, 65, 15, 30, 4, 25], ⟨13, false, (252417/500000)⟩⟩, ⟨.polynomial 16, [5, 17, 16], ⟨15, true, (60247/125000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (60247/125000)⟩, ⟨13, false, (252417/500000)⟩, ⟨156, true, (102349/500000)⟩, ⟨56, true, (3756/15625)⟩, ⟨14, true, (9984/15625)⟩, ⟨149, true, (40477/125000)⟩, ⟨57, true, (179381/1000000)⟩, ⟨139, false, (674507/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨15, true, (60247/125000)⟩, ⟨13, false, (252417/500000)⟩, ⟨156, true, (102349/500000)⟩, ⟨57, true, (179381/1000000)⟩, ⟨47, true, (6699/15625)⟩, ⟨346, true, (86191/500000)⟩, ⟨17, true, (162953/1000000)⟩, ⟨14, false, (189/251)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 6, 9, 15, 18, 55, 59, 60, 62, 63, 64] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [5, 12, 10], ⟨345, true, (179191/500000)⟩⟩, ⟨.polynomial 20, [11, 10, 3], ⟨145, true, (195349/500000)⟩⟩, ⟨.polynomial 22, [2], ⟨13, true, (60247/125000)⟩⟩, ⟨.polynomial 22, [4], ⟨15, false, (252417/500000)⟩⟩, ⟨.polynomial 24, [3], ⟨135, false, (320809/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,1, false⟩, [12, 13, 11, 9, 5, 3], ⟨157, true, (72039/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [2, 0, 12, 9, 3, 1], ⟨137, false, (23241/250000)⟩⟩]
def state26 : List Endpoint := [⟨137, false, (23241/250000)⟩, ⟨157, true, (72039/500000)⟩, ⟨135, false, (320809/500000)⟩, ⟨15, false, (252417/500000)⟩, ⟨13, true, (60247/125000)⟩, ⟨145, true, (195349/500000)⟩, ⟨345, true, (179191/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hCFP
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  exact false_of_endpoints (index := areaIndex (3,1,7))
    (l := 18) (u := 0) (low := (93/1000)) (high := (23241/250000))
    hstate26 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmmmm
