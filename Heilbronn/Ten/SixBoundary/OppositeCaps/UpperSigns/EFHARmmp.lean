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

/-! The scalar contradiction of the EF/HA route Rmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmmp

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (9,0,6) true, Bracket.fact (9,2,6) true, Bracket.fact (5,0,6) true, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (5,7,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) false, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩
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
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,2,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (2,7,9) false
    exact h
  let tb9 := (Bracket.fact (2,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,3,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb10 := (Bracket.fact (3,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 0) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (0,4,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb12 := (Bracket.fact (3,6,5) false) :: tb11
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
  have hf14 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,8,5) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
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
  have hf19 : SFact.Holds W (Bracket.fact (5,7,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 5) (p.vertex_edge_nonneg 0 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,0)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,7,0)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,7,0) true
    change 0 < sarea (W 5) (W 7) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (5,7,0) true) :: tb19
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
  have hf22 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (5,0,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb24 := (Bracket.fact (9,2,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (9,0,6) true) := by
    apply Bracket.fact_intro (9,0,6) true
    change 0 < sarea (W 9) (W 0) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 0 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,0,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,0,6) false) :: tb24
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,0,6) false hp,ht24⟩
    have hl := p.domain.triangle_checked (t := (0,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 1 9 false
          [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb25 := (Bracket.fact (9,0,6) true) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  have hf25 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht25 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht25 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht25 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht25 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht25 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb26 := (Bracket.fact (9,3,6) true) :: tb25
  have ht26 : AllHold (SFact.Holds W) tb26 :=
    List.forall_mem_cons.mpr ⟨hf25,ht25⟩
  exact ht26

def seeds : List Endpoint := [⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (158379614699/759275000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (158379614699/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-158379614699/759275000000))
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(1,[25, 156]), (-1,[15, 256]), (-1,[56, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (1,[126, 157]), (-1,[127, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(1,[26, 156]), (-1,[56, 126]), (-1,[16, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(-1,[125, 79]), (-1,[159, 27]), (1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 3 1 6 7
def clause : Clause := [[(-1,[136, 79]), (-1,[167, 39]), (1,[367, 19]), (-1,[137, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (-1,[256, 14]), (-1,[56, 124]), (1,[26, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 3 5 6
def clause : Clause := [[(-1,[35, 146]), (-1,[356, 14]), (-1,[56, 134]), (1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 1 2 3 6 9
def clause : Clause := [[(-1,[236, 159]), (-1,[369, 125]), (1,[269, 135]), (-1,[239, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (-1,[125, 79]), (1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (-1,[56, 123]), (1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (9,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,6,7,9⟩
def clause : Clause := [[(1,[16, 179]), (-1,[17, 169]), (-1,[19, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [[(1,[235]), (1,[125]), (-1,[123]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (0,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,2,5,1,7⟩
def clause : Clause := [[(-1,[25, 17]), (-1,[12, 57]), (1,[27, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (-1,[36, 19]), (1,[39, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,3,6,9⟩
def clause : Clause := [[(-1,[13, 169]), (1,[16, 139]), (-1,[19, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.2
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 36, 18], ⟨126, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [2, 23, 21], ⟨156, false, (76673/200000)⟩⟩, ⟨.polynomial 2, [59, 39, 57, 44, 13], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [0, 29, 43, 30, 6], ⟨235, true, (21567/200000)⟩⟩, ⟨.polynomial 4, [53, 40, 52, 41, 15], ⟨156, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [1, 0, 41, 32, 12], ⟨356, true, (46873/500000)⟩⟩, ⟨.polynomial 6, [61, 33, 55, 3, 13], ⟨13, true, (28039/250000)⟩⟩, ⟨.polynomial 7, [62, 24, 52, 44, 16], ⟨129, true, (153241/500000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (153241/500000)⟩, ⟨13, true, (28039/250000)⟩, ⟨356, true, (46873/500000)⟩, ⟨156, true, (131143/1000000)⟩, ⟨235, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨156, false, (76673/200000)⟩, ⟨126, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [45, 21, 40, 3, 7], ⟨157, true, (117457/1000000)⟩⟩, ⟨.polynomial 9, [57, 42, 56, 45, 7], ⟨26, true, (33841/250000)⟩⟩, ⟨.polynomial 10, [27, 67, 2, 62, 44, 3, 17], ⟨39, true, (60249/250000)⟩⟩, ⟨.polynomial 11, [28, 1, 3, 59, 45, 58, 18], ⟨69, true, (141699/1000000)⟩⟩, ⟨.polynomial 12, [49, 56, 29, 66, 46, 58, 18], ⟨57, true, (172239/1000000)⟩⟩, ⟨.polynomial 13, [38, 57, 26, 2, 37, 1, 21], ⟨367, true, (70993/500000)⟩⟩, ⟨.polynomial 14, [70, 34, 50, 64, 62, 52, 15], ⟨26, true, (163957/1000000)⟩⟩, ⟨.polynomial 15, [67, 35, 9, 65, 63, 45, 16], ⟨36, true, (202793/1000000)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (202793/1000000)⟩, ⟨26, true, (163957/1000000)⟩, ⟨367, true, (70993/500000)⟩, ⟨57, true, (172239/1000000)⟩, ⟨69, true, (141699/1000000)⟩, ⟨39, true, (60249/250000)⟩, ⟨26, true, (33841/250000)⟩, ⟨157, true, (117457/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 35, 32, 54, 51, 36, 17], ⟨267, true, (16697/125000)⟩⟩, ⟨.polynomial 17, [58, 34, 40, 54, 56, 12, 22], ⟨269, true, (97419/1000000)⟩⟩, ⟨.polynomial 18, [74, 30, 55, 62, 73, 32, 27], ⟨279, true, (150211/1000000)⟩⟩, ⟨.polynomial 19, [71, 31, 46, 63, 12, 33, 28], ⟨379, true, (188233/1000000)⟩⟩, ⟨.polynomial 20, [5, 68, 56], ⟨25, true, (349957/1000000)⟩⟩, ⟨.polynomial 21, [8, 67, 12], ⟨15, true, (47837/125000)⟩⟩, ⟨.polynomial 22, [58, 4, 37], ⟨259, true, (283419/1000000)⟩⟩, ⟨.polynomial 23, [55, 6, 36], ⟨126, true, (39947/125000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (39947/125000)⟩, ⟨259, true, (283419/1000000)⟩, ⟨15, true, (47837/125000)⟩, ⟨25, true, (349957/1000000)⟩, ⟨379, true, (188233/1000000)⟩, ⟨279, true, (150211/1000000)⟩, ⟨269, true, (97419/1000000)⟩, ⟨267, true, (16697/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 5, 36], ⟨129, true, (336211/1000000)⟩⟩, ⟨.polynomial 25, [19, 48, 40], ⟨359, true, (139873/500000)⟩⟩, ⟨.polynomial 26, [50, 12, 39], ⟨136, true, (163993/500000)⟩⟩, ⟨.polynomial 27, [51, 7, 39], ⟨139, true, (374233/1000000)⟩⟩, ⟨.polynomial 28, [50, 48, 23], ⟨145, true, (317143/1000000)⟩⟩, ⟨.polynomial 29, [7], ⟨13, true, (47837/125000)⟩⟩, ⟨.polynomial 30, [1], ⟨134, false, (682857/1000000)⟩⟩, ⟨.polynomial 31, [], ⟨459, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (47837/125000)⟩, ⟨145, true, (317143/1000000)⟩, ⟨139, true, (374233/1000000)⟩, ⟨136, true, (163993/500000)⟩, ⟨359, true, (139873/500000)⟩, ⟨129, true, (336211/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨134, false, (682857/1000000)⟩, ⟨13, true, (47837/125000)⟩, ⟨145, true, (317143/1000000)⟩, ⟨139, true, (374233/1000000)⟩, ⟨136, true, (163993/500000)⟩, ⟨359, true, (139873/500000)⟩, ⟨129, true, (336211/1000000)⟩, ⟨126, true, (39947/125000)⟩, ⟨259, true, (283419/1000000)⟩, ⟨15, true, (47837/125000)⟩, ⟨25, true, (349957/1000000)⟩, ⟨36, true, (202793/1000000)⟩, ⟨26, true, (163957/1000000)⟩, ⟨57, true, (172239/1000000)⟩, ⟨235, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (158379614699/759275000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 19, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 68, 69, 70, 72, 75, 76, 77, 78, 80, 83, 84, 85, 87, 89] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [28, 45, 53, 14, 3, 17, 22], ⟨136, false, (114869/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [29, 46, 54, 15, 12, 47], ⟨156, true, (145119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [30, 47, 55, 16, 53, 10, 34], ⟨169, true, (3017/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [28, 32, 53, 55, 15, 49, 13], ⟨257, true, (192899/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [29, 33, 54, 56, 60, 47, 45], ⟨347, true, (272181/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [30, 34, 55, 57, 60, 45, 12], ⟨357, true, (84453/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [31, 35, 56, 58, 19, 12, 43], ⟨367, true, (83491/500000)⟩⟩]
def state4 : List Endpoint := [⟨367, true, (83491/500000)⟩, ⟨357, true, (84453/200000)⟩, ⟨347, true, (272181/1000000)⟩, ⟨257, true, (192899/500000)⟩, ⟨169, true, (3017/20000)⟩, ⟨156, true, (145119/1000000)⟩, ⟨136, false, (114869/200000)⟩, ⟨12, false, (249/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [32, 36, 57, 59, 60, 5, 38], ⟨567, true, (104183/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [32, 6, 17, 53, 24, 48], ⟨356, true, (95541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 42, 47, 4, 49, 13], ⟨157, true, (13771/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [32, 8, 16, 1, 68, 22, 67], ⟨26, true, (189153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [33, 1, 49, 5, 69, 23, 68], ⟨27, true, (15033/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [34, 2, 50, 6, 67, 15], ⟨37, true, (24057/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [34, 44, 50, 4, 16, 24, 64], ⟨16, true, (152307/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,7, true⟩, [35, 45, 51, 5, 1, 29, 64], ⟨67, true, (30253/250000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (30253/250000)⟩, ⟨16, true, (152307/500000)⟩, ⟨37, true, (24057/100000)⟩, ⟨27, true, (15033/125000)⟩, ⟨26, true, (189153/1000000)⟩, ⟨157, true, (13771/100000)⟩, ⟨356, true, (95541/1000000)⟩, ⟨567, true, (104183/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 45, 8, 53, 18, 1], ⟨17, true, (111291/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 46, 9, 54, 23, 48, 47], ⟨579, true, (61619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [36, 15, 51, 53, 73, 72, 20], ⟨36, true, (339501/1000000)⟩⟩, ⟨.polynomial 33, [10, 48], ⟨125, true, (704033/1000000)⟩⟩, ⟨.polynomial 34, [11, 49], ⟨135, true, (704033/1000000)⟩⟩, ⟨.polynomial 35, [9, 73, 65], ⟨25, true, (375153/1000000)⟩⟩, ⟨.polynomial 36, [36, 5, 11], ⟨15, true, (10531/25000)⟩⟩, ⟨.polynomial 37, [6, 7, 52], ⟨16, true, (325303/1000000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (325303/1000000)⟩, ⟨15, true, (10531/25000)⟩, ⟨25, true, (375153/1000000)⟩, ⟨135, true, (704033/1000000)⟩, ⟨125, true, (704033/1000000)⟩, ⟨36, true, (339501/1000000)⟩, ⟨579, true, (61619/500000)⟩, ⟨17, true, (111291/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [18, 61, 56], ⟨134, true, (458181/1000000)⟩⟩, ⟨.polynomial 39, [15, 61, 55], ⟨359, true, (281541/1000000)⟩⟩, ⟨.polynomial 40, [63, 18, 55], ⟨136, true, (176491/500000)⟩⟩, ⟨.polynomial 1, [62, 60, 24], ⟨145, true, (331119/1000000)⟩⟩, ⟨.polynomial 41, [85, 7, 30, 43, 54], ⟨123, true, (15223/125000)⟩⟩, ⟨.polynomial 42, [31, 67, 82, 8, 55], ⟨138, true, (57653/500000)⟩⟩, ⟨.polynomial 43, [78, 9, 1, 73, 31], ⟨235, true, (11791/100000)⟩⟩, ⟨.polynomial 44, [74, 1, 72, 10, 32], ⟨358, true, (116739/1000000)⟩⟩]
def state7 : List Endpoint := [⟨358, true, (116739/1000000)⟩, ⟨235, true, (11791/100000)⟩, ⟨138, true, (57653/500000)⟩, ⟨123, true, (15223/125000)⟩, ⟨145, true, (331119/1000000)⟩, ⟨136, true, (176491/500000)⟩, ⟨359, true, (281541/1000000)⟩, ⟨134, true, (458181/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [9, 76, 84, 12, 59], ⟨156, true, (151667/1000000)⟩⟩, ⟨.polynomial 45, [87, 64, 10, 7, 54], ⟨59, true, (47877/250000)⟩⟩, ⟨.polynomial 5, [3, 1, 78, 13, 57], ⟨356, true, (19863/200000)⟩⟩, ⟨.polynomial 46, [14, 69, 3, 7, 52], ⟨345, true, (31247/250000)⟩⟩, ⟨.polynomial 47, [38, 65, 12, 73, 34], ⟨17, true, (114641/1000000)⟩⟩, ⟨.polynomial 48, [8, 26, 17, 74, 58], ⟨127, true, (18767/200000)⟩⟩, ⟨.polynomial 49, [17, 70, 75, 10, 39], ⟨157, true, (140979/1000000)⟩⟩, ⟨.polynomial 10, [70, 96, 46, 93, 48, 41, 62], ⟨39, true, (351701/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (351701/1000000)⟩, ⟨157, true, (140979/1000000)⟩, ⟨127, true, (18767/200000)⟩, ⟨17, true, (114641/1000000)⟩, ⟨345, true, (31247/250000)⟩, ⟨356, true, (19863/200000)⟩, ⟨59, true, (47877/250000)⟩, ⟨156, true, (151667/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨39, true, (351701/1000000)⟩, ⟨157, true, (140979/1000000)⟩, ⟨127, true, (18767/200000)⟩, ⟨17, true, (114641/1000000)⟩, ⟨345, true, (31247/250000)⟩, ⟨356, true, (19863/200000)⟩, ⟨59, true, (47877/250000)⟩, ⟨156, true, (151667/1000000)⟩, ⟨358, true, (116739/1000000)⟩, ⟨235, true, (11791/100000)⟩, ⟨138, true, (57653/500000)⟩, ⟨123, true, (15223/125000)⟩, ⟨136, true, (176491/500000)⟩, ⟨359, true, (281541/1000000)⟩, ⟨134, true, (458181/1000000)⟩, ⟨16, true, (325303/1000000)⟩, ⟨15, true, (10531/25000)⟩, ⟨25, true, (375153/1000000)⟩, ⟨135, true, (704033/1000000)⟩, ⟨125, true, (704033/1000000)⟩, ⟨36, true, (339501/1000000)⟩, ⟨579, true, (61619/500000)⟩, ⟨27, true, (15033/125000)⟩, ⟨567, true, (104183/1000000)⟩, ⟨257, true, (192899/500000)⟩, ⟨169, true, (3017/20000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨13, true, (47837/125000)⟩, ⟨139, true, (374233/1000000)⟩, ⟨259, true, (283419/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 31, 35, 36, 39, 40, 42, 44, 49, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 81, 84, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [43, 20, 29, 56, 13, 15, 34], ⟨69, true, (180221/1000000)⟩⟩, ⟨.polynomial 12, [20, 56, 44, 23, 31, 4, 36], ⟨57, true, (47409/250000)⟩⟩, ⟨.polynomial 13, [14, 57, 43, 2, 51, 1, 39], ⟨367, true, (94941/500000)⟩⟩, ⟨.polynomial 51, [20, 15, 54, 31, 59, 14, 37], ⟨26, true, (204609/1000000)⟩⟩, ⟨.polynomial 52, [60, 53, 27, 32, 2, 16, 38], ⟨67, true, (65863/500000)⟩⟩, ⟨.polynomial 16, [56, 49, 28, 57, 29, 50, 37], ⟨267, true, (4993/31250)⟩⟩, ⟨.polynomial 53, [15, 31, 25, 54, 17, 48, 40], ⟨269, true, (21583/200000)⟩⟩, ⟨.polynomial 18, [24, 47, 26, 62, 67, 28, 45], ⟨279, true, (33887/200000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (33887/200000)⟩, ⟨269, true, (21583/200000)⟩, ⟨267, true, (4993/31250)⟩, ⟨67, true, (65863/500000)⟩, ⟨26, true, (204609/1000000)⟩, ⟨367, true, (94941/500000)⟩, ⟨57, true, (47409/250000)⟩, ⟨69, true, (180221/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [66, 48, 26, 63, 36, 29, 46], ⟨379, true, (122651/500000)⟩⟩, ⟨.polynomial 54, [70, 35, 37], ⟨123, true, (28337/125000)⟩⟩, ⟨.polynomial 55, [36, 26, 46], ⟨25, false, (66709/100000)⟩⟩, ⟨.polynomial 20, [7, 67, 62], ⟨25, true, (390609/1000000)⟩⟩, ⟨.polynomial 56, [32, 68, 17], ⟨35, true, (66477/125000)⟩⟩, ⟨.polynomial 21, [11, 16, 14], ⟨15, true, (55657/125000)⟩⟩, ⟨.polynomial 57, [17, 9, 55], ⟨16, true, (339367/1000000)⟩⟩, ⟨.polynomial 58, [18, 70, 55], ⟨19, true, (300641/1000000)⟩⟩]
def state10 : List Endpoint := [⟨19, true, (300641/1000000)⟩, ⟨16, true, (339367/1000000)⟩, ⟨15, true, (55657/125000)⟩, ⟨35, true, (66477/125000)⟩, ⟨25, true, (390609/1000000)⟩, ⟨25, false, (66709/100000)⟩, ⟨123, true, (28337/125000)⟩, ⟨379, true, (122651/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [67, 9, 58], ⟨259, true, (58783/200000)⟩⟩, ⟨.polynomial 23, [19, 11, 58], ⟨126, true, (346611/1000000)⟩⟩, ⟨.polynomial 24, [20, 10, 58], ⟨129, true, (35627/100000)⟩⟩, ⟨.polynomial 25, [24, 67, 61], ⟨359, true, (57063/200000)⟩⟩, ⟨.polynomial 26, [69, 17, 61], ⟨136, true, (187941/500000)⟩⟩, ⟨.polynomial 27, [70, 12, 61], ⟨139, true, (215651/500000)⟩⟩, ⟨.polynomial 28, [69, 67, 29], ⟨145, true, (337667/1000000)⟩⟩, ⟨.polynomial 59, [3, 50], ⟨349, true, (53967/250000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (53967/250000)⟩, ⟨145, true, (337667/1000000)⟩, ⟨139, true, (215651/500000)⟩, ⟨136, true, (187941/500000)⟩, ⟨359, true, (57063/200000)⟩, ⟨129, true, (35627/100000)⟩, ⟨126, true, (346611/1000000)⟩, ⟨259, true, (58783/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [10], ⟨13, true, (55657/125000)⟩⟩, ⟨.polynomial 30, [2], ⟨134, false, (662333/1000000)⟩⟩, ⟨.polynomial 30, [40], ⟨145, false, (541819/1000000)⟩⟩, ⟨.polynomial 60, [31], ⟨135, false, (218753/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,3, true⟩, [17, 79, 84, 24, 89, 67], ⟨36, false, (619143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [18, 80, 85, 25, 4, 19, 1], ⟨136, false, (537361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [19, 81, 86, 26, 16, 49], ⟨156, true, (5007/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [20, 82, 87, 27, 15, 12, 74], ⟨169, true, (3173/20000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (3173/20000)⟩, ⟨156, true, (5007/31250)⟩, ⟨136, false, (537361/1000000)⟩, ⟨36, false, (619143/1000000)⟩, ⟨135, false, (218753/250000)⟩, ⟨145, false, (541819/1000000)⟩, ⟨134, false, (662333/1000000)⟩, ⟨13, true, (55657/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [71, 37, 88, 52, 87, 23, 53], ⟨679, true, (15109/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [70, 73, 88, 36, 29, 15, 26], ⟨267, true, (89941/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [71, 74, 89, 37, 93, 48, 10], ⟨347, true, (70561/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [72, 75, 90, 38, 22, 53, 15], ⟨357, true, (428057/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [73, 76, 91, 39, 56, 15, 84], ⟨367, true, (103297/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [74, 77, 92, 40, 93, 6, 79], ⟨567, true, (3357/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,1, false⟩, [74, 7, 20, 89, 64, 76], ⟨16, false, (101681/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [75, 8, 21, 90, 48, 57], ⟨356, true, (100517/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (100517/1000000)⟩, ⟨16, false, (101681/200000)⟩, ⟨567, true, (3357/31250)⟩, ⟨367, true, (103297/500000)⟩, ⟨357, true, (428057/1000000)⟩, ⟨347, true, (70561/250000)⟩, ⟨267, true, (89941/500000)⟩, ⟨679, true, (15109/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨356, true, (100517/1000000)⟩, ⟨16, false, (101681/200000)⟩, ⟨567, true, (3357/31250)⟩, ⟨367, true, (103297/500000)⟩, ⟨357, true, (428057/1000000)⟩, ⟨347, true, (70561/250000)⟩, ⟨267, true, (89941/500000)⟩, ⟨679, true, (15109/125000)⟩, ⟨169, true, (3173/20000)⟩, ⟨156, true, (5007/31250)⟩, ⟨136, false, (537361/1000000)⟩, ⟨36, false, (619143/1000000)⟩, ⟨135, false, (218753/250000)⟩, ⟨145, false, (541819/1000000)⟩, ⟨134, false, (662333/1000000)⟩, ⟨13, true, (55657/125000)⟩, ⟨145, true, (337667/1000000)⟩, ⟨139, true, (215651/500000)⟩, ⟨136, true, (187941/500000)⟩, ⟨359, true, (57063/200000)⟩, ⟨126, true, (346611/1000000)⟩, ⟨259, true, (58783/200000)⟩, ⟨16, true, (339367/1000000)⟩, ⟨35, true, (66477/125000)⟩, ⟨25, true, (390609/1000000)⟩, ⟨25, false, (66709/100000)⟩, ⟨123, true, (28337/125000)⟩, ⟨379, true, (122651/500000)⟩, ⟨67, true, (65863/500000)⟩, ⟨57, true, (47409/250000)⟩, ⟨345, true, (31247/250000)⟩, ⟨59, true, (47877/250000)⟩, ⟨358, true, (116739/1000000)⟩, ⟨138, true, (57653/500000)⟩, ⟨135, true, (704033/1000000)⟩, ⟨125, true, (704033/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 31, 35, 38, 44, 46, 48, 50, 58, 59, 66, 71, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [40, 9, 20, 54, 55, 32, 33], ⟨368, true, (52637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 48, 53, 6, 35, 17], ⟨157, true, (146267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 11, 20, 2, 64, 26, 63], ⟨26, true, (55211/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 1, 55, 7, 65, 27, 64], ⟨27, true, (124631/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [16, 2, 56, 8, 30, 39], ⟨127, true, (56361/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 49, 8, 57, 20, 27], ⟨17, true, (135793/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 50, 9, 58, 40, 15], ⟨157, true, (5983/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 51, 10, 59, 26, 53, 52], ⟨579, true, (126283/1000000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (126283/1000000)⟩, ⟨157, true, (5983/40000)⟩, ⟨17, true, (135793/1000000)⟩, ⟨127, true, (56361/500000)⟩, ⟨27, true, (124631/1000000)⟩, ⟨26, true, (55211/250000)⟩, ⟨157, true, (146267/1000000)⟩, ⟨368, true, (52637/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 52, 11, 60, 25, 16], ⟨179, true, (102101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [22, 18, 57, 59, 69, 32, 24], ⟨36, true, (176743/500000)⟩⟩, ⟨.polynomial 33, [12, 54], ⟨125, true, (353637/500000)⟩⟩, ⟨.polynomial 34, [13, 55], ⟨135, true, (353637/500000)⟩⟩, ⟨.polynomial 35, [9, 70, 66], ⟨25, true, (101711/250000)⟩⟩, ⟨.polynomial 61, [3, 71, 13], ⟨35, true, (547003/1000000)⟩⟩, ⟨.polynomial 36, [43, 8, 7], ⟨15, true, (118751/250000)⟩⟩, ⟨.polynomial 37, [9, 43, 59], ⟨16, true, (360519/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (360519/1000000)⟩, ⟨15, true, (118751/250000)⟩, ⟨35, true, (547003/1000000)⟩, ⟨25, true, (101711/250000)⟩, ⟨135, true, (353637/500000)⟩, ⟨125, true, (353637/500000)⟩, ⟨36, true, (176743/500000)⟩, ⟨179, true, (102101/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 62, [10, 73, 7], ⟨19, true, (165447/500000)⟩⟩, ⟨.polynomial 63, [12, 23, 61], ⟨126, true, (96401/250000)⟩⟩, ⟨.polynomial 38, [23, 70, 65], ⟨134, true, (117061/250000)⟩⟩, ⟨.polynomial 39, [19, 70, 64], ⟨359, true, (286517/1000000)⟩⟩, ⟨.polynomial 40, [72, 23, 64], ⟨136, true, (196297/500000)⟩⟩, ⟨.polynomial 64, [73, 48, 12], ⟨139, true, (440403/1000000)⟩⟩, ⟨.polynomial 1, [72, 70, 31], ⟨145, true, (21639/62500)⟩⟩, ⟨.polynomial 65, [10, 6, 84, 54, 65], ⟨29, true, (230961/1000000)⟩⟩]
def state16 : List Endpoint := [⟨29, true, (230961/1000000)⟩, ⟨145, true, (21639/62500)⟩, ⟨139, true, (440403/1000000)⟩, ⟨136, true, (196297/500000)⟩, ⟨359, true, (286517/1000000)⟩, ⟨134, true, (117061/250000)⟩, ⟨126, true, (96401/250000)⟩, ⟨19, true, (165447/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 66, [10, 2, 39, 4, 36], ⟨39, true, (105277/250000)⟩⟩, ⟨.polynomial 67, [40, 24, 84, 4, 36], ⟨138, true, (67339/500000)⟩⟩, ⟨.polynomial 43, [82, 14, 52, 56, 40], ⟨235, true, (142089/1000000)⟩⟩, ⟨.polynomial 44, [57, 1, 80, 15, 41], ⟨358, true, (4989/40000)⟩⟩, ⟨.polynomial 4, [13, 82, 86, 17, 53], ⟨156, true, (164823/1000000)⟩⟩, ⟨.polynomial 5, [2, 0, 83, 17, 69], ⟨356, true, (10627/100000)⟩⟩, ⟨.polynomial 46, [18, 79, 2, 7, 67], ⟨345, true, (26157/200000)⟩⟩, ⟨.polynomial 47, [46, 75, 15, 83, 41], ⟨17, true, (139453/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (139453/1000000)⟩, ⟨345, true, (26157/200000)⟩, ⟨356, true, (10627/100000)⟩, ⟨156, true, (164823/1000000)⟩, ⟨358, true, (4989/40000)⟩, ⟨235, true, (142089/1000000)⟩, ⟨138, true, (67339/500000)⟩, ⟨39, true, (105277/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (139453/1000000)⟩, ⟨345, true, (26157/200000)⟩, ⟨356, true, (10627/100000)⟩, ⟨156, true, (164823/1000000)⟩, ⟨358, true, (4989/40000)⟩, ⟨235, true, (142089/1000000)⟩, ⟨138, true, (67339/500000)⟩, ⟨39, true, (105277/250000)⟩, ⟨29, true, (230961/1000000)⟩, ⟨139, true, (440403/1000000)⟩, ⟨136, true, (196297/500000)⟩, ⟨359, true, (286517/1000000)⟩, ⟨134, true, (117061/250000)⟩, ⟨126, true, (96401/250000)⟩, ⟨19, true, (165447/500000)⟩, ⟨16, true, (360519/1000000)⟩, ⟨15, true, (118751/250000)⟩, ⟨35, true, (547003/1000000)⟩, ⟨25, true, (101711/250000)⟩, ⟨135, true, (353637/500000)⟩, ⟨125, true, (353637/500000)⟩, ⟨36, true, (176743/500000)⟩, ⟨579, true, (126283/1000000)⟩, ⟨157, true, (5983/40000)⟩, ⟨27, true, (124631/1000000)⟩, ⟨16, false, (101681/200000)⟩, ⟨679, true, (15109/125000)⟩, ⟨169, true, (3173/20000)⟩, ⟨136, false, (537361/1000000)⟩, ⟨135, false, (218753/250000)⟩, ⟨13, true, (55657/125000)⟩, ⟨259, true, (58783/200000)⟩, ⟨123, true, (28337/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 33, 39, 40, 42, 44, 47, 53, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 68, [0, 27, 14, 41, 25], ⟨179, true, (20809/200000)⟩⟩, ⟨.polynomial 48, [33, 24, 21, 49, 30], ⟨127, true, (113923/1000000)⟩⟩, ⟨.polynomial 69, [21, 43, 50, 5, 30], ⟨157, true, (37733/250000)⟩⟩, ⟨.polynomial 50, [46, 24, 12, 56, 14, 18, 32], ⟨69, true, (202427/1000000)⟩⟩, ⟨.polynomial 12, [24, 56, 47, 28, 35, 4, 40], ⟨57, true, (329/1600)⟩⟩, ⟨.polynomial 70, [18, 57, 46, 13, 3, 1, 43], ⟨267, true, (185511/1000000)⟩⟩, ⟨.polynomial 13, [16, 58, 47, 13, 54, 2, 44], ⟨367, true, (5451/25000)⟩⟩, ⟨.polynomial 51, [25, 17, 57, 37, 60, 39, 36], ⟨26, true, (253957/1000000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (253957/1000000)⟩, ⟨367, true, (5451/25000)⟩, ⟨267, true, (185511/1000000)⟩, ⟨57, true, (329/1600)⟩, ⟨69, true, (202427/1000000)⟩, ⟨157, true, (37733/250000)⟩, ⟨127, true, (113923/1000000)⟩, ⟨179, true, (20809/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [34, 38, 60, 18, 4, 56, 43], ⟨67, true, (158197/1000000)⟩⟩, ⟨.polynomial 53, [14, 36, 29, 56, 41, 51, 38], ⟨269, true, (31257/250000)⟩⟩, ⟨.polynomial 18, [28, 9, 30, 62, 66, 32, 49], ⟨279, true, (36319/200000)⟩⟩, ⟨.polynomial 19, [28, 10, 30, 63, 41, 33, 50], ⟨379, true, (271091/1000000)⟩⟩, ⟨.polynomial 54, [69, 45, 42], ⟨123, true, (36157/125000)⟩⟩, ⟨.polynomial 55, [46, 29, 50], ⟨25, false, (306663/500000)⟩⟩, ⟨.polynomial 20, [6, 67, 64], ⟨25, true, (439957/1000000)⟩⟩, ⟨.polynomial 56, [36, 68, 17], ⟨35, true, (138189/250000)⟩⟩]
def state19 : List Endpoint := [⟨35, true, (138189/250000)⟩, ⟨25, true, (439957/1000000)⟩, ⟨25, false, (306663/500000)⟩, ⟨123, true, (36157/125000)⟩, ⟨379, true, (271091/1000000)⟩, ⟨279, true, (36319/200000)⟩, ⟨269, true, (31257/250000)⟩, ⟨67, true, (158197/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [11, 16, 13], ⟨15, true, (49601/100000)⟩⟩, ⟨.polynomial 57, [17, 8, 58], ⟨16, true, (7813/20000)⟩⟩, ⟨.polynomial 58, [18, 70, 17], ⟨19, true, (168249/500000)⟩⟩, ⟨.polynomial 72, [6, 56, 38], ⟨235, true, (393/2500)⟩⟩, ⟨.polynomial 22, [70, 10, 62], ⟨259, true, (77757/250000)⟩⟩, ⟨.polynomial 23, [19, 15, 62], ⟨126, true, (196217/500000)⟩⟩, ⟨.polynomial 24, [20, 11, 21], ⟨129, true, (399563/1000000)⟩⟩, ⟨.polynomial 26, [71, 16, 64], ⟨136, true, (10101/25000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (10101/25000)⟩, ⟨129, true, (399563/1000000)⟩, ⟨126, true, (196217/500000)⟩, ⟨259, true, (77757/250000)⟩, ⟨235, true, (393/2500)⟩, ⟨19, true, (168249/500000)⟩, ⟨16, true, (7813/20000)⟩, ⟨15, true, (49601/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨136, true, (10101/25000)⟩, ⟨129, true, (399563/1000000)⟩, ⟨126, true, (196217/500000)⟩, ⟨259, true, (77757/250000)⟩, ⟨235, true, (393/2500)⟩, ⟨19, true, (168249/500000)⟩, ⟨16, true, (7813/20000)⟩, ⟨15, true, (49601/100000)⟩, ⟨35, true, (138189/250000)⟩, ⟨25, true, (439957/1000000)⟩, ⟨25, false, (306663/500000)⟩, ⟨123, true, (36157/125000)⟩, ⟨379, true, (271091/1000000)⟩, ⟨67, true, (158197/1000000)⟩, ⟨26, true, (253957/1000000)⟩, ⟨57, true, (329/1600)⟩, ⟨179, true, (20809/200000)⟩, ⟨17, true, (139453/1000000)⟩, ⟨345, true, (26157/200000)⟩, ⟨156, true, (164823/1000000)⟩, ⟨358, true, (4989/40000)⟩, ⟨138, true, (67339/500000)⟩, ⟨134, true, (117061/250000)⟩, ⟨135, true, (353637/500000)⟩, ⟨125, true, (353637/500000)⟩, ⟨36, true, (176743/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 23, 24, 25, 27, 28, 30, 36, 43, 44, 45, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [40, 12, 16], ⟨139, true, (58517/125000)⟩⟩, ⟨.polynomial 28, [39, 37, 20], ⟨145, true, (350823/1000000)⟩⟩, ⟨.polynomial 73, [8, 32], ⟨69, true, (112573/500000)⟩⟩, ⟨.polynomial 29, [10], ⟨13, true, (49601/100000)⟩⟩, ⟨.polynomial 30, [2], ⟨134, false, (649177/1000000)⟩⟩, ⟨.polynomial 30, [27], ⟨145, false, (132939/250000)⟩⟩, ⟨.polynomial 60, [24], ⟨135, false, (173843/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,3, true⟩, [17, 49, 52, 21, 56, 39], ⟨36, false, (596583/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, false, (596583/1000000)⟩, ⟨135, false, (173843/200000)⟩, ⟨145, false, (132939/250000)⟩, ⟨134, false, (649177/1000000)⟩, ⟨13, true, (49601/100000)⟩, ⟨69, true, (112573/500000)⟩, ⟨145, true, (350823/1000000)⟩, ⟨139, true, (58517/125000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 0,1, false⟩, [18, 50, 53, 22, 34, 39], ⟨16, false, (99519/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [19, 51, 54, 23, 5, 20, 2], ⟨136, false, (243271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [20, 52, 55, 24, 17, 34], ⟨156, true, (22807/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [21, 53, 56, 25, 16, 12, 46], ⟨169, true, (88203/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 1,9, true⟩, [3, 45, 25, 29, 17, 0], ⟨179, true, (112329/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [43, 0, 57, 30, 22, 37, 16], ⟨257, true, (429469/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [44, 1, 58, 31, 39, 14, 53], ⟨367, true, (113627/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [45, 2, 59, 32, 60, 4, 49], ⟨567, true, (22439/200000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (22439/200000)⟩, ⟨367, true, (113627/500000)⟩, ⟨257, true, (429469/1000000)⟩, ⟨179, true, (112329/1000000)⟩, ⟨169, true, (88203/500000)⟩, ⟨156, true, (22807/125000)⟩, ⟨136, false, (243271/500000)⟩, ⟨16, false, (99519/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,1, false⟩, [45, 5, 18, 58, 42, 47], ⟨16, false, (497519/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [46, 6, 19, 59, 21, 40], ⟨356, true, (5627/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [47, 7, 20, 60, 61, 38, 39], ⟨368, true, (112451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 8, 19, 1, 68, 28, 67], ⟨26, true, (254277/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 53, 5, 60, 16, 26], ⟨17, true, (4237/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 54, 6, 61, 32, 23], ⟨127, true, (130301/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [12, 55, 7, 62, 12], ⟨367, false, (150271/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 56, 8, 63, 46, 12], ⟨157, true, (170067/1000000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (170067/1000000)⟩, ⟨367, false, (150271/500000)⟩, ⟨127, true, (130301/1000000)⟩, ⟨17, true, (4237/25000)⟩, ⟨26, true, (254277/1000000)⟩, ⟨368, true, (112451/1000000)⟩, ⟨356, true, (5627/50000)⟩, ⟨16, false, (497519/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [14, 57, 9, 64, 23, 12], ⟨179, true, (77/625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [19, 14, 61, 63, 72, 33, 21], ⟨36, true, (1148/3125)⟩⟩, ⟨.polynomial 34, [10, 59], ⟨135, true, (142409/200000)⟩⟩, ⟨.polynomial 35, [7, 72, 69], ⟨25, true, (440277/1000000)⟩⟩, ⟨.polynomial 36, [43, 7, 4], ⟨15, true, (136293/250000)⟩⟩, ⟨.polynomial 37, [8, 42, 62], ⟨16, true, (420677/1000000)⟩⟩, ⟨.polynomial 62, [9, 74, 5], ⟨19, true, (4821/12500)⟩⟩, ⟨.polynomial 74, [17, 9, 7], ⟨125, true, (729837/1000000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (729837/1000000)⟩, ⟨19, true, (4821/12500)⟩, ⟨16, true, (420677/1000000)⟩, ⟨15, true, (136293/250000)⟩, ⟨25, true, (440277/1000000)⟩, ⟨135, true, (142409/200000)⟩, ⟨36, true, (1148/3125)⟩, ⟨179, true, (77/625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨125, true, (729837/1000000)⟩, ⟨19, true, (4821/12500)⟩, ⟨16, true, (420677/1000000)⟩, ⟨15, true, (136293/250000)⟩, ⟨25, true, (440277/1000000)⟩, ⟨135, true, (142409/200000)⟩, ⟨36, true, (1148/3125)⟩, ⟨367, false, (150271/500000)⟩, ⟨17, true, (4237/25000)⟩, ⟨368, true, (112451/1000000)⟩, ⟨356, true, (5627/50000)⟩, ⟨16, false, (497519/1000000)⟩, ⟨567, true, (22439/200000)⟩, ⟨367, true, (113627/500000)⟩, ⟨169, true, (88203/500000)⟩, ⟨156, true, (22807/125000)⟩, ⟨136, false, (243271/500000)⟩, ⟨36, false, (596583/1000000)⟩, ⟨135, false, (173843/200000)⟩, ⟨134, false, (649177/1000000)⟩, ⟨13, true, (49601/100000)⟩, ⟨69, true, (112573/500000)⟩, ⟨259, true, (77757/250000)⟩, ⟨123, true, (36157/125000)⟩, ⟨57, true, (329/1600)⟩, ⟨345, true, (26157/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 27, 28, 29, 35, 43, 47, 50, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [10, 13, 12], ⟨357, true, (451989/1000000)⟩⟩, ⟨.polynomial 39, [11, 39, 34], ⟨359, true, (14927/50000)⟩⟩, ⟨.polynomial 40, [41, 15, 34], ⟨136, true, (206627/500000)⟩⟩, ⟨.polynomial 1, [40, 38, 18], ⟨145, true, (46057/125000)⟩⟩, ⟨.polynomial 76, [8, 12, 49, 28, 35], ⟨27, true, (71017/500000)⟩⟩, ⟨.polynomial 77, [25, 26, 11, 6, 16], ⟨39, true, (509243/1000000)⟩⟩, ⟨.polynomial 67, [26, 15, 50, 3, 23], ⟨138, true, (31583/200000)⟩⟩, ⟨.polynomial 44, [32, 0, 47, 12, 26], ⟨358, true, (6691/50000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (6691/50000)⟩, ⟨138, true, (31583/200000)⟩, ⟨39, true, (509243/1000000)⟩, ⟨27, true, (71017/500000)⟩, ⟨145, true, (46057/125000)⟩, ⟨136, true, (206627/500000)⟩, ⟨359, true, (14927/50000)⟩, ⟨357, true, (451989/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [13, 44, 0, 4, 35], ⟨345, true, (138669/1000000)⟩⟩, ⟨.polynomial 47, [29, 41, 11, 48, 25], ⟨17, true, (8761/50000)⟩⟩, ⟨.polynomial 78, [30, 24, 11, 7, 21], ⟨139, true, (124057/250000)⟩⟩, ⟨.polynomial 79, [10, 43, 50, 23, 18], ⟨157, true, (174581/1000000)⟩⟩, ⟨.polynomial 50, [46, 18, 1, 55, 10, 14, 30], ⟨69, true, (236883/1000000)⟩⟩, ⟨.polynomial 12, [13, 55, 47, 8, 35, 3, 41], ⟨57, true, (235557/1000000)⟩⟩, ⟨.polynomial 13, [11, 56, 46, 8, 53, 1, 44], ⟨367, true, (124389/500000)⟩⟩, ⟨.polynomial 51, [19, 12, 56, 35, 58, 38, 33], ⟨26, true, (14667/50000)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (14667/50000)⟩, ⟨367, true, (124389/500000)⟩, ⟨57, true, (235557/1000000)⟩, ⟨69, true, (236883/1000000)⟩, ⟨157, true, (174581/1000000)⟩, ⟨139, true, (124057/250000)⟩, ⟨17, true, (8761/50000)⟩, ⟨345, true, (138669/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨26, true, (14667/50000)⟩, ⟨367, true, (124389/500000)⟩, ⟨57, true, (235557/1000000)⟩, ⟨157, true, (174581/1000000)⟩, ⟨17, true, (8761/50000)⟩, ⟨345, true, (138669/1000000)⟩, ⟨15, true, (136293/250000)⟩, ⟨13, true, (49601/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 6, 7, 19, 36, 42, 45, 48, 55, 57, 59, 62] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [14, 8, 7], ⟨123, true, (34001/100000)⟩⟩, ⟨.polynomial 55, [9, 7, 10], ⟨25, false, (271579/500000)⟩⟩, ⟨.polynomial 21, [4, 6, 5], ⟨15, true, (292679/500000)⟩⟩, ⟨.polynomial 26, [14, 4, 13], ⟨136, true, (217389/500000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (292679/500000)⟩⟩, ⟨.polynomial 60, [10], ⟨135, false, (861331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [4, 18, 19, 6, 1, 5, 0], ⟨136, false, (407933/1000000)⟩⟩]
def state27 : List Endpoint := [⟨136, false, (407933/1000000)⟩, ⟨135, false, (861331/1000000)⟩, ⟨13, true, (292679/500000)⟩, ⟨136, true, (217389/500000)⟩, ⟨15, true, (292679/500000)⟩, ⟨25, false, (271579/500000)⟩, ⟨123, true, (34001/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  exact false_of_endpoints (index := areaIndex (3,1,6))
    (l := 3) (u := 0) (low := (217389/500000)) (high := (407933/1000000))
    hstate27 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmmp
