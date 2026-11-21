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

/-! The scalar contradiction of the EF/HA route Rmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmppmp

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

def facts : List SFact := [Bracket.fact (5,0,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,9) false, Bracket.fact (6,8,0) false, Bracket.fact (6,3,9) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (6,2,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) true, Bracket.fact (2,7,9) false, Bracket.fact (4,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,7,9) false :: Bracket.fact (4,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) true hEPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf8 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb9 := (Bracket.fact (6,0,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb10 := (Bracket.fact (3,6,5) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb11 := (Bracket.fact (3,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb12 := (Bracket.fact (7,2,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 2) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,2,9) false
    exact h
  let tb13 := (Bracket.fact (6,2,9) false) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 7) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) ((hQ 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,7,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (7,2,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb15 := (Bracket.fact (2,6,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,5) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,3,9) false
    exact h
  let tb18 := (Bracket.fact (6,3,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb19 := (Bracket.fact (6,8,0) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,8,9) false
    exact h
  let tb20 := (Bracket.fact (6,8,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb21 := (Bracket.fact (6,8,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb22 := (Bracket.fact (7,8,0) false) :: tb21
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
  have hf24 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht24 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht24 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb25 := (Bracket.fact (5,0,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  have hf25 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht25 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht25 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb26 := (Bracket.fact (5,0,6) true) :: tb25
  have ht26 : AllHold (SFact.Holds W) tb26 :=
    List.forall_mem_cons.mpr ⟨hf25,ht25⟩
  exact ht26

def seeds : List Endpoint := [⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨457, false, (371374867742899/690250000000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,7) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((371374867742899/690250000000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (67424598147/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67424598147/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(1,[25, 156]), (-1,[15, 256]), (-1,[56, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (1,[126, 157]), (-1,[127, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(1,[146, 259]), (-1,[169, 245]), (-1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(1,[46, 359]), (-1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (-1,[69, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (-1,[256, 14]), (-1,[56, 124]), (1,[26, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 2 5 1 9
def clause : Clause := [[(-1,[125, 469]), (-1,[159, 246]), (-1,[129, 456]), (1,[259, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(-1,[146, 578]), (1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(-1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (1,[145, 269]), (-1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (1,[145, 369]), (-1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,2,6,9⟩
def clause : Clause := [[(1,[25, 569]), (-1,[56, 259]), (-1,[59, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (-1,[256, 157]), (1,[257, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (-1,[56, 123]), (1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 1 0 5 7 8
def clause : Clause := [[(-1,[57, 138]), (-1,[578, 13]), (1,[78, 135]), (-1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(-1,[35, 469]), (1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(-1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(1,[345, 168]), (-1,[458, 136]), (-1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(1,[125, 789]), (-1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (-1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(-1,[235, 146]), (1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(-1,[256, 578]), (1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(-1,[35, 146]), (1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (-1,[138, 257]), (1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [[(-1,[256, 579]), (1,[257, 569]), (-1,[259, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(1,[136]), (-1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (-1,[256, 457]), (1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (1,[136, 149]), (-1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (-1,[16, 245]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(-1,[16, 258]), (-1,[168, 25]), (1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 5 7 0 3 1 8
def clause : Clause := [[(-1,[13, 578]), (-1,[138, 57]), (1,[18, 357]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(-1,[235, 567]), (-1,[256, 357]), (1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(-1,[356, 679]), (1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (-1,[16, 235]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨4,1,6,8,9⟩
def clause : Clause := [[(1,[146, 489]), (-1,[148, 469]), (-1,[149, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(-1,[235, 457]), (1,[245, 357]), (-1,[257, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (1,[689, 457]), (-1,[489, 567]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 1 6 2 3 4 5
def clause : Clause := [[(-1,[234, 156]), (-1,[345, 126]), (1,[245, 136]), (-1,[235, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(1,[126]), (-1,[269]), (-1,[129]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(1,[346]), (1,[369]), (-1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 53, 29], ⟨126, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [84, 55, 81, 61, 18], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [0, 43, 60, 45, 7], ⟨235, true, (21567/200000)⟩⟩, ⟨.polynomial 2, [1, 44, 61, 46, 15], ⟨138, true, (19763/200000)⟩⟩, ⟨.polynomial 3, [80, 39, 77, 48, 12], ⟨48, true, (1736/15625)⟩⟩, ⟨.polynomial 4, [50, 40, 49, 43, 13], ⟨148, true, (70159/500000)⟩⟩, ⟨.polynomial 5, [52, 38, 51, 40, 9], ⟨349, true, (231193/1000000)⟩⟩, ⟨.polynomial 6, [51, 41, 0, 42, 15], ⟨489, true, (50441/500000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (50441/500000)⟩, ⟨349, true, (231193/1000000)⟩, ⟨148, true, (70159/500000)⟩, ⟨48, true, (1736/15625)⟩, ⟨138, true, (19763/200000)⟩, ⟨235, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨126, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [78, 61, 77, 62, 25], ⟨156, true, (131143/1000000)⟩⟩, ⟨.polynomial 8, [6, 0, 62, 52, 20], ⟨356, true, (46873/500000)⟩⟩, ⟨.polynomial 9, [67, 38, 64, 44, 13], ⟨259, true, (366317/1000000)⟩⟩, ⟨.polynomial 10, [67, 39, 60, 49, 22], ⟨149, true, (28427/200000)⟩⟩, ⟨.polynomial 11, [66, 34, 62, 3, 11], ⟨157, true, (117457/1000000)⟩⟩, ⟨.polynomial 12, [80, 61, 76, 2, 29], ⟨579, true, (104267/1000000)⟩⟩, ⟨.polynomial 13, [63, 37, 61, 42, 24], ⟨189, true, (57431/500000)⟩⟩, ⟨.polynomial 14, [36, 72, 45, 69, 3, 68, 25], ⟨146, true, (123113/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (123113/1000000)⟩, ⟨189, true, (57431/500000)⟩, ⟨579, true, (104267/1000000)⟩, ⟨157, true, (117457/1000000)⟩, ⟨149, true, (28427/200000)⟩, ⟨259, true, (366317/1000000)⟩, ⟨356, true, (46873/500000)⟩, ⟨156, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [62, 67, 54, 75, 61, 69, 23], ⟨246, true, (114609/1000000)⟩⟩, ⟨.polynomial 16, [47, 92, 81, 63, 88, 7, 23], ⟨46, true, (29183/200000)⟩⟩, ⟨.polynomial 17, [37, 93, 80, 8, 82, 59, 24], ⟨68, true, (33653/250000)⟩⟩, ⟨.polynomial 18, [76, 59, 55, 17, 71, 64, 26], ⟨247, true, (187889/1000000)⟩⟩, ⟨.polynomial 19, [101, 4, 73, 92, 89, 76, 23], ⟨26, true, (178713/1000000)⟩⟩, ⟨.polynomial 20, [74, 54, 48, 77, 73, 5, 24], ⟨267, true, (37083/250000)⟩⟩, ⟨.polynomial 21, [12, 55, 49, 67, 64, 6, 25], ⟨367, true, (7299/50000)⟩⟩, ⟨.polynomial 22, [77, 53, 51, 6, 72, 60, 33], ⟨146, true, (16791/125000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (16791/125000)⟩, ⟨367, true, (7299/50000)⟩, ⟨267, true, (37083/250000)⟩, ⟨26, true, (178713/1000000)⟩, ⟨247, true, (187889/1000000)⟩, ⟨68, true, (33653/250000)⟩, ⟨46, true, (29183/200000)⟩, ⟨246, true, (114609/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [52, 4, 73, 60, 13, 57, 35], ⟨479, true, (154149/1000000)⟩⟩, ⟨.polynomial 24, [52, 17, 49, 55, 51, 0, 26], ⟨678, true, (104331/1000000)⟩⟩, ⟨.polynomial 25, [2, 50, 57, 13, 20, 53, 28], ⟨168, true, (57107/500000)⟩⟩, ⟨.polynomial 26, [24, 0, 81, 66, 25, 53, 34], ⟨268, true, (98943/1000000)⟩⟩, ⟨.polynomial 27, [82, 47, 56, 0, 77, 54, 38], ⟨168, true, (132393/1000000)⟩⟩, ⟨.polynomial 28, [86, 50, 83, 59, 85, 54, 32], ⟨269, true, (42483/200000)⟩⟩, ⟨.polynomial 29, [76, 51, 73, 60, 75, 55, 33], ⟨369, true, (203871/1000000)⟩⟩, ⟨.polynomial 30, [28, 51, 74, 79, 29, 17, 42], ⟨379, true, (51011/500000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (51011/500000)⟩, ⟨369, true, (203871/1000000)⟩, ⟨269, true, (42483/200000)⟩, ⟨168, true, (132393/1000000)⟩, ⟨268, true, (98943/1000000)⟩, ⟨168, true, (57107/500000)⟩, ⟨678, true, (104331/1000000)⟩, ⟨479, true, (154149/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨379, true, (51011/500000)⟩, ⟨369, true, (203871/1000000)⟩, ⟨269, true, (42483/200000)⟩, ⟨168, true, (132393/1000000)⟩, ⟨678, true, (104331/1000000)⟩, ⟨146, true, (16791/125000)⟩, ⟨367, true, (7299/50000)⟩, ⟨267, true, (37083/250000)⟩, ⟨26, true, (178713/1000000)⟩, ⟨68, true, (33653/250000)⟩, ⟨46, true, (29183/200000)⟩, ⟨189, true, (57431/500000)⟩, ⟨157, true, (117457/1000000)⟩, ⟨356, true, (46873/500000)⟩, ⟨156, true, (131143/1000000)⟩, ⟨148, true, (70159/500000)⟩, ⟨48, true, (1736/15625)⟩, ⟨138, true, (19763/200000)⟩, ⟨235, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 6, 8, 9, 10, 11, 13, 14, 17, 19, 22, 23, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 54, 57, 58, 59, 60, 62, 65, 66, 67, 69, 72, 73, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 88, 89, 90, 93, 94, 95, 97, 98, 100, 101, 106, 107, 108, 109, 110, 111, 112, 114, 115] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [8, 67, 55], ⟨25, true, (364713/1000000)⟩⟩, ⟨.polynomial 32, [11, 68, 46], ⟨45, true, (66383/200000)⟩⟩, ⟨.polynomial 33, [68, 67, 14], ⟨15, true, (303457/1000000)⟩⟩, ⟨.polynomial 34, [70, 12, 41], ⟨58, true, (80153/250000)⟩⟩, ⟨.polynomial 35, [59, 11, 43], ⟨257, true, (83583/250000)⟩⟩, ⟨.polynomial 36, [60, 7, 42], ⟨259, true, (79683/200000)⟩⟩, ⟨.polynomial 37, [60, 13, 42], ⟨126, true, (83583/250000)⟩⟩, ⟨.polynomial 38, [20, 13, 46], ⟨357, true, (166363/500000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (166363/500000)⟩, ⟨126, true, (83583/250000)⟩, ⟨259, true, (79683/200000)⟩, ⟨257, true, (83583/250000)⟩, ⟨58, true, (80153/250000)⟩, ⟨15, true, (303457/1000000)⟩, ⟨45, true, (66383/200000)⟩, ⟨25, true, (364713/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [21, 9, 45], ⟨359, true, (390617/1000000)⟩⟩, ⟨.polynomial 40, [55, 15, 45], ⟨136, true, (16599/50000)⟩⟩, ⟨.polynomial 41, [56, 10, 45], ⟨139, true, (144011/500000)⟩⟩, ⟨.polynomial 42, [56, 16, 25], ⟨145, true, (358471/1000000)⟩⟩, ⟨.polynomial 43, [26, 50, 15], ⟨158, true, (44567/125000)⟩⟩, ⟨.polynomial 44, [52, 51, 17], ⟨578, true, (290331/1000000)⟩⟩, ⟨.polynomial 45, [11], ⟨13, true, (303457/1000000)⟩⟩, ⟨.polynomial 46, [3], ⟨134, false, (641529/1000000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (641529/1000000)⟩, ⟨13, true, (303457/1000000)⟩, ⟨578, true, (290331/1000000)⟩, ⟨158, true, (44567/125000)⟩, ⟨145, true, (358471/1000000)⟩, ⟨139, true, (144011/500000)⟩, ⟨136, true, (16599/50000)⟩, ⟨359, true, (390617/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [64], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 48, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 49, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 50, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 51, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 52, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [55, 77, 89, 30, 7, 41, 47], ⟨136, false, (23401/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [56, 78, 90, 31, 20, 79], ⟨156, true, (134439/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (134439/1000000)⟩, ⟨136, false, (23401/40000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [56, 76, 87, 97, 2, 3], ⟨17, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 70, 92, 35, 101, 86, 43], ⟨236, true, (96137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 38, 91, 92, 101, 85, 84], ⟨247, true, (40169/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [55, 3, 20, 82, 88, 78, 77], ⟨346, true, (71281/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [56, 4, 21, 83, 46, 76], ⟨356, true, (94169/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 41, 83, 24, 90, 80, 79], ⟨347, true, (230871/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [58, 42, 84, 25, 87, 74, 45], ⟨478, true, (13981/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [57, 66, 83, 85, 5, 21, 32], ⟨367, true, (3033/20000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (3033/20000)⟩, ⟨478, true, (13981/125000)⟩, ⟨347, true, (230871/1000000)⟩, ⟨356, true, (94169/1000000)⟩, ⟨346, true, (71281/500000)⟩, ⟨247, true, (40169/200000)⟩, ⟨236, true, (96137/1000000)⟩, ⟨17, false, (3262/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [16, 74, 78, 2, 50, 91, 60], ⟨257, false, (557057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [17, 75, 79, 3, 84, 58], ⟨357, false, (302233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [18, 76, 80, 4, 82, 22], ⟨157, true, (38143/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 77, 81, 5, 26, 78, 75], ⟨579, true, (40777/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 1, 82, 28, 112, 35, 110], ⟨27, true, (121829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [62, 2, 83, 29, 106, 22], ⟨37, true, (34279/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 77, 6, 9, 27, 78, 73], ⟨169, true, (24601/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,6, false⟩, [62, 74, 39, 85, 11, 44, 80], ⟨467, true, (10579/100000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (10579/100000)⟩, ⟨169, true, (24601/200000)⟩, ⟨37, true, (34279/200000)⟩, ⟨27, true, (121829/1000000)⟩, ⟨579, true, (40777/250000)⟩, ⟨157, true, (38143/250000)⟩, ⟨357, false, (302233/500000)⟩, ⟨257, false, (557057/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [62, 16, 45, 85, 110, 109, 25], ⟨36, true, (344471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [63, 17, 46, 86, 102, 59, 60], ⟨236, true, (19727/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,8, false⟩, [64, 18, 47, 87, 91, 89, 59], ⟨368, true, (93949/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,2, false⟩, [64, 80, 84, 88, 118, 42, 114], ⟨26, true, (4473/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [65, 81, 85, 89, 60, 40, 106], ⟨68, true, (36967/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [66, 82, 86, 90, 103, 101, 98], ⟨126, true, (19633/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [67, 83, 87, 91, 19, 41, 98], ⟨267, true, (161217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [68, 84, 88, 92, 97, 95, 36], ⟨136, true, (395197/1000000)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (395197/1000000)⟩, ⟨267, true, (161217/1000000)⟩, ⟨126, true, (19633/50000)⟩, ⟨68, true, (36967/200000)⟩, ⟨26, true, (4473/20000)⟩, ⟨368, true, (93949/1000000)⟩, ⟨236, true, (19727/200000)⟩, ⟨36, true, (344471/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨136, true, (395197/1000000)⟩, ⟨267, true, (161217/1000000)⟩, ⟨126, true, (19633/50000)⟩, ⟨68, true, (36967/200000)⟩, ⟨26, true, (4473/20000)⟩, ⟨368, true, (93949/1000000)⟩, ⟨236, true, (19727/200000)⟩, ⟨36, true, (344471/1000000)⟩, ⟨467, true, (10579/100000)⟩, ⟨169, true, (24601/200000)⟩, ⟨37, true, (34279/200000)⟩, ⟨27, true, (121829/1000000)⟩, ⟨579, true, (40777/250000)⟩, ⟨157, true, (38143/250000)⟩, ⟨257, false, (557057/1000000)⟩, ⟨478, true, (13981/125000)⟩, ⟨347, true, (230871/1000000)⟩, ⟨356, true, (94169/1000000)⟩, ⟨346, true, (71281/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨156, true, (134439/1000000)⟩, ⟨136, false, (23401/40000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (641529/1000000)⟩, ⟨13, true, (303457/1000000)⟩, ⟨578, true, (290331/1000000)⟩, ⟨158, true, (44567/125000)⟩, ⟨139, true, (144011/500000)⟩, ⟨357, true, (166363/500000)⟩, ⟨259, true, (79683/200000)⟩, ⟨45, true, (66383/200000)⟩, ⟨379, true, (51011/500000)⟩, ⟨146, true, (16791/125000)⟩, ⟨189, true, (57431/500000)⟩, ⟨148, true, (70159/500000)⟩, ⟨235, true, (21567/200000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 40, 42, 46, 48, 53, 59, 63, 66, 68, 69, 70, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 120, 122, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [41, 53, 57, 60, 16, 32, 35], ⟨367, true, (86133/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [42, 54, 58, 61, 59, 14, 53], ⟨167, true, (52319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [43, 55, 59, 62, 40, 32, 39], ⟨168, true, (167049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [44, 56, 60, 63, 18, 32, 54], ⟨678, true, (135233/1000000)⟩⟩, ⟨.polynomial 53, [59, 2], ⟨125, true, (88061/125000)⟩⟩, ⟨.polynomial 54, [60, 3], ⟨135, true, (88061/125000)⟩⟩, ⟨.polynomial 55, [10, 83, 74], ⟨25, true, (8193/20000)⟩⟩, ⟨.polynomial 56, [18, 80, 73], ⟨29, true, (307829/1000000)⟩⟩]
def state10 : List Endpoint := [⟨29, true, (307829/1000000)⟩, ⟨25, true, (8193/20000)⟩, ⟨135, true, (88061/125000)⟩, ⟨125, true, (88061/125000)⟩, ⟨678, true, (135233/1000000)⟩, ⟨168, true, (167049/1000000)⟩, ⟨167, true, (52319/500000)⟩, ⟨367, true, (86133/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [15, 85, 25], ⟨35, true, (13291/25000)⟩⟩, ⟨.polynomial 58, [19, 82, 44], ⟨39, true, (366417/1000000)⟩⟩, ⟨.polynomial 59, [86, 85, 23], ⟨15, true, (84643/250000)⟩⟩, ⟨.polynomial 60, [88, 14, 65], ⟨58, true, (74167/200000)⟩⟩, ⟨.polynomial 61, [88, 85, 24], ⟨59, true, (87277/250000)⟩⟩, ⟨.polynomial 62, [88, 87, 11], ⟨16, true, (145319/500000)⟩⟩, ⟨.polynomial 63, [82, 15, 69], ⟨257, true, (347217/1000000)⟩⟩, ⟨.polynomial 64, [75, 51, 35], ⟨145, true, (361767/1000000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (361767/1000000)⟩, ⟨257, true, (347217/1000000)⟩, ⟨16, true, (145319/500000)⟩, ⟨59, true, (87277/250000)⟩, ⟨58, true, (74167/200000)⟩, ⟨15, true, (84643/250000)⟩, ⟨39, true, (366417/1000000)⟩, ⟨35, true, (13291/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [76, 24, 71], ⟨457, true, (29179/100000)⟩⟩, ⟨.polynomial 66, [37, 71, 14], ⟨158, true, (49311/125000)⟩⟩, ⟨.polynomial 67, [73, 72, 14], ⟨578, true, (321233/1000000)⟩⟩, ⟨.polynomial 68, [101, 53, 12, 98, 67], ⟨24, true, (167433/1000000)⟩⟩, ⟨.polynomial 69, [102, 14, 48, 59, 68], ⟨123, true, (112083/1000000)⟩⟩, ⟨.polynomial 70, [49, 83, 99, 15, 69], ⟨138, true, (106947/1000000)⟩⟩, ⟨.polynomial 71, [94, 16, 1, 87, 49], ⟨235, true, (15463/125000)⟩⟩, ⟨.polynomial 72, [88, 1, 86, 17, 50], ⟨358, true, (30679/250000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (30679/250000)⟩, ⟨235, true, (15463/125000)⟩, ⟨138, true, (106947/1000000)⟩, ⟨123, true, (112083/1000000)⟩, ⟨24, true, (167433/1000000)⟩, ⟨578, true, (321233/1000000)⟩, ⟨158, true, (49311/125000)⟩, ⟨457, true, (29179/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [103, 83, 58, 87, 50], ⟨48, true, (46713/250000)⟩⟩, ⟨.polynomial 4, [89, 84, 88, 9, 51], ⟨148, true, (60207/250000)⟩⟩, ⟨.polynomial 73, [42, 85, 89, 9, 52], ⟨478, true, (158847/1000000)⟩⟩, ⟨.polynomial 7, [16, 95, 104, 22, 77], ⟨156, true, (70293/500000)⟩⟩, ⟨.polynomial 74, [105, 61, 15, 96, 78], ⟨569, true, (100753/1000000)⟩⟩, ⟨.polynomial 8, [6, 1, 97, 23, 76], ⟨356, true, (98779/1000000)⟩⟩, ⟨.polynomial 75, [25, 85, 98, 43, 44], ⟨156, true, (28617/200000)⟩⟩, ⟨.polynomial 76, [25, 90, 7, 15, 71], ⟨345, true, (131929/1000000)⟩⟩]
def state13 : List Endpoint := [⟨345, true, (131929/1000000)⟩, ⟨156, true, (28617/200000)⟩, ⟨356, true, (98779/1000000)⟩, ⟨569, true, (100753/1000000)⟩, ⟨156, true, (70293/500000)⟩, ⟨478, true, (158847/1000000)⟩, ⟨148, true, (60207/250000)⟩, ⟨48, true, (46713/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [60, 30, 18, 93, 53], ⟨17, true, (50239/500000)⟩⟩, ⟨.polynomial 78, [12, 46, 28, 94, 77], ⟨127, true, (94259/1000000)⟩⟩, ⟨.polynomial 79, [13, 16, 29, 12, 78], ⟨128, true, (27281/200000)⟩⟩, ⟨.polynomial 80, [0, 91, 102, 17, 82], ⟨189, true, (29249/200000)⟩⟩, ⟨.polynomial 81, [30, 94, 97, 20, 63], ⟨157, true, (15457/100000)⟩⟩, ⟨.polynomial 82, [11, 14, 15, 107, 100, 32, 64], ⟨258, true, (175349/1000000)⟩⟩, ⟨.polynomial 15, [6, 40, 22, 44, 102, 106, 82], ⟨246, true, (72753/500000)⟩⟩, ⟨.polynomial 83, [33, 119, 28, 110, 67, 1, 87], ⟨128, true, (85691/500000)⟩⟩]
def state14 : List Endpoint := [⟨128, true, (85691/500000)⟩, ⟨246, true, (72753/500000)⟩, ⟨258, true, (175349/1000000)⟩, ⟨157, true, (15457/100000)⟩, ⟨189, true, (29249/200000)⟩, ⟨128, true, (27281/200000)⟩, ⟨127, true, (94259/1000000)⟩, ⟨17, true, (50239/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨128, true, (85691/500000)⟩, ⟨246, true, (72753/500000)⟩, ⟨157, true, (15457/100000)⟩, ⟨189, true, (29249/200000)⟩, ⟨127, true, (94259/1000000)⟩, ⟨17, true, (50239/500000)⟩, ⟨345, true, (131929/1000000)⟩, ⟨156, true, (28617/200000)⟩, ⟨356, true, (98779/1000000)⟩, ⟨569, true, (100753/1000000)⟩, ⟨478, true, (158847/1000000)⟩, ⟨148, true, (60207/250000)⟩, ⟨48, true, (46713/250000)⟩, ⟨358, true, (30679/250000)⟩, ⟨235, true, (15463/125000)⟩, ⟨138, true, (106947/1000000)⟩, ⟨123, true, (112083/1000000)⟩, ⟨24, true, (167433/1000000)⟩, ⟨578, true, (321233/1000000)⟩, ⟨158, true, (49311/125000)⟩, ⟨457, true, (29179/100000)⟩, ⟨257, true, (347217/1000000)⟩, ⟨59, true, (87277/250000)⟩, ⟨58, true, (74167/200000)⟩, ⟨15, true, (84643/250000)⟩, ⟨39, true, (366417/1000000)⟩, ⟨35, true, (13291/25000)⟩, ⟨29, true, (307829/1000000)⟩, ⟨25, true, (8193/20000)⟩, ⟨135, true, (88061/125000)⟩, ⟨125, true, (88061/125000)⟩, ⟨167, true, (52319/500000)⟩, ⟨367, true, (86133/500000)⟩, ⟨136, true, (395197/1000000)⟩, ⟨126, true, (19633/50000)⟩, ⟨368, true, (93949/1000000)⟩, ⟨36, true, (344471/1000000)⟩, ⟨169, true, (24601/200000)⟩, ⟨27, true, (121829/1000000)⟩, ⟨579, true, (40777/250000)⟩, ⟨257, false, (557057/1000000)⟩, ⟨346, true, (71281/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (641529/1000000)⟩, ⟨13, true, (303457/1000000)⟩, ⟨139, true, (144011/500000)⟩, ⟨146, true, (16791/125000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 45, 47, 49, 51, 52, 54, 58, 59, 62, 63, 64, 65, 66, 67, 68, 71, 76, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [30, 72, 19, 79, 0, 6, 48], ⟨258, true, (97279/500000)⟩⟩, ⟨.polynomial 85, [29, 34, 76, 50, 84, 17, 57], ⟨26, true, (45759/200000)⟩⟩, ⟨.polynomial 86, [84, 17, 20, 51, 25, 73, 58], ⟨78, true, (161911/1000000)⟩⟩, ⟨.polynomial 18, [80, 74, 23, 19, 24, 76, 59], ⟨247, true, (112477/500000)⟩⟩, ⟨.polynomial 20, [79, 72, 69, 80, 25, 55, 58], ⟨267, true, (84961/500000)⟩⟩, ⟨.polynomial 87, [31, 72, 27, 46, 30, 75, 60], ⟨46, true, (177013/1000000)⟩⟩, ⟨.polynomial 88, [35, 73, 72, 47, 56, 76, 61], ⟨146, true, (14019/100000)⟩⟩, ⟨.polynomial 89, [76, 40, 20, 0, 79, 14, 54], ⟨168, true, (27477/125000)⟩⟩]
def state15 : List Endpoint := [⟨168, true, (27477/125000)⟩, ⟨146, true, (14019/100000)⟩, ⟨46, true, (177013/1000000)⟩, ⟨267, true, (84961/500000)⟩, ⟨247, true, (112477/500000)⟩, ⟨78, true, (161911/1000000)⟩, ⟨26, true, (45759/200000)⟩, ⟨258, true, (97279/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 90, [34, 0, 32, 43, 57, 72, 64], ⟨68, true, (100909/500000)⟩⟩, ⟨.polynomial 28, [86, 46, 39, 76, 85, 18, 63], ⟨269, true, (114333/500000)⟩⟩, ⟨.polynomial 29, [16, 47, 39, 77, 83, 19, 64], ⟨369, true, (3434/15625)⟩⟩, ⟨.polynomial 30, [25, 74, 40, 85, 27, 50, 70], ⟨379, true, (113547/1000000)⟩⟩, ⟨.polynomial 91, [31, 86, 12, 51, 11, 75, 71], ⟨789, true, (24643/250000)⟩⟩, ⟨.polynomial 92, [100, 56, 62], ⟨123, true, (147457/1000000)⟩⟩, ⟨.polynomial 31, [12, 97, 89], ⟨25, true, (82959/200000)⟩⟩, ⟨.polynomial 93, [51, 98, 23], ⟨35, true, (429/800)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (429/800)⟩, ⟨25, true, (82959/200000)⟩, ⟨123, true, (147457/1000000)⟩, ⟨789, true, (24643/250000)⟩, ⟨379, true, (113547/1000000)⟩, ⟨369, true, (3434/15625)⟩, ⟨269, true, (114333/500000)⟩, ⟨68, true, (100909/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [10, 99, 86], ⟨45, true, (363013/1000000)⟩⟩, ⟨.polynomial 33, [99, 22, 19], ⟨15, true, (21753/62500)⟩⟩, ⟨.polynomial 34, [101, 9, 82], ⟨58, true, (193909/500000)⟩⟩, ⟨.polynomial 94, [24, 100, 50], ⟨16, true, (74529/250000)⟩⟩, ⟨.polynomial 95, [17, 100, 7], ⟨89, true, (353483/1000000)⟩⟩, ⟨.polynomial 35, [96, 16, 86], ⟨257, true, (177961/500000)⟩⟩, ⟨.polynomial 36, [97, 12, 31], ⟨259, true, (422419/1000000)⟩⟩, ⟨.polynomial 96, [27, 97, 86], ⟨129, true, (280259/1000000)⟩⟩]
def state17 : List Endpoint := [⟨129, true, (280259/1000000)⟩, ⟨259, true, (422419/1000000)⟩, ⟨257, true, (177961/500000)⟩, ⟨89, true, (353483/1000000)⟩, ⟨16, true, (74529/250000)⟩, ⟨58, true, (193909/500000)⟩, ⟨15, true, (21753/62500)⟩, ⟨45, true, (363013/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [32, 56, 89], ⟨357, true, (72809/200000)⟩⟩, ⟨.polynomial 39, [33, 14, 34], ⟨359, true, (104827/250000)⟩⟩, ⟨.polynomial 41, [97, 14, 89], ⟨139, true, (299547/1000000)⟩⟩, ⟨.polynomial 42, [97, 20, 34], ⟨145, true, (15051/40000)⟩⟩, ⟨.polynomial 97, [98, 95, 37], ⟨459, true, (286753/1000000)⟩⟩, ⟨.polynomial 43, [36, 93, 21], ⟨158, true, (455901/1000000)⟩⟩, ⟨.polynomial 45, [12], ⟨13, true, (21753/62500)⟩⟩, ⟨.polynomial 46, [3], ⟨134, false, (24949/40000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (24949/40000)⟩, ⟨13, true, (21753/62500)⟩, ⟨158, true, (455901/1000000)⟩, ⟨459, true, (286753/1000000)⟩, ⟨145, true, (15051/40000)⟩, ⟨139, true, (299547/1000000)⟩, ⟨359, true, (104827/250000)⟩, ⟨357, true, (72809/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [38], ⟨135, false, (868071/1000000)⟩⟩, ⟨.polynomial 47, [62], ⟨345, false, (36939/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [96, 109, 117, 32, 3, 20, 1], ⟨136, false, (141821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,9, false⟩, [97, 110, 118, 33, 57, 12], ⟨569, true, (25997/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [97, 110, 116, 74, 30, 37, 103], ⟨467, true, (57529/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [96, 44, 71, 112, 116, 43, 110], ⟨346, true, (74311/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [97, 45, 72, 113, 52, 67], ⟨356, true, (99147/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [98, 41, 43, 17, 118, 45, 112], ⟨347, true, (240547/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (240547/1000000)⟩, ⟨356, true, (99147/1000000)⟩, ⟨346, true, (74311/500000)⟩, ⟨467, true, (57529/500000)⟩, ⟨569, true, (25997/250000)⟩, ⟨136, false, (141821/250000)⟩, ⟨345, false, (36939/125000)⟩, ⟨135, false, (868071/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨347, true, (240547/1000000)⟩, ⟨356, true, (99147/1000000)⟩, ⟨346, true, (74311/500000)⟩, ⟨467, true, (57529/500000)⟩, ⟨569, true, (25997/250000)⟩, ⟨136, false, (141821/250000)⟩, ⟨345, false, (36939/125000)⟩, ⟨135, false, (868071/1000000)⟩, ⟨134, false, (24949/40000)⟩, ⟨13, true, (21753/62500)⟩, ⟨158, true, (455901/1000000)⟩, ⟨459, true, (286753/1000000)⟩, ⟨145, true, (15051/40000)⟩, ⟨139, true, (299547/1000000)⟩, ⟨359, true, (104827/250000)⟩, ⟨357, true, (72809/200000)⟩, ⟨129, true, (280259/1000000)⟩, ⟨257, true, (177961/500000)⟩, ⟨89, true, (353483/1000000)⟩, ⟨16, true, (74529/250000)⟩, ⟨58, true, (193909/500000)⟩, ⟨45, true, (363013/1000000)⟩, ⟨35, true, (429/800)⟩, ⟨25, true, (82959/200000)⟩, ⟨123, true, (147457/1000000)⟩, ⟨789, true, (24643/250000)⟩, ⟨379, true, (113547/1000000)⟩, ⟨269, true, (114333/500000)⟩, ⟨146, true, (14019/100000)⟩, ⟨267, true, (84961/500000)⟩, ⟨247, true, (112477/500000)⟩, ⟨258, true, (97279/500000)⟩, ⟨157, true, (15457/100000)⟩, ⟨189, true, (29249/200000)⟩, ⟨345, true, (131929/1000000)⟩, ⟨478, true, (158847/1000000)⟩, ⟨148, true, (60207/250000)⟩, ⟨48, true, (46713/250000)⟩, ⟨358, true, (30679/250000)⟩, ⟨235, true, (15463/125000)⟩, ⟨24, true, (167433/1000000)⟩, ⟨578, true, (321233/1000000)⟩, ⟨29, true, (307829/1000000)⟩, ⟨135, true, (88061/125000)⟩, ⟨125, true, (88061/125000)⟩, ⟨167, true, (52319/500000)⟩, ⟨367, true, (86133/500000)⟩, ⟨257, false, (557057/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 33, 35, 36, 39, 42, 43, 46, 50, 51, 52, 53, 54, 57, 58, 67, 69, 70, 71, 72, 80, 82, 83, 84, 85, 86, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [47, 65, 29, 75, 44, 32], ⟨156, true, (71709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [9, 69, 72, 1, 40, 78, 60], ⟨257, false, (273317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [10, 70, 73, 2, 36, 9], ⟨357, false, (294767/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 71, 74, 3, 46, 15], ⟨157, true, (80573/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [12, 72, 75, 4, 18, 15, 70], ⟨579, true, (170543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 1, 76, 20, 92, 28, 91], ⟨27, true, (5099/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [13, 2, 77, 21, 28, 15], ⟨37, true, (50853/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [14, 3, 78, 22, 31, 51], ⟨127, true, (1607/15625)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (1607/15625)⟩, ⟨37, true, (50853/250000)⟩, ⟨27, true, (5099/40000)⟩, ⟨579, true, (170543/1000000)⟩, ⟨157, true, (80573/500000)⟩, ⟨357, false, (294767/500000)⟩, ⟨257, false, (273317/500000)⟩, ⟨156, true, (71709/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 73, 54, 9, 21, 74, 71], ⟨169, true, (125583/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 54, 55, 80, 18, 28], ⟨17, true, (113071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [65, 9, 38, 80, 95, 32, 19], ⟨36, true, (71183/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,2, false⟩, [65, 15, 78, 81, 51, 34, 53], ⟨26, true, (243187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [66, 16, 79, 82, 49, 32, 30], ⟨68, true, (258667/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [67, 17, 80, 83, 89, 57, 29], ⟨126, true, (6239/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [68, 18, 81, 84, 44, 31, 88], ⟨267, true, (17319/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [69, 19, 82, 85, 88, 58, 28], ⟨136, true, (203647/500000)⟩⟩]
def state21 : List Endpoint := [⟨136, true, (203647/500000)⟩, ⟨267, true, (17319/100000)⟩, ⟨126, true, (6239/15625)⟩, ⟨68, true, (258667/1000000)⟩, ⟨26, true, (243187/1000000)⟩, ⟨36, true, (71183/200000)⟩, ⟨17, true, (113071/1000000)⟩, ⟨169, true, (125583/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [70, 20, 83, 86, 16, 31, 42], ⟨367, true, (47557/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [71, 21, 84, 87, 85, 13, 80], ⟨167, true, (106313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [72, 22, 85, 88, 54, 28, 51], ⟨168, true, (113701/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [73, 23, 86, 89, 54, 60, 44], ⟨678, true, (155239/1000000)⟩⟩, ⟨.polynomial 53, [85, 2], ⟨125, true, (706163/1000000)⟩⟩, ⟨.polynomial 54, [86, 3], ⟨135, true, (706163/1000000)⟩⟩, ⟨.polynomial 55, [10, 105, 97], ⟨25, true, (429187/1000000)⟩⟩, ⟨.polynomial 57, [12, 106, 24], ⟨35, true, (274031/500000)⟩⟩]
def state22 : List Endpoint := [⟨35, true, (274031/500000)⟩, ⟨25, true, (429187/1000000)⟩, ⟨135, true, (706163/1000000)⟩, ⟨125, true, (706163/1000000)⟩, ⟨678, true, (155239/1000000)⟩, ⟨168, true, (113701/500000)⟩, ⟨167, true, (106313/1000000)⟩, ⟨367, true, (47557/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨35, true, (274031/500000)⟩, ⟨25, true, (429187/1000000)⟩, ⟨135, true, (706163/1000000)⟩, ⟨125, true, (706163/1000000)⟩, ⟨678, true, (155239/1000000)⟩, ⟨168, true, (113701/500000)⟩, ⟨167, true, (106313/1000000)⟩, ⟨367, true, (47557/250000)⟩, ⟨136, true, (203647/500000)⟩, ⟨267, true, (17319/100000)⟩, ⟨126, true, (6239/15625)⟩, ⟨68, true, (258667/1000000)⟩, ⟨36, true, (71183/200000)⟩, ⟨17, true, (113071/1000000)⟩, ⟨169, true, (125583/1000000)⟩, ⟨127, true, (1607/15625)⟩, ⟨37, true, (50853/250000)⟩, ⟨27, true, (5099/40000)⟩, ⟨579, true, (170543/1000000)⟩, ⟨157, true, (80573/500000)⟩, ⟨257, false, (273317/500000)⟩, ⟨156, true, (71709/500000)⟩, ⟨347, true, (240547/1000000)⟩, ⟨346, true, (74311/500000)⟩, ⟨467, true, (57529/500000)⟩, ⟨569, true, (25997/250000)⟩, ⟨136, false, (141821/250000)⟩, ⟨345, false, (36939/125000)⟩, ⟨135, false, (868071/1000000)⟩, ⟨134, false, (24949/40000)⟩, ⟨13, true, (21753/62500)⟩, ⟨139, true, (299547/1000000)⟩, ⟨45, true, (363013/1000000)⟩, ⟨123, true, (147457/1000000)⟩, ⟨379, true, (113547/1000000)⟩, ⟨269, true, (114333/500000)⟩, ⟨146, true, (14019/100000)⟩, ⟨258, true, (97279/500000)⟩, ⟨345, true, (131929/1000000)⟩, ⟨358, true, (30679/250000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 37, 45, 48, 50, 51, 52, 55, 58, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 58, [16, 71, 34], ⟨39, true, (409959/1000000)⟩⟩, ⟨.polynomial 59, [74, 14, 20], ⟨15, true, (367217/1000000)⟩⟩, ⟨.polynomial 60, [76, 13, 58], ⟨58, true, (444667/1000000)⟩⟩, ⟨.polynomial 61, [76, 74, 21], ⟨59, true, (356543/1000000)⟩⟩, ⟨.polynomial 62, [17, 76, 10], ⟨16, true, (4881/15625)⟩⟩, ⟨.polynomial 63, [72, 14, 62], ⟨257, true, (35919/100000)⟩⟩, ⟨.polynomial 98, [73, 41, 31], ⟨259, true, (212827/500000)⟩⟩, ⟨.polynomial 99, [22, 73, 62], ⟨129, true, (18053/62500)⟩⟩]
def state23 : List Endpoint := [⟨129, true, (18053/62500)⟩, ⟨259, true, (212827/500000)⟩, ⟨257, true, (35919/100000)⟩, ⟨16, true, (4881/15625)⟩, ⟨59, true, (356543/1000000)⟩, ⟨58, true, (444667/1000000)⟩, ⟨15, true, (367217/1000000)⟩, ⟨39, true, (409959/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [70, 44, 29], ⟨145, true, (11769/31250)⟩⟩, ⟨.polynomial 65, [71, 33, 66], ⟨457, true, (150529/500000)⟩⟩, ⟨.polynomial 66, [31, 66, 15], ⟨158, true, (23191/50000)⟩⟩, ⟨.polynomial 67, [68, 67, 15], ⟨578, true, (341239/1000000)⟩⟩, ⟨.polynomial 70, [42, 51, 87, 14, 64], ⟨138, true, (15457/125000)⟩⟩, ⟨.polynomial 71, [83, 15, 46, 51, 42], ⟨235, true, (136481/1000000)⟩⟩, ⟨.polynomial 72, [52, 1, 78, 16, 43], ⟨358, true, (131447/1000000)⟩⟩, ⟨.polynomial 3, [91, 76, 47, 79, 42], ⟨48, true, (203271/1000000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (203271/1000000)⟩, ⟨358, true, (131447/1000000)⟩, ⟨235, true, (136481/1000000)⟩, ⟨138, true, (15457/125000)⟩, ⟨578, true, (341239/1000000)⟩, ⟨158, true, (23191/50000)⟩, ⟨457, true, (150529/500000)⟩, ⟨145, true, (11769/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 4, [81, 77, 80, 7, 43], ⟨148, true, (50809/200000)⟩⟩, ⟨.polynomial 73, [39, 78, 81, 7, 44], ⟨478, true, (170447/1000000)⟩⟩, ⟨.polynomial 7, [16, 85, 92, 21, 72], ⟨156, true, (4521/31250)⟩⟩, ⟨.polynomial 74, [93, 12, 15, 86, 73], ⟨569, true, (52713/500000)⟩⟩, ⟨.polynomial 8, [6, 1, 87, 22, 71], ⟨356, true, (101769/1000000)⟩⟩, ⟨.polynomial 100, [24, 82, 58, 12, 66], ⟨245, true, (83389/500000)⟩⟩, ⟨.polynomial 75, [25, 79, 89, 41, 42], ⟨156, true, (147557/1000000)⟩⟩, ⟨.polynomial 76, [25, 84, 8, 14, 68], ⟨345, true, (138249/1000000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (138249/1000000)⟩, ⟨156, true, (147557/1000000)⟩, ⟨245, true, (83389/500000)⟩, ⟨356, true, (101769/1000000)⟩, ⟨569, true, (52713/500000)⟩, ⟨156, true, (4521/31250)⟩, ⟨478, true, (170447/1000000)⟩, ⟨148, true, (50809/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 77, [54, 30, 19, 87, 50], ⟨17, true, (58219/500000)⟩⟩, ⟨.polynomial 78, [58, 44, 28, 88, 53], ⟨127, true, (103027/1000000)⟩⟩, ⟨.polynomial 79, [59, 15, 29, 13, 54], ⟨128, true, (8969/50000)⟩⟩, ⟨.polynomial 80, [0, 85, 19, 16, 78], ⟨189, true, (35899/200000)⟩⟩, ⟨.polynomial 81, [30, 88, 91, 19, 57], ⟨157, true, (32289/200000)⟩⟩, ⟨.polynomial 101, [32, 104, 18, 107, 66, 59, 81], ⟨128, true, (201397/1000000)⟩⟩, ⟨.polynomial 84, [33, 94, 19, 100, 0, 6, 59], ⟨258, true, (219089/1000000)⟩⟩, ⟨.polynomial 85, [32, 39, 98, 61, 105, 64, 59], ⟨26, true, (254457/1000000)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (254457/1000000)⟩, ⟨258, true, (219089/1000000)⟩, ⟨128, true, (201397/1000000)⟩, ⟨157, true, (32289/200000)⟩, ⟨189, true, (35899/200000)⟩, ⟨128, true, (8969/50000)⟩, ⟨127, true, (103027/1000000)⟩, ⟨17, true, (58219/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 86, [105, 19, 20, 62, 29, 95, 60], ⟨78, true, (24713/125000)⟩⟩, ⟨.polynomial 18, [11, 96, 23, 66, 27, 98, 61], ⟨247, true, (49439/200000)⟩⟩, ⟨.polynomial 20, [101, 94, 91, 102, 28, 70, 81], ⟨267, true, (35289/200000)⟩⟩, ⟨.polynomial 87, [35, 94, 31, 58, 34, 97, 83], ⟨46, true, (23587/125000)⟩⟩, ⟨.polynomial 102, [22, 72, 39, 59, 69, 98, 64], ⟨246, true, (7937/50000)⟩⟩, ⟨.polynomial 88, [39, 96, 95, 60, 68, 99, 85], ⟨146, true, (142569/1000000)⟩⟩, ⟨.polynomial 89, [99, 46, 23, 0, 102, 15, 65], ⟨168, true, (14877/62500)⟩⟩, ⟨.polynomial 28, [17, 53, 42, 98, 107, 19, 86], ⟨269, true, (234673/1000000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (234673/1000000)⟩, ⟨168, true, (14877/62500)⟩, ⟨146, true, (142569/1000000)⟩, ⟨246, true, (7937/50000)⟩, ⟨46, true, (23587/125000)⟩, ⟨267, true, (35289/200000)⟩, ⟨247, true, (49439/200000)⟩, ⟨78, true, (24713/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨269, true, (234673/1000000)⟩, ⟨168, true, (14877/62500)⟩, ⟨146, true, (142569/1000000)⟩, ⟨246, true, (7937/50000)⟩, ⟨46, true, (23587/125000)⟩, ⟨267, true, (35289/200000)⟩, ⟨247, true, (49439/200000)⟩, ⟨78, true, (24713/125000)⟩, ⟨26, true, (254457/1000000)⟩, ⟨258, true, (219089/1000000)⟩, ⟨128, true, (201397/1000000)⟩, ⟨157, true, (32289/200000)⟩, ⟨189, true, (35899/200000)⟩, ⟨127, true, (103027/1000000)⟩, ⟨17, true, (58219/500000)⟩, ⟨345, true, (138249/1000000)⟩, ⟨156, true, (147557/1000000)⟩, ⟨245, true, (83389/500000)⟩, ⟨356, true, (101769/1000000)⟩, ⟨569, true, (52713/500000)⟩, ⟨478, true, (170447/1000000)⟩, ⟨148, true, (50809/200000)⟩, ⟨48, true, (203271/1000000)⟩, ⟨358, true, (131447/1000000)⟩, ⟨235, true, (136481/1000000)⟩, ⟨578, true, (341239/1000000)⟩, ⟨158, true, (23191/50000)⟩, ⟨59, true, (356543/1000000)⟩, ⟨58, true, (444667/1000000)⟩, ⟨25, true, (429187/1000000)⟩, ⟨135, true, (706163/1000000)⟩, ⟨125, true, (706163/1000000)⟩, ⟨167, true, (106313/1000000)⟩, ⟨367, true, (47557/250000)⟩, ⟨136, true, (203647/500000)⟩, ⟨126, true, (6239/15625)⟩, ⟨36, true, (71183/200000)⟩, ⟨169, true, (125583/1000000)⟩, ⟨27, true, (5099/40000)⟩, ⟨579, true, (170543/1000000)⟩, ⟨257, false, (273317/500000)⟩, ⟨134, false, (24949/40000)⟩, ⟨13, true, (21753/62500)⟩, ⟨123, true, (147457/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 36, 37, 41, 42, 43, 46, 47, 48, 50, 52, 54, 57, 58, 60, 69, 70, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [15, 37, 30, 63, 69, 19, 51], ⟨369, true, (9023/40000)⟩⟩, ⟨.polynomial 30, [25, 60, 31, 71, 44, 40, 56], ⟨379, true, (1927/15625)⟩⟩, ⟨.polynomial 91, [28, 72, 12, 41, 11, 61, 57], ⟨789, true, (116589/1000000)⟩⟩, ⟨.polynomial 103, [51, 32, 59], ⟨235, false, (174077/250000)⟩⟩, ⟨.polynomial 92, [86, 49, 46], ⟨123, true, (12003/62500)⟩⟩, ⟨.polynomial 31, [13, 83, 76], ⟨25, true, (440457/1000000)⟩⟩, ⟨.polynomial 93, [42, 84, 24], ⟨35, true, (137671/250000)⟩⟩, ⟨.polynomial 104, [49, 51, 74], ⟨37, true, (5807/25000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (5807/25000)⟩, ⟨35, true, (137671/250000)⟩, ⟨25, true, (440457/1000000)⟩, ⟨123, true, (12003/62500)⟩, ⟨235, false, (174077/250000)⟩, ⟨789, true, (116589/1000000)⟩, ⟨379, true, (1927/15625)⟩, ⟨369, true, (9023/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 105, [0, 83, 6], ⟨39, true, (14019/31250)⟩⟩, ⟨.polynomial 32, [13, 87, 75], ⟨45, true, (46837/125000)⟩⟩, ⟨.polynomial 33, [87, 24, 21], ⟨15, true, (370883/1000000)⟩⟩, ⟨.polynomial 94, [25, 87, 43], ⟨16, true, (315751/1000000)⟩⟩, ⟨.polynomial 95, [19, 87, 9], ⟨89, true, (407293/1000000)⟩⟩, ⟨.polynomial 35, [84, 18, 74], ⟨257, true, (72489/200000)⟩⟩, ⟨.polynomial 36, [85, 14, 33], ⟨259, true, (433099/1000000)⟩⟩, ⟨.polynomial 96, [28, 85, 74], ⟨129, true, (289027/1000000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (289027/1000000)⟩, ⟨259, true, (433099/1000000)⟩, ⟨257, true, (72489/200000)⟩, ⟨89, true, (407293/1000000)⟩, ⟨16, true, (315751/1000000)⟩, ⟨15, true, (370883/1000000)⟩, ⟨45, true, (46837/125000)⟩, ⟨39, true, (14019/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 106, [57, 63, 37], ⟨138, false, (15467/25000)⟩⟩, ⟨.polynomial 38, [35, 50, 78], ⟨357, true, (384997/1000000)⟩⟩, ⟨.polynomial 39, [36, 17, 37], ⟨359, true, (43277/100000)⟩⟩, ⟨.polynomial 41, [86, 17, 78], ⟨139, true, (19333/62500)⟩⟩, ⟨.polynomial 42, [86, 22, 36], ⟨145, true, (191563/500000)⟩⟩, ⟨.polynomial 97, [87, 84, 40], ⟨459, true, (145713/500000)⟩⟩, ⟨.polynomial 43, [38, 82, 23], ⟨158, true, (478589/1000000)⟩⟩, ⟨.polynomial 45, [12], ⟨13, true, (370883/1000000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (370883/1000000)⟩, ⟨158, true, (478589/1000000)⟩, ⟨459, true, (145713/500000)⟩, ⟨145, true, (191563/500000)⟩, ⟨139, true, (19333/62500)⟩, ⟨359, true, (43277/100000)⟩, ⟨357, true, (384997/1000000)⟩, ⟨138, false, (15467/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [3], ⟨134, false, (308437/500000)⟩⟩, ⟨.polynomial 47, [40], ⟨135, false, (861751/1000000)⟩⟩, ⟨.polynomial 47, [56], ⟨345, false, (293837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [85, 98, 105, 35, 3, 22, 1], ⟨136, false, (27679/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,9, false⟩, [86, 99, 106, 36, 55, 13], ⟨569, true, (10643/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [86, 99, 104, 67, 33, 32, 92], ⟨467, true, (29771/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [85, 46, 65, 101, 104, 45, 99], ⟨346, true, (151937/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [86, 47, 66, 102, 55, 61], ⟨356, true, (51119/500000)⟩⟩]
def state31 : List Endpoint := [⟨356, true, (51119/500000)⟩, ⟨346, true, (151937/1000000)⟩, ⟨467, true, (29771/250000)⟩, ⟨569, true, (10643/100000)⟩, ⟨136, false, (27679/50000)⟩, ⟨345, false, (293837/1000000)⟩, ⟨135, false, (861751/1000000)⟩, ⟨134, false, (308437/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [87, 43, 45, 18, 106, 47, 101], ⟨347, true, (122177/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [73, 94, 38, 104, 64, 44], ⟨156, true, (147607/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [74, 95, 39, 105, 43, 59], ⟨568, true, (95329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [10, 99, 102, 2, 59, 52, 90], ⟨257, false, (67567/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 100, 103, 3, 51, 10], ⟨357, false, (290537/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 101, 104, 4, 67, 16], ⟨157, true, (164221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 102, 105, 5, 19, 16, 100], ⟨579, true, (87069/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 5, 73, 7, 121, 33, 120], ⟨26, true, (12861/50000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (12861/50000)⟩, ⟨579, true, (87069/500000)⟩, ⟨157, true, (164221/1000000)⟩, ⟨357, false, (290537/500000)⟩, ⟨257, false, (67567/125000)⟩, ⟨568, true, (95329/1000000)⟩, ⟨156, true, (147607/1000000)⟩, ⟨347, true, (122177/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨26, true, (12861/50000)⟩, ⟨579, true, (87069/500000)⟩, ⟨157, true, (164221/1000000)⟩, ⟨357, false, (290537/500000)⟩, ⟨257, false, (67567/125000)⟩, ⟨568, true, (95329/1000000)⟩, ⟨156, true, (147607/1000000)⟩, ⟨347, true, (122177/500000)⟩, ⟨356, true, (51119/500000)⟩, ⟨346, true, (151937/1000000)⟩, ⟨467, true, (29771/250000)⟩, ⟨569, true, (10643/100000)⟩, ⟨136, false, (27679/50000)⟩, ⟨345, false, (293837/1000000)⟩, ⟨135, false, (861751/1000000)⟩, ⟨134, false, (308437/500000)⟩, ⟨13, true, (370883/1000000)⟩, ⟨158, true, (478589/1000000)⟩, ⟨139, true, (19333/62500)⟩, ⟨357, true, (384997/1000000)⟩, ⟨138, false, (15467/25000)⟩, ⟨129, true, (289027/1000000)⟩, ⟨257, true, (72489/200000)⟩, ⟨89, true, (407293/1000000)⟩, ⟨16, true, (315751/1000000)⟩, ⟨45, true, (46837/125000)⟩, ⟨39, true, (14019/31250)⟩, ⟨35, true, (137671/250000)⟩, ⟨25, true, (440457/1000000)⟩, ⟨123, true, (12003/62500)⟩, ⟨235, false, (174077/250000)⟩, ⟨789, true, (116589/1000000)⟩, ⟨379, true, (1927/15625)⟩, ⟨269, true, (234673/1000000)⟩, ⟨146, true, (142569/1000000)⟩, ⟨247, true, (49439/200000)⟩, ⟨258, true, (219089/1000000)⟩, ⟨189, true, (35899/200000)⟩, ⟨345, true, (138249/1000000)⟩, ⟨478, true, (170447/1000000)⟩, ⟨148, true, (50809/200000)⟩, ⟨48, true, (203271/1000000)⟩, ⟨358, true, (131447/1000000)⟩, ⟨578, true, (341239/1000000)⟩, ⟨58, true, (444667/1000000)⟩, ⟨135, true, (706163/1000000)⟩, ⟨125, true, (706163/1000000)⟩, ⟨167, true, (106313/1000000)⟩, ⟨367, true, (47557/250000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 40, 42, 46, 49, 52, 55, 60, 61, 62, 63, 65, 68, 70, 71, 72, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 2, 71, 19, 86, 28, 85], ⟨27, true, (130497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [15, 3, 72, 20, 30, 47], ⟨127, true, (56403/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 67, 50, 10, 20, 68, 66], ⟨169, true, (63811/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 50, 51, 74, 19, 27], ⟨17, true, (7767/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [59, 15, 71, 74, 88, 31, 30], ⟨36, true, (367583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [60, 16, 72, 75, 46, 49, 28], ⟨68, true, (29029/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [61, 17, 73, 76, 82, 52, 27], ⟨126, true, (405567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [62, 18, 74, 77, 42, 29, 81], ⟨267, true, (90057/500000)⟩⟩]
def state33 : List Endpoint := [⟨267, true, (90057/500000)⟩, ⟨126, true, (405567/1000000)⟩, ⟨68, true, (29029/100000)⟩, ⟨36, true, (367583/1000000)⟩, ⟨17, true, (7767/62500)⟩, ⟨169, true, (63811/500000)⟩, ⟨127, true, (56403/500000)⟩, ⟨27, true, (130497/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [63, 19, 75, 78, 81, 53, 26], ⟨136, true, (413977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [64, 20, 76, 79, 16, 28, 41], ⟨367, true, (201507/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [65, 21, 77, 80, 78, 12, 74], ⟨167, true, (53457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [66, 22, 78, 81, 51, 28, 48], ⟨168, true, (50919/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [67, 23, 79, 82, 51, 55, 43], ⟨678, true, (172519/1000000)⟩⟩, ⟨.polynomial 53, [78, 2], ⟨125, true, (176691/250000)⟩⟩, ⟨.polynomial 54, [79, 3], ⟨135, true, (176691/250000)⟩⟩, ⟨.polynomial 55, [15, 97, 90], ⟨25, true, (22161/50000)⟩⟩]
def state34 : List Endpoint := [⟨25, true, (22161/50000)⟩, ⟨135, true, (176691/250000)⟩, ⟨125, true, (176691/250000)⟩, ⟨678, true, (172519/1000000)⟩, ⟨168, true, (50919/200000)⟩, ⟨167, true, (53457/500000)⟩, ⟨367, true, (201507/1000000)⟩, ⟨136, true, (413977/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [11, 98, 24], ⟨35, true, (562821/1000000)⟩⟩, ⟨.polynomial 59, [98, 13, 19], ⟨15, true, (381493/1000000)⟩⟩, ⟨.polynomial 60, [100, 12, 23], ⟨58, true, (478619/1000000)⟩⟩, ⟨.polynomial 61, [100, 98, 20], ⟨59, true, (180069/500000)⟩⟩, ⟨.polynomial 62, [16, 100, 9], ⟨16, true, (162093/500000)⟩⟩, ⟨.polynomial 107, [56, 19, 89], ⟨124, true, (453001/1000000)⟩⟩, ⟨.polynomial 63, [97, 14, 87], ⟨257, true, (183057/500000)⟩⟩, ⟨.polynomial 98, [98, 56, 34], ⟨259, true, (434103/1000000)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (434103/1000000)⟩, ⟨257, true, (183057/500000)⟩, ⟨124, true, (453001/1000000)⟩, ⟨16, true, (162093/500000)⟩, ⟨59, true, (180069/500000)⟩, ⟨58, true, (478619/1000000)⟩, ⟨15, true, (381493/1000000)⟩, ⟨35, true, (562821/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 99, [22, 98, 88], ⟨129, true, (149403/500000)⟩⟩, ⟨.polynomial 64, [95, 59, 31], ⟨145, true, (47897/125000)⟩⟩, ⟨.polynomial 65, [96, 36, 91], ⟨457, true, (76271/250000)⟩⟩, ⟨.polynomial 66, [33, 32, 15], ⟨158, true, (497531/1000000)⟩⟩, ⟨.polynomial 67, [93, 33, 15], ⟨578, true, (22553/62500)⟩⟩, ⟨.polynomial 71, [107, 14, 58, 67, 44], ⟨235, true, (18699/125000)⟩⟩, ⟨.polynomial 108, [59, 102, 107, 103, 50], ⟨234, true, (93601/1000000)⟩⟩, ⟨.polynomial 2, [60, 73, 108, 16, 61], ⟨138, true, (2613/20000)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (2613/20000)⟩, ⟨234, true, (93601/1000000)⟩, ⟨235, true, (18699/125000)⟩, ⟨578, true, (22553/62500)⟩, ⟨158, true, (497531/1000000)⟩, ⟨457, true, (76271/250000)⟩, ⟨145, true, (47897/125000)⟩, ⟨129, true, (149403/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨138, true, (2613/20000)⟩, ⟨234, true, (93601/1000000)⟩, ⟨235, true, (18699/125000)⟩, ⟨578, true, (22553/62500)⟩, ⟨158, true, (497531/1000000)⟩, ⟨457, true, (76271/250000)⟩, ⟨145, true, (47897/125000)⟩, ⟨129, true, (149403/500000)⟩, ⟨259, true, (434103/1000000)⟩, ⟨257, true, (183057/500000)⟩, ⟨124, true, (453001/1000000)⟩, ⟨16, true, (162093/500000)⟩, ⟨59, true, (180069/500000)⟩, ⟨58, true, (478619/1000000)⟩, ⟨15, true, (381493/1000000)⟩, ⟨35, true, (562821/1000000)⟩, ⟨25, true, (22161/50000)⟩, ⟨135, true, (176691/250000)⟩, ⟨125, true, (176691/250000)⟩, ⟨678, true, (172519/1000000)⟩, ⟨168, true, (50919/200000)⟩, ⟨167, true, (53457/500000)⟩, ⟨367, true, (201507/1000000)⟩, ⟨136, true, (413977/1000000)⟩, ⟨126, true, (405567/1000000)⟩, ⟨68, true, (29029/100000)⟩, ⟨36, true, (367583/1000000)⟩, ⟨169, true, (63811/500000)⟩, ⟨27, true, (130497/1000000)⟩, ⟨579, true, (87069/500000)⟩, ⟨157, true, (164221/1000000)⟩, ⟨357, false, (290537/500000)⟩, ⟨257, false, (67567/125000)⟩, ⟨156, true, (147607/1000000)⟩, ⟨347, true, (122177/500000)⟩, ⟨346, true, (151937/1000000)⟩, ⟨136, false, (27679/50000)⟩, ⟨345, false, (293837/1000000)⟩, ⟨135, false, (861751/1000000)⟩, ⟨134, false, (308437/500000)⟩, ⟨13, true, (370883/1000000)⟩, ⟨45, true, (46837/125000)⟩, ⟨123, true, (12003/62500)⟩, ⟨146, true, (142569/1000000)⟩, ⟨258, true, (219089/1000000)⟩, ⟨345, true, (138249/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 34, 35, 36, 38, 39, 41, 44, 45, 46, 47, 48, 57, 61, 66, 68, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 113, 114, 115, 116, 117, 118] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 72, [45, 0, 69, 17, 39], ⟨358, true, (16979/125000)⟩⟩, ⟨.polynomial 3, [79, 67, 42, 70, 38], ⟨48, true, (208127/1000000)⟩⟩, ⟨.polynomial 4, [72, 68, 71, 8, 39], ⟨148, true, (64393/250000)⟩⟩, ⟨.polynomial 73, [37, 69, 72, 8, 40], ⟨478, true, (86949/500000)⟩⟩, ⟨.polynomial 74, [80, 12, 16, 76, 64], ⟨569, true, (107049/1000000)⟩⟩, ⟨.polynomial 109, [7, 11, 23, 50, 43], ⟨245, true, (1799/10000)⟩⟩, ⟨.polynomial 8, [8, 39, 78, 23, 63], ⟨356, true, (104619/1000000)⟩⟩, ⟨.polynomial 75, [25, 69, 79, 37, 39], ⟨156, true, (74927/500000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (74927/500000)⟩, ⟨356, true, (104619/1000000)⟩, ⟨245, true, (1799/10000)⟩, ⟨569, true, (107049/1000000)⟩, ⟨478, true, (86949/500000)⟩, ⟨148, true, (64393/250000)⟩, ⟨48, true, (208127/1000000)⟩, ⟨358, true, (16979/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 110, [80, 11, 52, 70, 40], ⟨568, true, (49889/500000)⟩⟩, ⟨.polynomial 76, [26, 75, 8, 15, 60], ⟨345, true, (141369/1000000)⟩⟩, ⟨.polynomial 77, [50, 31, 21, 78, 46], ⟨17, true, (126091/1000000)⟩⟩, ⟨.polynomial 78, [53, 41, 29, 79, 49], ⟨127, true, (112871/1000000)⟩⟩, ⟨.polynomial 79, [54, 16, 30, 12, 50], ⟨128, true, (218031/1000000)⟩⟩, ⟨.polynomial 80, [0, 76, 20, 17, 70], ⟨189, true, (100641/500000)⟩⟩, ⟨.polynomial 81, [31, 79, 82, 20, 53], ⟨157, true, (164319/1000000)⟩⟩, ⟨.polynomial 101, [33, 92, 19, 95, 59, 55, 73], ⟨128, true, (220487/1000000)⟩⟩]
def state38 : List Endpoint := [⟨128, true, (220487/1000000)⟩, ⟨157, true, (164319/1000000)⟩, ⟨189, true, (100641/500000)⟩, ⟨128, true, (218031/1000000)⟩, ⟨127, true, (112871/1000000)⟩, ⟨17, true, (126091/1000000)⟩, ⟨345, true, (141369/1000000)⟩, ⟨568, true, (49889/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 84, [34, 85, 20, 17, 0, 6, 55], ⟨258, true, (232573/1000000)⟩⟩, ⟨.polynomial 85, [33, 40, 89, 57, 93, 59, 55], ⟨26, true, (27367/100000)⟩⟩, ⟨.polynomial 111, [94, 86, 80, 58, 93, 41, 56], ⟨67, true, (47369/500000)⟩⟩, ⟨.polynomial 86, [94, 19, 22, 59, 32, 87, 57], ⟨78, true, (44211/200000)⟩⟩, ⟨.polynomial 18, [14, 88, 25, 62, 29, 90, 58], ⟨247, true, (6759/25000)⟩⟩, ⟨.polynomial 20, [93, 86, 83, 31, 30, 64, 74], ⟨267, true, (90429/500000)⟩⟩, ⟨.polynomial 112, [37, 65, 36, 57, 62, 89, 60], ⟨46, true, (200401/1000000)⟩⟩, ⟨.polynomial 102, [25, 66, 41, 58, 65, 90, 61], ⟨246, true, (34017/200000)⟩⟩]
def state39 : List Endpoint := [⟨246, true, (34017/200000)⟩, ⟨46, true, (200401/1000000)⟩, ⟨267, true, (90429/500000)⟩, ⟨247, true, (6759/25000)⟩, ⟨78, true, (44211/200000)⟩, ⟨67, true, (47369/500000)⟩, ⟨26, true, (27367/100000)⟩, ⟨258, true, (232573/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [42, 88, 87, 0, 31, 91, 80], ⟨146, true, (72601/500000)⟩⟩, ⟨.polynomial 113, [67, 28, 25, 34, 98, 10, 56], ⟨128, true, (227879/1000000)⟩⟩, ⟨.polynomial 28, [20, 53, 44, 90, 36, 21, 79], ⟨269, true, (240937/1000000)⟩⟩, ⟨.polynomial 29, [17, 54, 44, 91, 97, 22, 80], ⟨369, true, (3564/15625)⟩⟩, ⟨.polynomial 30, [30, 89, 45, 99, 70, 57, 85], ⟨379, true, (134731/1000000)⟩⟩, ⟨.polynomial 91, [33, 100, 3, 58, 12, 90, 86], ⟨789, true, (8011/62500)⟩⟩, ⟨.polynomial 103, [80, 46, 88], ⟨235, false, (27291/40000)⟩⟩, ⟨.polynomial 92, [111, 78, 71], ⟨123, true, (214883/1000000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (214883/1000000)⟩, ⟨235, false, (27291/40000)⟩, ⟨789, true, (8011/62500)⟩, ⟨379, true, (134731/1000000)⟩, ⟨369, true, (3564/15625)⟩, ⟨269, true, (240937/1000000)⟩, ⟨128, true, (227879/1000000)⟩, ⟨146, true, (72601/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨123, true, (214883/1000000)⟩, ⟨235, false, (27291/40000)⟩, ⟨789, true, (8011/62500)⟩, ⟨379, true, (134731/1000000)⟩, ⟨369, true, (3564/15625)⟩, ⟨269, true, (240937/1000000)⟩, ⟨146, true, (72601/500000)⟩, ⟨246, true, (34017/200000)⟩, ⟨46, true, (200401/1000000)⟩, ⟨267, true, (90429/500000)⟩, ⟨247, true, (6759/25000)⟩, ⟨78, true, (44211/200000)⟩, ⟨67, true, (47369/500000)⟩, ⟨26, true, (27367/100000)⟩, ⟨258, true, (232573/1000000)⟩, ⟨157, true, (164319/1000000)⟩, ⟨189, true, (100641/500000)⟩, ⟨127, true, (112871/1000000)⟩, ⟨17, true, (126091/1000000)⟩, ⟨345, true, (141369/1000000)⟩, ⟨568, true, (49889/500000)⟩, ⟨156, true, (74927/500000)⟩, ⟨356, true, (104619/1000000)⟩, ⟨245, true, (1799/10000)⟩, ⟨569, true, (107049/1000000)⟩, ⟨478, true, (86949/500000)⟩, ⟨148, true, (64393/250000)⟩, ⟨48, true, (208127/1000000)⟩, ⟨358, true, (16979/125000)⟩, ⟨234, true, (93601/1000000)⟩, ⟨235, true, (18699/125000)⟩, ⟨59, true, (180069/500000)⟩, ⟨135, true, (176691/250000)⟩, ⟨125, true, (176691/250000)⟩, ⟨678, true, (172519/1000000)⟩, ⟨168, true, (50919/200000)⟩, ⟨167, true, (53457/500000)⟩, ⟨367, true, (201507/1000000)⟩, ⟨126, true, (405567/1000000)⟩, ⟨68, true, (29029/100000)⟩, ⟨36, true, (367583/1000000)⟩, ⟨27, true, (130497/1000000)⟩, ⟨257, false, (67567/125000)⟩, ⟨134, false, (308437/500000)⟩, ⟨13, true, (370883/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 44, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 64, 71, 72, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [13, 75, 71], ⟨25, true, (45967/100000)⟩⟩, ⟨.polynomial 93, [41, 76, 23], ⟨35, true, (282601/500000)⟩⟩, ⟨.polynomial 104, [46, 47, 69], ⟨37, true, (51023/200000)⟩⟩, ⟨.polynomial 105, [0, 76, 6], ⟨39, true, (241423/500000)⟩⟩, ⟨.polynomial 32, [12, 79, 70], ⟨45, true, (386401/1000000)⟩⟩, ⟨.polynomial 33, [79, 23, 20], ⟨15, true, (38341/100000)⟩⟩, ⟨.polynomial 34, [81, 45, 26], ⟨58, true, (120767/250000)⟩⟩, ⟨.polynomial 94, [25, 19, 43], ⟨16, true, (327743/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (327743/1000000)⟩, ⟨58, true, (120767/250000)⟩, ⟨15, true, (38341/100000)⟩, ⟨45, true, (386401/1000000)⟩, ⟨39, true, (241423/500000)⟩, ⟨37, true, (51023/200000)⟩, ⟨35, true, (282601/500000)⟩, ⟨25, true, (45967/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 95, [19, 81, 10], ⟨89, true, (442231/1000000)⟩⟩, ⟨.polynomial 114, [19, 26, 73], ⟨124, true, (476231/1000000)⟩⟩, ⟨.polynomial 35, [81, 19, 71], ⟨257, true, (183429/500000)⟩⟩, ⟨.polynomial 36, [82, 16, 35], ⟨259, true, (220493/500000)⟩⟩, ⟨.polynomial 96, [29, 82, 72], ⟨129, true, (298871/1000000)⟩⟩, ⟨.polynomial 106, [56, 61, 39], ⟨138, false, (304151/500000)⟩⟩, ⟨.polynomial 38, [36, 51, 75], ⟨357, true, (199563/500000)⟩⟩, ⟨.polynomial 39, [37, 19, 39], ⟨359, true, (109941/250000)⟩⟩]
def state42 : List Endpoint := [⟨359, true, (109941/250000)⟩, ⟨357, true, (199563/500000)⟩, ⟨138, false, (304151/500000)⟩, ⟨129, true, (298871/1000000)⟩, ⟨259, true, (220493/500000)⟩, ⟨257, true, (183429/500000)⟩, ⟨124, true, (476231/1000000)⟩, ⟨89, true, (442231/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 41, [83, 19, 76], ⟨139, true, (320731/1000000)⟩⟩, ⟨.polynomial 42, [83, 23, 38], ⟨145, true, (48507/125000)⟩⟩, ⟨.polynomial 97, [84, 81, 42], ⟨459, true, (293049/1000000)⟩⟩, ⟨.polynomial 43, [40, 39, 54], ⟨158, true, (504227/1000000)⟩⟩, ⟨.polynomial 44, [81, 40, 54], ⟨578, true, (365297/1000000)⟩⟩, ⟨.polynomial 45, [15], ⟨13, true, (38341/100000)⟩⟩, ⟨.polynomial 46, [4], ⟨134, false, (76493/125000)⟩⟩, ⟨.polynomial 47, [42], ⟨135, false, (858631/1000000)⟩⟩]
def state43 : List Endpoint := [⟨135, false, (858631/1000000)⟩, ⟨134, false, (76493/125000)⟩, ⟨13, true, (38341/100000)⟩, ⟨578, true, (365297/1000000)⟩, ⟨158, true, (504227/1000000)⟩, ⟨459, true, (293049/1000000)⟩, ⟨145, true, (48507/125000)⟩, ⟨139, true, (320731/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [56], ⟨345, false, (73309/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [84, 96, 100, 38, 3, 25, 1], ⟨136, false, (109307/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,9, false⟩, [85, 97, 101, 39, 57, 14], ⟨569, true, (107977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [85, 97, 100, 68, 35, 34, 90], ⟨467, true, (15351/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [84, 49, 66, 99, 57, 47, 97], ⟨346, true, (77013/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [85, 50, 67, 100, 59, 61], ⟨356, true, (105019/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [86, 45, 47, 19, 59, 49, 99], ⟨347, true, (247337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [73, 92, 40, 102, 64, 46], ⟨156, true, (149871/1000000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (149871/1000000)⟩, ⟨347, true, (247337/1000000)⟩, ⟨356, true, (105019/1000000)⟩, ⟨346, true, (77013/500000)⟩, ⟨467, true, (15351/125000)⟩, ⟨569, true, (107977/1000000)⟩, ⟨136, false, (109307/200000)⟩, ⟨345, false, (73309/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [74, 93, 41, 103, 46, 11], ⟨568, true, (6429/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [10, 97, 100, 2, 63, 56, 89], ⟨257, false, (267071/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 98, 101, 3, 53, 10], ⟨357, false, (576167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 99, 102, 4, 67, 17], ⟨157, true, (10399/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 100, 103, 5, 20, 17, 98], ⟨579, true, (176101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 1, 104, 22, 115, 36, 114], ⟨27, true, (66357/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [14, 2, 105, 23, 38, 71], ⟨127, true, (11819/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 100, 76, 9, 22, 101, 99], ⟨169, true, (64879/500000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (64879/500000)⟩, ⟨127, true, (11819/100000)⟩, ⟨27, true, (66357/500000)⟩, ⟨579, true, (176101/1000000)⟩, ⟨157, true, (10399/62500)⟩, ⟨357, false, (576167/1000000)⟩, ⟨257, false, (267071/500000)⟩, ⟨568, true, (6429/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 76, 77, 107, 18, 32], ⟨17, true, (32693/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [92, 14, 104, 107, 117, 39, 37], ⟨36, true, (94277/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [93, 15, 105, 108, 69, 35, 33], ⟨68, true, (38447/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [94, 16, 106, 109, 33, 76, 30], ⟨126, true, (418789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [95, 17, 107, 110, 54, 33, 114], ⟨267, true, (46683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [96, 18, 108, 111, 114, 77, 28], ⟨136, true, (421077/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [97, 19, 109, 112, 15, 31, 49], ⟨367, true, (105963/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [98, 20, 110, 113, 111, 11, 107], ⟨167, true, (13417/125000)⟩⟩]
def state46 : List Endpoint := [⟨167, true, (13417/125000)⟩, ⟨367, true, (105963/500000)⟩, ⟨136, true, (421077/1000000)⟩, ⟨267, true, (46683/250000)⟩, ⟨126, true, (418789/1000000)⟩, ⟨68, true, (38447/125000)⟩, ⟨36, true, (94277/250000)⟩, ⟨17, true, (32693/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨167, true, (13417/125000)⟩, ⟨367, true, (105963/500000)⟩, ⟨136, true, (421077/1000000)⟩, ⟨267, true, (46683/250000)⟩, ⟨126, true, (418789/1000000)⟩, ⟨68, true, (38447/125000)⟩, ⟨36, true, (94277/250000)⟩, ⟨17, true, (32693/250000)⟩, ⟨169, true, (64879/500000)⟩, ⟨127, true, (11819/100000)⟩, ⟨27, true, (66357/500000)⟩, ⟨579, true, (176101/1000000)⟩, ⟨157, true, (10399/62500)⟩, ⟨357, false, (576167/1000000)⟩, ⟨257, false, (267071/500000)⟩, ⟨568, true, (6429/62500)⟩, ⟨156, true, (149871/1000000)⟩, ⟨347, true, (247337/1000000)⟩, ⟨356, true, (105019/1000000)⟩, ⟨346, true, (77013/500000)⟩, ⟨467, true, (15351/125000)⟩, ⟨569, true, (107977/1000000)⟩, ⟨136, false, (109307/200000)⟩, ⟨345, false, (73309/250000)⟩, ⟨135, false, (858631/1000000)⟩, ⟨134, false, (76493/125000)⟩, ⟨13, true, (38341/100000)⟩, ⟨578, true, (365297/1000000)⟩, ⟨158, true, (504227/1000000)⟩, ⟨138, false, (304151/500000)⟩, ⟨45, true, (386401/1000000)⟩, ⟨25, true, (45967/100000)⟩, ⟨123, true, (214883/1000000)⟩, ⟨235, false, (27291/40000)⟩, ⟨789, true, (8011/62500)⟩, ⟨269, true, (240937/1000000)⟩, ⟨146, true, (72601/500000)⟩, ⟨247, true, (6759/25000)⟩, ⟨67, true, (47369/500000)⟩, ⟨258, true, (232573/1000000)⟩, ⟨189, true, (100641/500000)⟩, ⟨345, true, (141369/1000000)⟩, ⟨478, true, (86949/500000)⟩, ⟨148, true, (64393/250000)⟩, ⟨358, true, (16979/125000)⟩, ⟨234, true, (93601/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 43, 47, 48, 49, 50, 53, 54, 58, 60, 62, 64, 67, 73, 74, 76, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [52, 21, 64, 67, 43, 28, 40], ⟨168, true, (54647/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [53, 22, 65, 68, 43, 28, 35], ⟨678, true, (23109/125000)⟩⟩, ⟨.polynomial 53, [64, 2], ⟨125, true, (353593/500000)⟩⟩, ⟨.polynomial 54, [65, 3], ⟨135, true, (353593/500000)⟩⟩, ⟨.polynomial 57, [10, 79, 22], ⟨35, true, (575127/1000000)⟩⟩, ⟨.polynomial 59, [79, 12, 17], ⟨15, true, (97539/250000)⟩⟩, ⟨.polynomial 60, [81, 11, 21], ⟨58, true, (6293/12500)⟩⟩, ⟨.polynomial 61, [81, 80, 18], ⟨59, true, (362101/1000000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (362101/1000000)⟩, ⟨58, true, (6293/12500)⟩, ⟨15, true, (97539/250000)⟩, ⟨35, true, (575127/1000000)⟩, ⟨135, true, (353593/500000)⟩, ⟨125, true, (353593/500000)⟩, ⟨678, true, (23109/125000)⟩, ⟨168, true, (54647/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [15, 46, 8], ⟨16, true, (166423/500000)⟩⟩, ⟨.polynomial 107, [46, 18, 74], ⟨124, true, (9631/20000)⟩⟩, ⟨.polynomial 63, [81, 13, 72], ⟨257, true, (93183/250000)⟩⟩, ⟨.polynomial 98, [82, 46, 32], ⟨259, true, (220957/500000)⟩⟩, ⟨.polynomial 99, [21, 82, 73], ⟨129, true, (30419/100000)⟩⟩, ⟨.polynomial 115, [30, 81, 78], ⟨134, true, (433337/1000000)⟩⟩, ⟨.polynomial 64, [81, 50, 30], ⟨145, true, (388073/1000000)⟩⟩, ⟨.polynomial 65, [82, 35, 77], ⟨457, true, (38601/125000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (38601/125000)⟩, ⟨145, true, (388073/1000000)⟩, ⟨134, true, (433337/1000000)⟩, ⟨129, true, (30419/100000)⟩, ⟨259, true, (220957/500000)⟩, ⟨257, true, (93183/250000)⟩, ⟨124, true, (9631/20000)⟩, ⟨16, true, (166423/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [32, 31, 15], ⟨158, true, (52597/100000)⟩⟩, ⟨.polynomial 67, [79, 32, 15], ⟨578, true, (5949/15625)⟩⟩, ⟨.polynomial 71, [63, 14, 50, 59, 43], ⟨235, true, (15781/100000)⟩⟩, ⟨.polynomial 108, [51, 88, 91, 5, 48], ⟨234, true, (49551/500000)⟩⟩, ⟨.polynomial 2, [52, 64, 92, 16, 53], ⟨138, true, (5567/40000)⟩⟩, ⟨.polynomial 72, [62, 0, 90, 17, 46], ⟨358, true, (69813/500000)⟩⟩, ⟨.polynomial 3, [98, 88, 52, 91, 45], ⟨48, true, (106133/500000)⟩⟩, ⟨.polynomial 4, [9, 89, 92, 8, 46], ⟨148, true, (26051/100000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (26051/100000)⟩, ⟨48, true, (106133/500000)⟩, ⟨358, true, (69813/500000)⟩, ⟨138, true, (5567/40000)⟩, ⟨234, true, (49551/500000)⟩, ⟨235, true, (15781/100000)⟩, ⟨578, true, (5949/15625)⟩, ⟨158, true, (52597/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 73, [41, 90, 93, 8, 47], ⟨478, true, (176381/1000000)⟩⟩, ⟨.polynomial 74, [100, 13, 17, 96, 85], ⟨569, true, (108367/1000000)⟩⟩, ⟨.polynomial 109, [7, 11, 23, 67, 50], ⟨245, true, (187759/1000000)⟩⟩, ⟨.polynomial 8, [8, 43, 98, 23, 84], ⟨356, true, (13317/125000)⟩⟩, ⟨.polynomial 75, [25, 90, 99, 40, 42], ⟨156, true, (76049/500000)⟩⟩, ⟨.polynomial 110, [100, 11, 68, 91, 43], ⟨568, true, (106783/1000000)⟩⟩, ⟨.polynomial 76, [26, 96, 8, 15, 81], ⟨345, true, (71991/500000)⟩⟩, ⟨.polynomial 77, [57, 31, 22, 99, 53], ⟨17, true, (131937/1000000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (131937/1000000)⟩, ⟨345, true, (71991/500000)⟩, ⟨568, true, (106783/1000000)⟩, ⟨156, true, (76049/500000)⟩, ⟨356, true, (13317/125000)⟩, ⟨245, true, (187759/1000000)⟩, ⟨569, true, (108367/1000000)⟩, ⟨478, true, (176381/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [64, 44, 29, 100, 56], ⟨127, true, (29559/250000)⟩⟩, ⟨.polynomial 79, [65, 16, 30, 12, 57], ⟨128, true, (246257/1000000)⟩⟩, ⟨.polynomial 80, [0, 97, 21, 17, 91], ⟨189, true, (54477/250000)⟩⟩, ⟨.polynomial 81, [31, 100, 103, 20, 60], ⟨157, true, (166451/1000000)⟩⟩, ⟨.polynomial 84, [33, 105, 19, 16, 2, 5, 61], ⟨258, true, (125297/500000)⟩⟩, ⟨.polynomial 85, [68, 39, 108, 63, 112, 69, 61], ⟨26, true, (145113/500000)⟩⟩, ⟨.polynomial 116, [68, 106, 22, 64, 112, 24, 62], ⟨47, true, (226681/1000000)⟩⟩, ⟨.polynomial 111, [114, 107, 101, 65, 113, 41, 63], ⟨67, true, (12151/125000)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (12151/125000)⟩, ⟨47, true, (226681/1000000)⟩, ⟨26, true, (145113/500000)⟩, ⟨258, true, (125297/500000)⟩, ⟨157, true, (166451/1000000)⟩, ⟨189, true, (54477/250000)⟩, ⟨128, true, (246257/1000000)⟩, ⟨127, true, (29559/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨67, true, (12151/125000)⟩, ⟨47, true, (226681/1000000)⟩, ⟨26, true, (145113/500000)⟩, ⟨258, true, (125297/500000)⟩, ⟨157, true, (166451/1000000)⟩, ⟨189, true, (54477/250000)⟩, ⟨127, true, (29559/250000)⟩, ⟨17, true, (131937/1000000)⟩, ⟨345, true, (71991/500000)⟩, ⟨568, true, (106783/1000000)⟩, ⟨156, true, (76049/500000)⟩, ⟨356, true, (13317/125000)⟩, ⟨245, true, (187759/1000000)⟩, ⟨569, true, (108367/1000000)⟩, ⟨478, true, (176381/1000000)⟩, ⟨148, true, (26051/100000)⟩, ⟨48, true, (106133/500000)⟩, ⟨358, true, (69813/500000)⟩, ⟨138, true, (5567/40000)⟩, ⟨234, true, (49551/500000)⟩, ⟨235, true, (15781/100000)⟩, ⟨578, true, (5949/15625)⟩, ⟨158, true, (52597/100000)⟩, ⟨457, true, (38601/125000)⟩, ⟨134, true, (433337/1000000)⟩, ⟨129, true, (30419/100000)⟩, ⟨257, true, (93183/250000)⟩, ⟨124, true, (9631/20000)⟩, ⟨59, true, (362101/1000000)⟩, ⟨58, true, (6293/12500)⟩, ⟨15, true, (97539/250000)⟩, ⟨35, true, (575127/1000000)⟩, ⟨135, true, (353593/500000)⟩, ⟨125, true, (353593/500000)⟩, ⟨678, true, (23109/125000)⟩, ⟨168, true, (54647/200000)⟩, ⟨167, true, (13417/125000)⟩, ⟨367, true, (105963/500000)⟩, ⟨126, true, (418789/1000000)⟩, ⟨68, true, (38447/125000)⟩, ⟨36, true, (94277/250000)⟩, ⟨169, true, (64879/500000)⟩, ⟨27, true, (66357/500000)⟩, ⟨579, true, (176101/1000000)⟩, ⟨357, false, (576167/1000000)⟩, ⟨257, false, (267071/500000)⟩, ⟨346, true, (77013/500000)⟩, ⟨135, false, (858631/1000000)⟩, ⟨134, false, (76493/125000)⟩, ⟨13, true, (38341/100000)⟩, ⟨25, true, (45967/100000)⟩, ⟨123, true, (214883/1000000)⟩, ⟨146, true, (72601/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 48, 50, 51, 53, 54, 59, 64, 65, 66, 71, 72, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 86, [81, 18, 21, 49, 29, 75, 47], ⟨78, true, (47923/200000)⟩⟩, ⟨.polynomial 18, [13, 76, 24, 52, 27, 25, 48], ⟨247, true, (285731/1000000)⟩⟩, ⟨.polynomial 20, [80, 74, 71, 29, 28, 54, 62], ⟨267, true, (94451/500000)⟩⟩, ⟨.polynomial 112, [34, 55, 33, 49, 52, 77, 50], ⟨46, true, (8351/40000)⟩⟩, ⟨.polynomial 102, [24, 56, 37, 50, 55, 78, 51], ⟨246, true, (8841/50000)⟩⟩, ⟨.polynomial 22, [38, 76, 75, 0, 30, 79, 68], ⟨146, true, (146751/1000000)⟩⟩, ⟨.polynomial 113, [57, 27, 24, 32, 85, 10, 50], ⟨128, true, (129449/500000)⟩⟩, ⟨.polynomial 28, [19, 48, 40, 78, 34, 20, 67], ⟨269, true, (49991/200000)⟩⟩]
def state52 : List Endpoint := [⟨269, true, (49991/200000)⟩, ⟨128, true, (129449/500000)⟩, ⟨146, true, (146751/1000000)⟩, ⟨246, true, (8841/50000)⟩, ⟨46, true, (8351/40000)⟩, ⟨267, true, (94451/500000)⟩, ⟨247, true, (285731/1000000)⟩, ⟨78, true, (47923/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [16, 49, 40, 79, 32, 21, 68], ⟨369, true, (115401/500000)⟩⟩, ⟨.polynomial 30, [29, 77, 41, 86, 60, 52, 73], ⟨379, true, (2202/15625)⟩⟩, ⟨.polynomial 91, [32, 87, 3, 53, 13, 78, 74], ⟨789, true, (28073/200000)⟩⟩, ⟨.polynomial 103, [68, 61, 76], ⟨235, false, (26633/40000)⟩⟩, ⟨.polynomial 92, [97, 66, 61], ⟨123, true, (22741/100000)⟩⟩, ⟨.polynomial 31, [15, 95, 91], ⟨25, true, (238113/500000)⟩⟩, ⟨.polynomial 93, [54, 96, 25], ⟨35, true, (144161/250000)⟩⟩, ⟨.polynomial 104, [64, 68, 90], ⟨37, true, (133821/500000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (133821/500000)⟩, ⟨35, true, (144161/250000)⟩, ⟨25, true, (238113/500000)⟩, ⟨123, true, (22741/100000)⟩, ⟨235, false, (26633/40000)⟩, ⟨789, true, (28073/200000)⟩, ⟨379, true, (2202/15625)⟩, ⟨369, true, (115401/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 105, [0, 96, 6], ⟨39, true, (50157/100000)⟩⟩, ⟨.polynomial 32, [13, 99, 91], ⟨45, true, (15791/40000)⟩⟩, ⟨.polynomial 33, [99, 25, 22], ⟨15, true, (97847/250000)⟩⟩, ⟨.polynomial 34, [101, 58, 28], ⟨58, true, (507359/1000000)⟩⟩, ⟨.polynomial 94, [27, 20, 56], ⟨16, true, (336481/1000000)⟩⟩, ⟨.polynomial 95, [20, 101, 10], ⟨89, true, (23649/50000)⟩⟩, ⟨.polynomial 114, [20, 28, 94], ⟨124, true, (496967/1000000)⟩⟩, ⟨.polynomial 35, [101, 20, 92], ⟨257, true, (187451/500000)⟩⟩]
def state54 : List Endpoint := [⟨257, true, (187451/500000)⟩, ⟨124, true, (496967/1000000)⟩, ⟨89, true, (23649/50000)⟩, ⟨16, true, (336481/1000000)⟩, ⟨58, true, (507359/1000000)⟩, ⟨15, true, (97847/250000)⟩, ⟨45, true, (15791/40000)⟩, ⟨39, true, (50157/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 36, [102, 16, 37], ⟨259, true, (225661/500000)⟩⟩, ⟨.polynomial 96, [31, 102, 93], ⟨129, true, (76059/250000)⟩⟩, ⟨.polynomial 106, [74, 82, 41], ⟨138, false, (300217/500000)⟩⟩, ⟨.polynomial 38, [38, 64, 96], ⟨357, true, (205731/500000)⟩⟩, ⟨.polynomial 39, [39, 19, 41], ⟨359, true, (89141/200000)⟩⟩, ⟨.polynomial 41, [104, 19, 97], ⟨139, true, (20433/62500)⟩⟩, ⟨.polynomial 42, [104, 24, 40], ⟨145, true, (391849/1000000)⟩⟩, ⟨.polynomial 97, [105, 102, 44], ⟨459, true, (294367/1000000)⟩⟩]
def state55 : List Endpoint := [⟨459, true, (294367/1000000)⟩, ⟨145, true, (391849/1000000)⟩, ⟨139, true, (20433/62500)⟩, ⟨359, true, (89141/200000)⟩, ⟨357, true, (205731/500000)⟩, ⟨138, false, (300217/500000)⟩, ⟨129, true, (76059/250000)⟩, ⟨259, true, (225661/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 43, [42, 41, 67], ⟨158, true, (133029/250000)⟩⟩, ⟨.polynomial 44, [102, 42, 67], ⟨578, true, (76931/200000)⟩⟩, ⟨.polynomial 45, [15], ⟨13, true, (97847/250000)⟩⟩, ⟨.polynomial 46, [4], ⟨134, false, (608151/1000000)⟩⟩, ⟨.polynomial 46, [60], ⟨145, false, (566663/1000000)⟩⟩, ⟨.polynomial 47, [45], ⟨135, false, (428009/500000)⟩⟩, ⟨.polynomial 47, [70], ⟨345, false, (146407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [106, 117, 121, 41, 4, 26, 1], ⟨136, false, (541863/1000000)⟩⟩]
def state56 : List Endpoint := [⟨136, false, (541863/1000000)⟩, ⟨345, false, (146407/500000)⟩, ⟨135, false, (428009/500000)⟩, ⟨145, false, (566663/1000000)⟩, ⟨134, false, (608151/1000000)⟩, ⟨13, true, (97847/250000)⟩, ⟨578, true, (76931/200000)⟩, ⟨158, true, (133029/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨136, false, (541863/1000000)⟩, ⟨345, false, (146407/500000)⟩, ⟨135, false, (428009/500000)⟩, ⟨145, false, (566663/1000000)⟩, ⟨134, false, (608151/1000000)⟩, ⟨13, true, (97847/250000)⟩, ⟨578, true, (76931/200000)⟩, ⟨158, true, (133029/250000)⟩, ⟨459, true, (294367/1000000)⟩, ⟨145, true, (391849/1000000)⟩, ⟨139, true, (20433/62500)⟩, ⟨359, true, (89141/200000)⟩, ⟨357, true, (205731/500000)⟩, ⟨138, false, (300217/500000)⟩, ⟨129, true, (76059/250000)⟩, ⟨259, true, (225661/500000)⟩, ⟨257, true, (187451/500000)⟩, ⟨124, true, (496967/1000000)⟩, ⟨89, true, (23649/50000)⟩, ⟨16, true, (336481/1000000)⟩, ⟨58, true, (507359/1000000)⟩, ⟨45, true, (15791/40000)⟩, ⟨39, true, (50157/100000)⟩, ⟨35, true, (144161/250000)⟩, ⟨25, true, (238113/500000)⟩, ⟨123, true, (22741/100000)⟩, ⟨235, false, (26633/40000)⟩, ⟨789, true, (28073/200000)⟩, ⟨379, true, (2202/15625)⟩, ⟨269, true, (49991/200000)⟩, ⟨146, true, (146751/1000000)⟩, ⟨246, true, (8841/50000)⟩, ⟨46, true, (8351/40000)⟩, ⟨267, true, (94451/500000)⟩, ⟨247, true, (285731/1000000)⟩, ⟨67, true, (12151/125000)⟩, ⟨47, true, (226681/1000000)⟩, ⟨26, true, (145113/500000)⟩, ⟨258, true, (125297/500000)⟩, ⟨157, true, (166451/1000000)⟩, ⟨189, true, (54477/250000)⟩, ⟨127, true, (29559/250000)⟩, ⟨345, true, (71991/500000)⟩, ⟨156, true, (76049/500000)⟩, ⟨245, true, (187759/1000000)⟩, ⟨478, true, (176381/1000000)⟩, ⟨148, true, (26051/100000)⟩, ⟨48, true, (106133/500000)⟩, ⟨358, true, (69813/500000)⟩, ⟨234, true, (49551/500000)⟩, ⟨235, true, (15781/100000)⟩, ⟨134, true, (433337/1000000)⟩, ⟨59, true, (362101/1000000)⟩, ⟨135, true, (353593/500000)⟩, ⟨125, true, (353593/500000)⟩, ⟨167, true, (13417/125000)⟩, ⟨367, true, (105963/500000)⟩, ⟨126, true, (418789/1000000)⟩, ⟨27, true, (66357/500000)⟩, ⟨257, false, (267071/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 50, 52, 54, 55, 56, 57, 59, 60, 64, 68, 72, 73, 76, 77, 78, 82, 85, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 5,9, false⟩, [73, 84, 88, 37, 52, 15], ⟨569, true, (21927/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [73, 84, 87, 59, 33, 32, 78], ⟨467, true, (125249/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [72, 45, 59, 86, 51, 44, 53], ⟨346, true, (158529/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [73, 46, 60, 87, 53, 56], ⟨356, true, (21391/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [74, 43, 45, 20, 53, 46, 55], ⟨347, true, (63679/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [64, 80, 38, 89, 59, 44], ⟨156, true, (152109/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [65, 81, 39, 90, 44, 12], ⟨568, true, (110603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [11, 85, 88, 2, 57, 51, 77], ⟨257, false, (26489/50000)⟩⟩]
def state57 : List Endpoint := [⟨257, false, (26489/50000)⟩, ⟨568, true, (110603/1000000)⟩, ⟨156, true, (152109/1000000)⟩, ⟨347, true, (63679/250000)⟩, ⟨356, true, (21391/200000)⟩, ⟨346, true, (158529/1000000)⟩, ⟨467, true, (125249/1000000)⟩, ⟨569, true, (21927/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [12, 86, 89, 3, 50, 10], ⟨357, false, (572191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 87, 90, 4, 62, 18], ⟨157, true, (168067/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 88, 91, 5, 21, 18, 86], ⟨579, true, (17773/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 1, 92, 23, 102, 35, 101], ⟨27, true, (67317/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [14, 2, 93, 24, 37, 66], ⟨127, true, (121479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 88, 69, 9, 23, 89, 87], ⟨169, true, (131021/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 69, 70, 95, 19, 33], ⟨17, true, (135279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [81, 14, 92, 95, 104, 38, 37], ⟨36, true, (191501/500000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (191501/500000)⟩, ⟨17, true, (135279/1000000)⟩, ⟨169, true, (131021/1000000)⟩, ⟨127, true, (121479/1000000)⟩, ⟨27, true, (67317/500000)⟩, ⟨579, true, (17773/100000)⟩, ⟨157, true, (168067/1000000)⟩, ⟨357, false, (572191/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [82, 15, 93, 96, 63, 36, 34], ⟨68, true, (320851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [83, 16, 94, 97, 34, 71, 31], ⟨126, true, (213673/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [84, 17, 95, 98, 52, 34, 101], ⟨267, true, (192461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [85, 18, 96, 99, 70, 72, 29], ⟨136, true, (106431/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [86, 19, 97, 100, 15, 32, 48], ⟨367, true, (219987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [87, 20, 98, 101, 99, 11, 95], ⟨167, true, (21533/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [88, 21, 99, 102, 68, 29, 62], ⟨168, true, (18069/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [89, 22, 100, 103, 68, 29, 50], ⟨678, true, (39277/200000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (39277/200000)⟩, ⟨168, true, (18069/62500)⟩, ⟨167, true, (21533/200000)⟩, ⟨367, true, (219987/1000000)⟩, ⟨136, true, (106431/250000)⟩, ⟨267, true, (192461/1000000)⟩, ⟨126, true, (213673/500000)⟩, ⟨68, true, (320851/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨678, true, (39277/200000)⟩, ⟨168, true, (18069/62500)⟩, ⟨167, true, (21533/200000)⟩, ⟨367, true, (219987/1000000)⟩, ⟨136, true, (106431/250000)⟩, ⟨267, true, (192461/1000000)⟩, ⟨126, true, (213673/500000)⟩, ⟨68, true, (320851/1000000)⟩, ⟨36, true, (191501/500000)⟩, ⟨17, true, (135279/1000000)⟩, ⟨169, true, (131021/1000000)⟩, ⟨127, true, (121479/1000000)⟩, ⟨27, true, (67317/500000)⟩, ⟨579, true, (17773/100000)⟩, ⟨157, true, (168067/1000000)⟩, ⟨357, false, (572191/1000000)⟩, ⟨257, false, (26489/50000)⟩, ⟨568, true, (110603/1000000)⟩, ⟨156, true, (152109/1000000)⟩, ⟨347, true, (63679/250000)⟩, ⟨356, true, (21391/200000)⟩, ⟨346, true, (158529/1000000)⟩, ⟨467, true, (125249/1000000)⟩, ⟨569, true, (21927/200000)⟩, ⟨136, false, (541863/1000000)⟩, ⟨345, false, (146407/500000)⟩, ⟨135, false, (428009/500000)⟩, ⟨145, false, (566663/1000000)⟩, ⟨134, false, (608151/1000000)⟩, ⟨13, true, (97847/250000)⟩, ⟨138, false, (300217/500000)⟩, ⟨45, true, (15791/40000)⟩, ⟨25, true, (238113/500000)⟩, ⟨123, true, (22741/100000)⟩, ⟨235, false, (26633/40000)⟩, ⟨269, true, (49991/200000)⟩, ⟨146, true, (146751/1000000)⟩, ⟨247, true, (285731/1000000)⟩, ⟨67, true, (12151/125000)⟩, ⟨47, true, (226681/1000000)⟩, ⟨258, true, (125297/500000)⟩, ⟨345, true, (71991/500000)⟩, ⟨358, true, (69813/500000)⟩, ⟨234, true, (49551/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 45, 48, 49, 50, 53, 54, 58, 59, 60, 62, 66, 72, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 53, [59, 2], ⟨125, true, (141503/200000)⟩⟩, ⟨.polynomial 54, [60, 3], ⟨135, true, (141503/200000)⟩⟩, ⟨.polynomial 57, [10, 74, 22], ⟨35, true, (582957/1000000)⟩⟩, ⟨.polynomial 117, [42, 12, 65], ⟨14, true, (5687/12500)⟩⟩, ⟨.polynomial 60, [76, 11, 21], ⟨58, true, (262227/500000)⟩⟩, ⟨.polynomial 62, [14, 43, 7], ⟨16, true, (42519/125000)⟩⟩, ⟨.polynomial 107, [43, 17, 68], ⟨124, true, (50021/100000)⟩⟩, ⟨.polynomial 63, [75, 12, 66], ⟨257, true, (378461/1000000)⟩⟩]
def state60 : List Endpoint := [⟨257, true, (378461/1000000)⟩, ⟨124, true, (50021/100000)⟩, ⟨16, true, (42519/125000)⟩, ⟨58, true, (262227/500000)⟩, ⟨14, true, (5687/12500)⟩, ⟨35, true, (582957/1000000)⟩, ⟨135, true, (141503/200000)⟩, ⟨125, true, (141503/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [76, 43, 31], ⟨259, true, (45259/100000)⟩⟩, ⟨.polynomial 99, [20, 76, 67], ⟨129, true, (307479/1000000)⟩⟩, ⟨.polynomial 115, [29, 75, 72], ⟨134, true, (110179/250000)⟩⟩, ⟨.polynomial 64, [75, 47, 29], ⟨145, true, (19593/50000)⟩⟩, ⟨.polynomial 65, [76, 34, 71], ⟨457, true, (311249/1000000)⟩⟩, ⟨.polynomial 66, [31, 30, 14], ⟨158, true, (68977/125000)⟩⟩, ⟨.polynomial 67, [73, 31, 14], ⟨578, true, (99997/250000)⟩⟩, ⟨.polynomial 71, [58, 13, 48, 56, 43], ⟨235, true, (84567/500000)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (84567/500000)⟩, ⟨578, true, (99997/250000)⟩, ⟨158, true, (68977/125000)⟩, ⟨457, true, (311249/1000000)⟩, ⟨145, true, (19593/50000)⟩, ⟨134, true, (110179/250000)⟩, ⟨129, true, (307479/1000000)⟩, ⟨259, true, (45259/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 108, [49, 82, 85, 5, 46], ⟨234, true, (25871/250000)⟩⟩, ⟨.polynomial 2, [50, 59, 86, 15, 51], ⟨138, true, (146511/1000000)⟩⟩, ⟨.polynomial 72, [59, 0, 84, 16, 46], ⟨358, true, (71441/500000)⟩⟩, ⟨.polynomial 3, [92, 82, 50, 85, 44], ⟨48, true, (215231/1000000)⟩⟩, ⟨.polynomial 4, [9, 83, 86, 8, 45], ⟨148, true, (16527/62500)⟩⟩, ⟨.polynomial 73, [40, 84, 87, 8, 46], ⟨478, true, (89877/500000)⟩⟩, ⟨.polynomial 8, [6, 40, 90, 20, 76], ⟨356, true, (54523/500000)⟩⟩, ⟨.polynomial 100, [22, 86, 63, 11, 72], ⟨245, true, (12303/62500)⟩⟩]
def state62 : List Endpoint := [⟨245, true, (12303/62500)⟩, ⟨356, true, (54523/500000)⟩, ⟨478, true, (89877/500000)⟩, ⟨148, true, (16527/62500)⟩, ⟨48, true, (215231/1000000)⟩, ⟨358, true, (71441/500000)⟩, ⟨138, true, (146511/1000000)⟩, ⟨234, true, (25871/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 75, [23, 83, 92, 38, 40], ⟨156, true, (153703/1000000)⟩⟩, ⟨.polynomial 110, [93, 10, 65, 84, 41], ⟨568, true, (57103/500000)⟩⟩, ⟨.polynomial 118, [94, 39, 17, 85, 42], ⟨569, true, (110649/1000000)⟩⟩, ⟨.polynomial 76, [25, 90, 8, 15, 76], ⟨345, true, (29237/200000)⟩⟩, ⟨.polynomial 77, [57, 30, 22, 93, 52], ⟨17, true, (68073/500000)⟩⟩, ⟨.polynomial 78, [62, 43, 28, 94, 55], ⟨127, true, (60757/500000)⟩⟩, ⟨.polynomial 79, [63, 16, 29, 12, 56], ⟨128, true, (267689/1000000)⟩⟩, ⟨.polynomial 80, [0, 91, 21, 17, 85], ⟨189, true, (57953/250000)⟩⟩]
def state63 : List Endpoint := [⟨189, true, (57953/250000)⟩, ⟨128, true, (267689/1000000)⟩, ⟨127, true, (60757/500000)⟩, ⟨17, true, (68073/500000)⟩, ⟨345, true, (29237/200000)⟩, ⟨569, true, (110649/1000000)⟩, ⟨568, true, (57103/500000)⟩, ⟨156, true, (153703/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 81, [30, 94, 97, 20, 60], ⟨157, true, (168119/1000000)⟩⟩, ⟨.polynomial 84, [32, 99, 19, 16, 2, 5, 61], ⟨258, true, (133219/500000)⟩⟩, ⟨.polynomial 119, [30, 11, 70, 31, 28, 6, 60], ⟨46, true, (13499/62500)⟩⟩, ⟨.polynomial 85, [67, 39, 103, 64, 107, 68, 61], ⟨26, true, (304069/1000000)⟩⟩, ⟨.polynomial 116, [67, 101, 23, 65, 107, 25, 62], ⟨47, true, (116539/500000)⟩⟩, ⟨.polynomial 111, [109, 102, 96, 66, 108, 41, 63], ⟨67, true, (24719/250000)⟩⟩, ⟨.polynomial 86, [109, 20, 23, 67, 33, 103, 64], ⟨78, true, (255777/1000000)⟩⟩, ⟨.polynomial 18, [15, 104, 26, 72, 31, 28, 65], ⟨247, true, (298921/1000000)⟩⟩]
def state64 : List Endpoint := [⟨247, true, (298921/1000000)⟩, ⟨78, true, (255777/1000000)⟩, ⟨67, true, (24719/250000)⟩, ⟨47, true, (116539/500000)⟩, ⟨26, true, (304069/1000000)⟩, ⟨46, true, (13499/62500)⟩, ⟨258, true, (133219/500000)⟩, ⟨157, true, (168119/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨247, true, (298921/1000000)⟩, ⟨78, true, (255777/1000000)⟩, ⟨67, true, (24719/250000)⟩, ⟨47, true, (116539/500000)⟩, ⟨26, true, (304069/1000000)⟩, ⟨46, true, (13499/62500)⟩, ⟨258, true, (133219/500000)⟩, ⟨157, true, (168119/1000000)⟩, ⟨189, true, (57953/250000)⟩, ⟨127, true, (60757/500000)⟩, ⟨17, true, (68073/500000)⟩, ⟨345, true, (29237/200000)⟩, ⟨569, true, (110649/1000000)⟩, ⟨568, true, (57103/500000)⟩, ⟨156, true, (153703/1000000)⟩, ⟨245, true, (12303/62500)⟩, ⟨356, true, (54523/500000)⟩, ⟨478, true, (89877/500000)⟩, ⟨148, true, (16527/62500)⟩, ⟨48, true, (215231/1000000)⟩, ⟨358, true, (71441/500000)⟩, ⟨138, true, (146511/1000000)⟩, ⟨234, true, (25871/250000)⟩, ⟨235, true, (84567/500000)⟩, ⟨578, true, (99997/250000)⟩, ⟨158, true, (68977/125000)⟩, ⟨134, true, (110179/250000)⟩, ⟨129, true, (307479/1000000)⟩, ⟨257, true, (378461/1000000)⟩, ⟨124, true, (50021/100000)⟩, ⟨135, true, (141503/200000)⟩, ⟨125, true, (141503/200000)⟩, ⟨678, true, (39277/200000)⟩, ⟨168, true, (18069/62500)⟩, ⟨167, true, (21533/200000)⟩, ⟨367, true, (219987/1000000)⟩, ⟨126, true, (213673/500000)⟩, ⟨68, true, (320851/1000000)⟩, ⟨36, true, (191501/500000)⟩, ⟨169, true, (131021/1000000)⟩, ⟨27, true, (67317/500000)⟩, ⟨579, true, (17773/100000)⟩, ⟨357, false, (572191/1000000)⟩, ⟨257, false, (26489/50000)⟩, ⟨346, true, (158529/1000000)⟩, ⟨135, false, (428009/500000)⟩, ⟨145, false, (566663/1000000)⟩, ⟨134, false, (608151/1000000)⟩, ⟨13, true, (97847/250000)⟩, ⟨25, true, (238113/500000)⟩, ⟨123, true, (22741/100000)⟩, ⟨146, true, (146751/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 38, 39, 40, 41, 42, 43, 46, 47, 48, 50, 52, 53, 55, 56, 61, 66, 67, 68, 69, 72, 73, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 20, [76, 70, 67, 29, 28, 51, 46], ⟨267, true, (24421/125000)⟩⟩, ⟨.polynomial 102, [24, 52, 32, 45, 51, 73, 46], ⟨246, true, (184729/1000000)⟩⟩, ⟨.polynomial 22, [33, 71, 70, 0, 29, 74, 63], ⟨146, true, (5927/40000)⟩⟩, ⟨.polynomial 113, [53, 27, 24, 31, 80, 10, 45], ⟨128, true, (177/625)⟩⟩, ⟨.polynomial 28, [19, 43, 35, 73, 33, 16, 50], ⟨269, true, (259303/1000000)⟩⟩, ⟨.polynomial 29, [16, 44, 35, 74, 31, 17, 51], ⟨369, true, (58993/250000)⟩⟩, ⟨.polynomial 30, [29, 72, 36, 81, 56, 47, 68], ⟨379, true, (145289/1000000)⟩⟩, ⟨.polynomial 91, [32, 82, 3, 48, 13, 73, 69], ⟨789, true, (150633/1000000)⟩⟩]
def state65 : List Endpoint := [⟨789, true, (150633/1000000)⟩, ⟨379, true, (145289/1000000)⟩, ⟨369, true, (58993/250000)⟩, ⟨269, true, (259303/1000000)⟩, ⟨128, true, (177/625)⟩, ⟨146, true, (5927/40000)⟩, ⟨246, true, (184729/1000000)⟩, ⟨267, true, (24421/125000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 103, [64, 57, 71], ⟨235, false, (649269/1000000)⟩⟩, ⟨.polynomial 92, [92, 62, 57], ⟨123, true, (58847/250000)⟩⟩, ⟨.polynomial 31, [14, 90, 86], ⟨25, true, (490069/1000000)⟩⟩, ⟨.polynomial 93, [49, 91, 27], ⟨35, true, (73131/125000)⟩⟩, ⟨.polynomial 104, [60, 64, 85], ⟨37, true, (13781/50000)⟩⟩, ⟨.polynomial 105, [0, 91, 6], ⟨39, true, (513909/1000000)⟩⟩, ⟨.polynomial 32, [19, 94, 86], ⟨45, true, (6281/15625)⟩⟩, ⟨.polynomial 33, [94, 25, 22], ⟨15, true, (79453/200000)⟩⟩]
def state66 : List Endpoint := [⟨15, true, (79453/200000)⟩, ⟨45, true, (6281/15625)⟩, ⟨39, true, (513909/1000000)⟩, ⟨37, true, (13781/50000)⟩, ⟨35, true, (73131/125000)⟩, ⟨25, true, (490069/1000000)⟩, ⟨123, true, (58847/250000)⟩, ⟨235, false, (649269/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 34, [96, 53, 29], ⟨58, true, (528057/1000000)⟩⟩, ⟨.polynomial 94, [27, 19, 51], ⟨16, true, (342687/1000000)⟩⟩, ⟨.polynomial 95, [19, 96, 10], ⟨89, true, (49941/100000)⟩⟩, ⟨.polynomial 35, [95, 18, 86], ⟨257, true, (47671/125000)⟩⟩, ⟨.polynomial 36, [96, 15, 32], ⟨259, true, (57869/125000)⟩⟩, ⟨.polynomial 106, [68, 76, 39], ⟨138, false, (592719/1000000)⟩⟩, ⟨.polynomial 38, [38, 57, 89], ⟨357, true, (422033/1000000)⟩⟩, ⟨.polynomial 39, [39, 17, 35], ⟨359, true, (455667/1000000)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (455667/1000000)⟩, ⟨357, true, (422033/1000000)⟩, ⟨138, false, (592719/1000000)⟩, ⟨259, true, (57869/125000)⟩, ⟨257, true, (47671/125000)⟩, ⟨89, true, (49941/100000)⟩, ⟨16, true, (342687/1000000)⟩, ⟨58, true, (528057/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 41, [97, 17, 90], ⟨139, true, (331289/1000000)⟩⟩, ⟨.polynomial 42, [97, 22, 39], ⟨145, true, (197439/500000)⟩⟩, ⟨.polynomial 97, [98, 95, 38], ⟨459, true, (296649/1000000)⟩⟩, ⟨.polynomial 43, [41, 40, 60], ⟨158, true, (557013/1000000)⟩⟩, ⟨.polynomial 44, [95, 41, 60], ⟨578, true, (403591/1000000)⟩⟩, ⟨.polynomial 45, [13], ⟨13, true, (79453/200000)⟩⟩, ⟨.polynomial 46, [4], ⟨134, false, (302561/500000)⟩⟩, ⟨.polynomial 46, [57], ⟨145, false, (139821/250000)⟩⟩]
def state68 : List Endpoint := [⟨145, false, (139821/250000)⟩, ⟨134, false, (302561/500000)⟩, ⟨13, true, (79453/200000)⟩, ⟨578, true, (403591/1000000)⟩, ⟨158, true, (557013/1000000)⟩, ⟨459, true, (296649/1000000)⟩, ⟨145, true, (197439/500000)⟩, ⟨139, true, (331289/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 47, [43], ⟨135, false, (170763/200000)⟩⟩, ⟨.polynomial 47, [63], ⟨345, false, (58497/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [99, 110, 114, 38, 4, 24, 1], ⟨136, false, (269193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [99, 110, 113, 75, 40, 33, 104], ⟨467, true, (31923/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [98, 50, 72, 112, 58, 47, 62], ⟨346, true, (162591/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [99, 51, 73, 113, 60, 67], ⟨356, true, (109367/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, false⟩, [100, 52, 74, 114, 98, 92], ⟨169, false, (345527/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [101, 46, 48, 19, 61, 50, 65], ⟨347, true, (131447/500000)⟩⟩]
def state69 : List Endpoint := [⟨347, true, (131447/500000)⟩, ⟨169, false, (345527/1000000)⟩, ⟨356, true, (109367/1000000)⟩, ⟨346, true, (162591/1000000)⟩, ⟨467, true, (31923/250000)⟩, ⟨136, false, (269193/500000)⟩, ⟨345, false, (58497/200000)⟩, ⟨135, false, (170763/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨347, true, (131447/500000)⟩, ⟨169, false, (345527/1000000)⟩, ⟨356, true, (109367/1000000)⟩, ⟨346, true, (162591/1000000)⟩, ⟨467, true, (31923/250000)⟩, ⟨136, false, (269193/500000)⟩, ⟨345, false, (58497/200000)⟩, ⟨135, false, (170763/200000)⟩, ⟨145, false, (139821/250000)⟩, ⟨134, false, (302561/500000)⟩, ⟨13, true, (79453/200000)⟩, ⟨578, true, (403591/1000000)⟩, ⟨158, true, (557013/1000000)⟩, ⟨459, true, (296649/1000000)⟩, ⟨145, true, (197439/500000)⟩, ⟨139, true, (331289/1000000)⟩, ⟨359, true, (455667/1000000)⟩, ⟨357, true, (422033/1000000)⟩, ⟨138, false, (592719/1000000)⟩, ⟨259, true, (57869/125000)⟩, ⟨257, true, (47671/125000)⟩, ⟨89, true, (49941/100000)⟩, ⟨16, true, (342687/1000000)⟩, ⟨58, true, (528057/1000000)⟩, ⟨45, true, (6281/15625)⟩, ⟨39, true, (513909/1000000)⟩, ⟨35, true, (73131/125000)⟩, ⟨25, true, (490069/1000000)⟩, ⟨123, true, (58847/250000)⟩, ⟨235, false, (649269/1000000)⟩, ⟨789, true, (150633/1000000)⟩, ⟨379, true, (145289/1000000)⟩, ⟨269, true, (259303/1000000)⟩, ⟨146, true, (5927/40000)⟩, ⟨267, true, (24421/125000)⟩, ⟨247, true, (298921/1000000)⟩, ⟨67, true, (24719/250000)⟩, ⟨47, true, (116539/500000)⟩, ⟨258, true, (133219/500000)⟩, ⟨157, true, (168119/1000000)⟩, ⟨189, true, (57953/250000)⟩, ⟨345, true, (29237/200000)⟩, ⟨245, true, (12303/62500)⟩, ⟨478, true, (89877/500000)⟩, ⟨148, true, (16527/62500)⟩, ⟨48, true, (215231/1000000)⟩, ⟨358, true, (71441/500000)⟩, ⟨234, true, (25871/250000)⟩, ⟨235, true, (84567/500000)⟩, ⟨134, true, (110179/250000)⟩, ⟨135, true, (141503/200000)⟩, ⟨125, true, (141503/200000)⟩, ⟨167, true, (21533/200000)⟩, ⟨367, true, (219987/1000000)⟩, ⟨579, true, (17773/100000)⟩, ⟨257, false, (26489/50000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 39, 40, 42, 43, 46, 47, 48, 51, 55, 57, 58, 59, 60, 62, 63, 66, 70, 71, 74, 75, 81, 83, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [55, 70, 34, 79, 51, 39], ⟨156, true, (9607/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [56, 71, 35, 80, 39, 12], ⟨568, true, (117619/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,9, false⟩, [57, 72, 36, 81, 21, 56], ⟨569, true, (28117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [12, 76, 79, 3, 51, 45, 69], ⟨257, false, (525093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [13, 77, 80, 4, 45, 11], ⟨357, false, (284453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 78, 81, 5, 55, 19], ⟨157, true, (10589/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 79, 82, 6, 22, 19, 77], ⟨579, true, (36007/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 1, 83, 24, 93, 34, 92], ⟨27, true, (136249/1000000)⟩⟩]
def state70 : List Endpoint := [⟨27, true, (136249/1000000)⟩, ⟨579, true, (36007/200000)⟩, ⟨157, true, (10589/62500)⟩, ⟨357, false, (284453/500000)⟩, ⟨257, false, (525093/1000000)⟩, ⟨569, true, (28117/250000)⟩, ⟨568, true, (117619/1000000)⟩, ⟨156, true, (9607/62500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [15, 2, 84, 25, 36, 59], ⟨127, true, (123773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 79, 62, 11, 24, 80, 78], ⟨169, true, (131953/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 62, 63, 86, 20, 32], ⟨17, true, (138639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [73, 8, 83, 86, 95, 37, 36], ⟨36, true, (193527/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [74, 9, 84, 87, 57, 35, 33], ⟨68, true, (41483/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [75, 10, 85, 88, 48, 33, 91], ⟨267, true, (49497/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [76, 11, 86, 89, 63, 64, 29], ⟨136, true, (430643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [77, 12, 87, 90, 15, 32, 46], ⟨367, true, (11357/50000)⟩⟩]
def state71 : List Endpoint := [⟨367, true, (11357/50000)⟩, ⟨136, true, (430643/1000000)⟩, ⟨267, true, (49497/250000)⟩, ⟨68, true, (41483/125000)⟩, ⟨36, true, (193527/500000)⟩, ⟨17, true, (138639/1000000)⟩, ⟨169, true, (131953/1000000)⟩, ⟨127, true, (123773/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [78, 13, 88, 91, 89, 10, 85], ⟨167, true, (10793/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [79, 14, 89, 92, 61, 29, 57], ⟨168, true, (303051/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [80, 15, 90, 93, 61, 29, 48], ⟨678, true, (51733/250000)⟩⟩, ⟨.polynomial 53, [89, 2], ⟨125, true, (35389/50000)⟩⟩, ⟨.polynomial 54, [90, 3], ⟨135, true, (35389/50000)⟩⟩, ⟨.polynomial 57, [9, 104, 23], ⟨35, true, (589421/1000000)⟩⟩, ⟨.polynomial 117, [59, 11, 95], ⟨14, true, (464717/1000000)⟩⟩, ⟨.polynomial 59, [105, 12, 17], ⟨15, true, (401063/1000000)⟩⟩]
def state72 : List Endpoint := [⟨15, true, (401063/1000000)⟩, ⟨14, true, (464717/1000000)⟩, ⟨35, true, (589421/1000000)⟩, ⟨135, true, (35389/50000)⟩, ⟨125, true, (35389/50000)⟩, ⟨678, true, (51733/250000)⟩, ⟨168, true, (303051/1000000)⟩, ⟨167, true, (10793/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨15, true, (401063/1000000)⟩, ⟨14, true, (464717/1000000)⟩, ⟨35, true, (589421/1000000)⟩, ⟨135, true, (35389/50000)⟩, ⟨125, true, (35389/50000)⟩, ⟨678, true, (51733/250000)⟩, ⟨168, true, (303051/1000000)⟩, ⟨167, true, (10793/100000)⟩, ⟨367, true, (11357/50000)⟩, ⟨136, true, (430643/1000000)⟩, ⟨267, true, (49497/250000)⟩, ⟨68, true, (41483/125000)⟩, ⟨36, true, (193527/500000)⟩, ⟨17, true, (138639/1000000)⟩, ⟨169, true, (131953/1000000)⟩, ⟨127, true, (123773/1000000)⟩, ⟨27, true, (136249/1000000)⟩, ⟨579, true, (36007/200000)⟩, ⟨157, true, (10589/62500)⟩, ⟨357, false, (284453/500000)⟩, ⟨257, false, (525093/1000000)⟩, ⟨569, true, (28117/250000)⟩, ⟨568, true, (117619/1000000)⟩, ⟨156, true, (9607/62500)⟩, ⟨347, true, (131447/500000)⟩, ⟨169, false, (345527/1000000)⟩, ⟨346, true, (162591/1000000)⟩, ⟨467, true, (31923/250000)⟩, ⟨136, false, (269193/500000)⟩, ⟨345, false, (58497/200000)⟩, ⟨135, false, (170763/200000)⟩, ⟨145, false, (139821/250000)⟩, ⟨134, false, (302561/500000)⟩, ⟨13, true, (79453/200000)⟩, ⟨138, false, (592719/1000000)⟩, ⟨45, true, (6281/15625)⟩, ⟨25, true, (490069/1000000)⟩, ⟨123, true, (58847/250000)⟩, ⟨235, false, (649269/1000000)⟩, ⟨269, true, (259303/1000000)⟩, ⟨146, true, (5927/40000)⟩, ⟨247, true, (298921/1000000)⟩, ⟨67, true, (24719/250000)⟩, ⟨258, true, (133219/500000)⟩, ⟨345, true, (29237/200000)⟩, ⟨358, true, (71441/500000)⟩, ⟨234, true, (25871/250000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 42, 48, 51, 52, 53, 56, 57, 59, 60, 62, 65, 70, 71, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 60, [74, 11, 22], ⟨58, true, (542483/1000000)⟩⟩, ⟨.polynomial 62, [14, 43, 8], ⟨16, true, (69089/200000)⟩⟩, ⟨.polynomial 107, [43, 17, 66], ⟨124, true, (257847/500000)⟩⟩, ⟨.polynomial 63, [73, 13, 64], ⟨257, true, (95997/250000)⟩⟩, ⟨.polynomial 98, [74, 43, 25], ⟨259, true, (464771/1000000)⟩⟩, ⟨.polynomial 99, [20, 74, 65], ⟨129, true, (309773/1000000)⟩⟩, ⟨.polynomial 115, [30, 73, 70], ⟨134, true, (224447/500000)⟩⟩, ⟨.polynomial 64, [73, 47, 30], ⟨145, true, (394887/1000000)⟩⟩]
def state73 : List Endpoint := [⟨145, true, (394887/1000000)⟩, ⟨134, true, (224447/500000)⟩, ⟨129, true, (309773/1000000)⟩, ⟨259, true, (464771/1000000)⟩, ⟨257, true, (95997/250000)⟩, ⟨124, true, (257847/500000)⟩, ⟨16, true, (69089/200000)⟩, ⟨58, true, (542483/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 65, [74, 35, 69], ⟨457, true, (78423/250000)⟩⟩, ⟨.polynomial 66, [32, 31, 15], ⟨158, true, (287191/500000)⟩⟩, ⟨.polynomial 67, [71, 32, 15], ⟨578, true, (417551/1000000)⟩⟩, ⟨.polynomial 71, [57, 14, 48, 55, 43], ⟨235, true, (11119/62500)⟩⟩, ⟨.polynomial 108, [49, 80, 83, 5, 46], ⟨234, true, (53683/500000)⟩⟩, ⟨.polynomial 2, [50, 58, 84, 16, 51], ⟨138, true, (153181/1000000)⟩⟩, ⟨.polynomial 72, [58, 0, 82, 17, 46], ⟨358, true, (72891/500000)⟩⟩, ⟨.polynomial 3, [90, 80, 50, 83, 44], ⟨48, true, (108883/500000)⟩⟩]
def state74 : List Endpoint := [⟨48, true, (108883/500000)⟩, ⟨358, true, (72891/500000)⟩, ⟨138, true, (153181/1000000)⟩, ⟨234, true, (53683/500000)⟩, ⟨235, true, (11119/62500)⟩, ⟨578, true, (417551/1000000)⟩, ⟨158, true, (287191/500000)⟩, ⟨457, true, (78423/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 4, [9, 81, 84, 8, 45], ⟨148, true, (67073/250000)⟩⟩, ⟨.polynomial 73, [41, 82, 85, 8, 46], ⟨478, true, (91667/500000)⟩⟩, ⟨.polynomial 8, [6, 41, 88, 21, 75], ⟨356, true, (27751/250000)⟩⟩, ⟨.polynomial 100, [23, 84, 62, 11, 71], ⟨245, true, (102649/500000)⟩⟩, ⟨.polynomial 75, [24, 81, 90, 38, 40], ⟨156, true, (77681/500000)⟩⟩, ⟨.polynomial 110, [91, 10, 64, 82, 41], ⟨568, true, (60571/500000)⟩⟩, ⟨.polynomial 118, [92, 39, 17, 83, 42], ⟨569, true, (57101/500000)⟩⟩, ⟨.polynomial 76, [26, 88, 8, 15, 75], ⟨345, true, (37027/250000)⟩⟩]
def state75 : List Endpoint := [⟨345, true, (37027/250000)⟩, ⟨569, true, (57101/500000)⟩, ⟨568, true, (60571/500000)⟩, ⟨156, true, (77681/500000)⟩, ⟨245, true, (102649/500000)⟩, ⟨356, true, (27751/250000)⟩, ⟨478, true, (91667/500000)⟩, ⟨148, true, (67073/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 77, [57, 31, 22, 91, 52], ⟨17, true, (139311/1000000)⟩⟩, ⟨.polynomial 78, [62, 43, 29, 92, 55], ⟨127, true, (123801/1000000)⟩⟩, ⟨.polynomial 79, [63, 16, 30, 12, 56], ⟨128, true, (71333/250000)⟩⟩, ⟨.polynomial 10, [24, 89, 21, 19, 84], ⟨149, true, (101441/500000)⟩⟩, ⟨.polynomial 80, [1, 90, 22, 18, 85], ⟨189, true, (243603/1000000)⟩⟩, ⟨.polynomial 81, [32, 93, 96, 21, 61], ⟨157, true, (84733/500000)⟩⟩, ⟨.polynomial 14, [44, 10, 93, 34, 2, 100, 86], ⟨146, true, (2969/20000)⟩⟩, ⟨.polynomial 84, [35, 99, 21, 18, 4, 7, 63], ⟨258, true, (140263/500000)⟩⟩]
def state76 : List Endpoint := [⟨258, true, (140263/500000)⟩, ⟨146, true, (2969/20000)⟩, ⟨157, true, (84733/500000)⟩, ⟨189, true, (243603/1000000)⟩, ⟨149, true, (101441/500000)⟩, ⟨128, true, (71333/250000)⟩, ⟨127, true, (123801/1000000)⟩, ⟨17, true, (139311/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 119, [33, 13, 1, 34, 30, 8, 62], ⟨46, true, (222821/1000000)⟩⟩, ⟨.polynomial 85, [69, 42, 103, 66, 107, 70, 63], ⟨26, true, (39511/125000)⟩⟩, ⟨.polynomial 116, [69, 101, 25, 67, 107, 27, 64], ⟨47, true, (47727/200000)⟩⟩, ⟨.polynomial 111, [109, 102, 96, 68, 108, 44, 65], ⟨67, true, (100307/1000000)⟩⟩, ⟨.polynomial 86, [109, 22, 25, 69, 35, 103, 66], ⟨78, true, (67513/250000)⟩⟩, ⟨.polynomial 18, [17, 104, 28, 74, 33, 30, 67], ⟨247, true, (12429/40000)⟩⟩, ⟨.polynomial 20, [108, 102, 99, 35, 34, 7, 69], ⟨267, true, (203137/1000000)⟩⟩, ⟨.polynomial 102, [27, 8, 43, 65, 76, 105, 69], ⟨246, true, (23919/125000)⟩⟩]
def state77 : List Endpoint := [⟨246, true, (23919/125000)⟩, ⟨267, true, (203137/1000000)⟩, ⟨247, true, (12429/40000)⟩, ⟨78, true, (67513/250000)⟩, ⟨67, true, (100307/1000000)⟩, ⟨47, true, (47727/200000)⟩, ⟨26, true, (39511/125000)⟩, ⟨46, true, (222821/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨246, true, (23919/125000)⟩, ⟨267, true, (203137/1000000)⟩, ⟨247, true, (12429/40000)⟩, ⟨78, true, (67513/250000)⟩, ⟨67, true, (100307/1000000)⟩, ⟨47, true, (47727/200000)⟩, ⟨26, true, (39511/125000)⟩, ⟨46, true, (222821/1000000)⟩, ⟨258, true, (140263/500000)⟩, ⟨157, true, (84733/500000)⟩, ⟨189, true, (243603/1000000)⟩, ⟨127, true, (123801/1000000)⟩, ⟨17, true, (139311/1000000)⟩, ⟨345, true, (37027/250000)⟩, ⟨569, true, (57101/500000)⟩, ⟨568, true, (60571/500000)⟩, ⟨156, true, (77681/500000)⟩, ⟨245, true, (102649/500000)⟩, ⟨356, true, (27751/250000)⟩, ⟨478, true, (91667/500000)⟩, ⟨148, true, (67073/250000)⟩, ⟨48, true, (108883/500000)⟩, ⟨358, true, (72891/500000)⟩, ⟨138, true, (153181/1000000)⟩, ⟨234, true, (53683/500000)⟩, ⟨235, true, (11119/62500)⟩, ⟨578, true, (417551/1000000)⟩, ⟨158, true, (287191/500000)⟩, ⟨134, true, (224447/500000)⟩, ⟨129, true, (309773/1000000)⟩, ⟨257, true, (95997/250000)⟩, ⟨124, true, (257847/500000)⟩, ⟨15, true, (401063/1000000)⟩, ⟨135, true, (35389/50000)⟩, ⟨125, true, (35389/50000)⟩, ⟨678, true, (51733/250000)⟩, ⟨168, true, (303051/1000000)⟩, ⟨167, true, (10793/100000)⟩, ⟨367, true, (11357/50000)⟩, ⟨68, true, (41483/125000)⟩, ⟨36, true, (193527/500000)⟩, ⟨169, true, (131953/1000000)⟩, ⟨27, true, (136249/1000000)⟩, ⟨579, true, (36007/200000)⟩, ⟨357, false, (284453/500000)⟩, ⟨257, false, (525093/1000000)⟩, ⟨169, false, (345527/1000000)⟩, ⟨136, false, (269193/500000)⟩, ⟨145, false, (139821/250000)⟩, ⟨134, false, (302561/500000)⟩, ⟨13, true, (79453/200000)⟩, ⟨25, true, (490069/1000000)⟩, ⟨123, true, (58847/250000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 36, 37, 40, 43, 44, 45, 46, 47, 48, 51, 52, 54, 56, 57, 59, 60, 65, 68, 71, 72, 73, 76, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 22, [34, 69, 68, 0, 29, 72, 62], ⟨146, true, (149309/1000000)⟩⟩, ⟨.polynomial 113, [53, 27, 24, 31, 78, 10, 45], ⟨128, true, (303857/1000000)⟩⟩, ⟨.polynomial 28, [19, 43, 36, 71, 33, 16, 50], ⟨269, true, (27143/100000)⟩⟩, ⟨.polynomial 29, [16, 44, 36, 72, 31, 17, 51], ⟨369, true, (244297/1000000)⟩⟩, ⟨.polynomial 30, [29, 70, 37, 79, 56, 47, 67], ⟨379, true, (74313/500000)⟩⟩, ⟨.polynomial 91, [32, 80, 3, 48, 13, 71, 68], ⟨789, true, (159903/1000000)⟩⟩, ⟨.polynomial 103, [63, 57, 70], ⟨235, false, (317713/500000)⟩⟩, ⟨.polynomial 92, [90, 61, 57], ⟨123, true, (48253/200000)⟩⟩]
def state78 : List Endpoint := [⟨123, true, (48253/200000)⟩, ⟨235, false, (317713/500000)⟩, ⟨789, true, (159903/1000000)⟩, ⟨379, true, (74313/500000)⟩, ⟨369, true, (244297/1000000)⟩, ⟨269, true, (27143/100000)⟩, ⟨128, true, (303857/1000000)⟩, ⟨146, true, (149309/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 120, [62, 40, 71], ⟨25, false, (687267/1000000)⟩⟩, ⟨.polynomial 31, [15, 89, 85], ⟨25, true, (62761/125000)⟩⟩, ⟨.polynomial 93, [50, 90, 28], ⟨35, true, (295529/500000)⟩⟩, ⟨.polynomial 104, [61, 64, 84], ⟨37, true, (281497/1000000)⟩⟩, ⟨.polynomial 105, [0, 90, 7], ⟨39, true, (523123/1000000)⟩⟩, ⟨.polynomial 32, [20, 93, 85], ⟨45, true, (408821/1000000)⟩⟩, ⟨.polynomial 33, [93, 26, 23], ⟨15, true, (401777/1000000)⟩⟩, ⟨.polynomial 34, [95, 54, 30], ⟨58, true, (273003/500000)⟩⟩]
def state79 : List Endpoint := [⟨58, true, (273003/500000)⟩, ⟨15, true, (401777/1000000)⟩, ⟨45, true, (408821/1000000)⟩, ⟨39, true, (523123/1000000)⟩, ⟨37, true, (281497/1000000)⟩, ⟨35, true, (295529/500000)⟩, ⟨25, true, (62761/125000)⟩, ⟨25, false, (687267/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 94, [28, 20, 53], ⟨16, true, (86887/250000)⟩⟩, ⟨.polynomial 95, [20, 95, 11], ⟨89, true, (104591/200000)⟩⟩, ⟨.polynomial 114, [20, 29, 88], ⟨124, true, (263763/500000)⟩⟩, ⟨.polynomial 35, [95, 20, 86], ⟨257, true, (389137/1000000)⟩⟩, ⟨.polynomial 36, [96, 17, 34], ⟨259, true, (59829/125000)⟩⟩, ⟨.polynomial 37, [32, 22, 58], ⟨126, true, (108717/250000)⟩⟩, ⟨.polynomial 106, [71, 78, 42], ⟨138, false, (58583/100000)⟩⟩, ⟨.polynomial 38, [41, 61, 90], ⟨357, true, (53893/125000)⟩⟩]
def state80 : List Endpoint := [⟨357, true, (53893/125000)⟩, ⟨138, false, (58583/100000)⟩, ⟨126, true, (108717/250000)⟩, ⟨259, true, (59829/125000)⟩, ⟨257, true, (389137/1000000)⟩, ⟨124, true, (263763/500000)⟩, ⟨89, true, (104591/200000)⟩, ⟨16, true, (86887/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 39, [42, 20, 38], ⟨359, true, (469503/1000000)⟩⟩, ⟨.polynomial 121, [72, 21, 71], ⟨139, false, (9994/15625)⟩⟩, ⟨.polynomial 41, [99, 21, 92], ⟨139, true, (167313/500000)⟩⟩, ⟨.polynomial 42, [99, 26, 43], ⟨145, true, (397671/1000000)⟩⟩, ⟨.polynomial 97, [100, 97, 42], ⟨459, true, (150101/500000)⟩⟩, ⟨.polynomial 43, [45, 44, 65], ⟨158, true, (115911/200000)⟩⟩, ⟨.polynomial 44, [97, 45, 65], ⟨578, true, (210537/500000)⟩⟩, ⟨.polynomial 45, [16], ⟨13, true, (401777/1000000)⟩⟩]
def state81 : List Endpoint := [⟨13, true, (401777/1000000)⟩, ⟨578, true, (210537/500000)⟩, ⟨158, true, (115911/200000)⟩, ⟨459, true, (150101/500000)⟩, ⟨145, true, (397671/1000000)⟩, ⟨139, true, (167313/500000)⟩, ⟨139, false, (9994/15625)⟩, ⟨359, true, (469503/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 46, [4], ⟨134, false, (602329/1000000)⟩⟩, ⟨.polynomial 46, [61], ⟨145, false, (275553/500000)⟩⟩, ⟨.polynomial 47, [47], ⟨135, false, (212973/250000)⟩⟩, ⟨.polynomial 47, [68], ⟨345, false, (14611/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [27, 112, 116, 42, 4, 28, 1], ⟨136, false, (534323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [102, 112, 115, 79, 44, 37, 106], ⟨467, true, (129867/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [101, 54, 16, 114, 62, 51, 66], ⟨346, true, (166317/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [102, 55, 17, 115, 64, 72], ⟨356, true, (55677/500000)⟩⟩]
def state82 : List Endpoint := [⟨356, true, (55677/500000)⟩, ⟨346, true, (166317/1000000)⟩, ⟨467, true, (129867/1000000)⟩, ⟨136, false, (534323/1000000)⟩, ⟨345, false, (14611/50000)⟩, ⟨135, false, (212973/250000)⟩, ⟨145, false, (275553/500000)⟩, ⟨134, false, (602329/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨356, true, (55677/500000)⟩, ⟨346, true, (166317/1000000)⟩, ⟨467, true, (129867/1000000)⟩, ⟨136, false, (534323/1000000)⟩, ⟨345, false, (14611/50000)⟩, ⟨135, false, (212973/250000)⟩, ⟨145, false, (275553/500000)⟩, ⟨134, false, (602329/1000000)⟩, ⟨13, true, (401777/1000000)⟩, ⟨578, true, (210537/500000)⟩, ⟨158, true, (115911/200000)⟩, ⟨459, true, (150101/500000)⟩, ⟨145, true, (397671/1000000)⟩, ⟨139, true, (167313/500000)⟩, ⟨139, false, (9994/15625)⟩, ⟨359, true, (469503/1000000)⟩, ⟨357, true, (53893/125000)⟩, ⟨138, false, (58583/100000)⟩, ⟨126, true, (108717/250000)⟩, ⟨259, true, (59829/125000)⟩, ⟨257, true, (389137/1000000)⟩, ⟨124, true, (263763/500000)⟩, ⟨89, true, (104591/200000)⟩, ⟨16, true, (86887/250000)⟩, ⟨58, true, (273003/500000)⟩, ⟨45, true, (408821/1000000)⟩, ⟨39, true, (523123/1000000)⟩, ⟨35, true, (295529/500000)⟩, ⟨25, true, (62761/125000)⟩, ⟨123, true, (48253/200000)⟩, ⟨235, false, (317713/500000)⟩, ⟨789, true, (159903/1000000)⟩, ⟨379, true, (74313/500000)⟩, ⟨369, true, (244297/1000000)⟩, ⟨269, true, (27143/100000)⟩, ⟨128, true, (303857/1000000)⟩, ⟨146, true, (149309/1000000)⟩, ⟨267, true, (203137/1000000)⟩, ⟨247, true, (12429/40000)⟩, ⟨67, true, (100307/1000000)⟩, ⟨47, true, (47727/200000)⟩, ⟨258, true, (140263/500000)⟩, ⟨157, true, (84733/500000)⟩, ⟨189, true, (243603/1000000)⟩, ⟨127, true, (123801/1000000)⟩, ⟨345, true, (37027/250000)⟩, ⟨156, true, (77681/500000)⟩, ⟨245, true, (102649/500000)⟩, ⟨478, true, (91667/500000)⟩, ⟨148, true, (67073/250000)⟩, ⟨48, true, (108883/500000)⟩, ⟨358, true, (72891/500000)⟩, ⟨234, true, (53683/500000)⟩, ⟨235, true, (11119/62500)⟩, ⟨134, true, (224447/500000)⟩, ⟨135, true, (35389/50000)⟩, ⟨125, true, (35389/50000)⟩, ⟨167, true, (10793/100000)⟩, ⟨367, true, (11357/50000)⟩, ⟨579, true, (36007/200000)⟩, ⟨257, false, (525093/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 48, 49, 50, 51, 53, 56, 57, 59, 60, 61, 62, 64, 65, 68, 73, 74, 77, 78, 83, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 1,9, false⟩, [71, 46, 18, 84, 69, 63], ⟨169, false, (1713/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [72, 43, 45, 21, 53, 46, 55], ⟨347, true, (271717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, false⟩, [62, 77, 39, 86, 23, 8, 80], ⟨146, false, (24599/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [63, 78, 40, 87, 59, 45], ⟨156, true, (15537/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [64, 79, 41, 88, 45, 13], ⟨568, true, (124261/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,9, false⟩, [65, 80, 42, 89, 24, 64], ⟨569, true, (116657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [13, 84, 87, 4, 59, 53, 77], ⟨257, false, (520977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [14, 85, 88, 5, 52, 12], ⟨357, false, (565959/1000000)⟩⟩]
def state83 : List Endpoint := [⟨357, false, (565959/1000000)⟩, ⟨257, false, (520977/1000000)⟩, ⟨569, true, (116657/1000000)⟩, ⟨568, true, (124261/1000000)⟩, ⟨156, true, (15537/100000)⟩, ⟨146, false, (24599/100000)⟩, ⟨347, true, (271717/1000000)⟩, ⟨169, false, (1713/5000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 86, 89, 6, 63, 20], ⟨157, true, (85341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 87, 90, 7, 24, 20, 85], ⟨579, true, (45781/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 1, 91, 26, 101, 38, 100], ⟨27, true, (137659/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [16, 2, 92, 27, 40, 67], ⟨127, true, (62803/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 87, 70, 12, 25, 88, 86], ⟨169, true, (4147/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 70, 71, 94, 21, 36], ⟨17, true, (141647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [81, 8, 91, 94, 103, 41, 40], ⟨36, true, (97507/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [82, 9, 92, 95, 65, 39, 37], ⟨68, true, (68303/200000)⟩⟩]
def state84 : List Endpoint := [⟨68, true, (68303/200000)⟩, ⟨36, true, (97507/250000)⟩, ⟨17, true, (141647/1000000)⟩, ⟨169, true, (4147/31250)⟩, ⟨127, true, (62803/500000)⟩, ⟨27, true, (137659/1000000)⟩, ⟨579, true, (45781/250000)⟩, ⟨157, true, (85341/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 2,7, true⟩, [83, 10, 93, 96, 54, 36, 99], ⟨267, true, (20421/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [84, 11, 94, 97, 71, 72, 30], ⟨136, true, (435529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [85, 12, 95, 98, 16, 34, 50], ⟨367, true, (46797/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [86, 13, 96, 99, 97, 10, 93], ⟨167, true, (6761/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [87, 14, 97, 100, 69, 30, 63], ⟨168, true, (157643/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [88, 15, 98, 101, 69, 30, 52], ⟨678, true, (54167/250000)⟩⟩, ⟨.polynomial 53, [97, 2], ⟨125, true, (354013/500000)⟩⟩, ⟨.polynomial 54, [98, 3], ⟨135, true, (354013/500000)⟩⟩]
def state85 : List Endpoint := [⟨135, true, (354013/500000)⟩, ⟨125, true, (354013/500000)⟩, ⟨678, true, (54167/250000)⟩, ⟨168, true, (157643/500000)⟩, ⟨167, true, (6761/62500)⟩, ⟨367, true, (46797/200000)⟩, ⟨136, true, (435529/1000000)⟩, ⟨267, true, (20421/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨135, true, (354013/500000)⟩, ⟨125, true, (354013/500000)⟩, ⟨678, true, (54167/250000)⟩, ⟨168, true, (157643/500000)⟩, ⟨167, true, (6761/62500)⟩, ⟨367, true, (46797/200000)⟩, ⟨136, true, (435529/1000000)⟩, ⟨267, true, (20421/100000)⟩, ⟨68, true, (68303/200000)⟩, ⟨36, true, (97507/250000)⟩, ⟨17, true, (141647/1000000)⟩, ⟨169, true, (4147/31250)⟩, ⟨127, true, (62803/500000)⟩, ⟨27, true, (137659/1000000)⟩, ⟨579, true, (45781/250000)⟩, ⟨157, true, (85341/500000)⟩, ⟨357, false, (565959/1000000)⟩, ⟨257, false, (520977/1000000)⟩, ⟨569, true, (116657/1000000)⟩, ⟨568, true, (124261/1000000)⟩, ⟨156, true, (15537/100000)⟩, ⟨146, false, (24599/100000)⟩, ⟨347, true, (271717/1000000)⟩, ⟨169, false, (1713/5000)⟩, ⟨356, true, (55677/500000)⟩, ⟨346, true, (166317/1000000)⟩, ⟨467, true, (129867/1000000)⟩, ⟨136, false, (534323/1000000)⟩, ⟨345, false, (14611/50000)⟩, ⟨135, false, (212973/250000)⟩, ⟨145, false, (275553/500000)⟩, ⟨134, false, (602329/1000000)⟩, ⟨13, true, (401777/1000000)⟩, ⟨139, true, (167313/500000)⟩, ⟨139, false, (9994/15625)⟩, ⟨138, false, (58583/100000)⟩, ⟨45, true, (408821/1000000)⟩, ⟨25, true, (62761/125000)⟩, ⟨123, true, (48253/200000)⟩, ⟨235, false, (317713/500000)⟩, ⟨369, true, (244297/1000000)⟩, ⟨269, true, (27143/100000)⟩, ⟨128, true, (303857/1000000)⟩, ⟨146, true, (149309/1000000)⟩, ⟨247, true, (12429/40000)⟩, ⟨67, true, (100307/1000000)⟩, ⟨47, true, (47727/200000)⟩, ⟨258, true, (140263/500000)⟩, ⟨345, true, (37027/250000)⟩, ⟨358, true, (72891/500000)⟩, ⟨234, true, (53683/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38, 41, 49, 52, 53, 54, 57, 58, 59, 60, 62, 63, 64, 65, 69, 75, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 56, [13, 76, 73], ⟨29, true, (323659/1000000)⟩⟩, ⟨.polynomial 57, [10, 79, 25], ⟨35, true, (297191/500000)⟩⟩, ⟨.polynomial 117, [48, 12, 70], ⟨14, true, (236641/500000)⟩⟩, ⟨.polynomial 59, [80, 13, 18], ⟨15, true, (405329/1000000)⟩⟩, ⟨.polynomial 60, [82, 12, 23], ⟨58, true, (69847/125000)⟩⟩, ⟨.polynomial 62, [15, 50, 9], ⟨16, true, (35013/100000)⟩⟩, ⟨.polynomial 107, [50, 18, 74], ⟨124, true, (529331/1000000)⟩⟩, ⟨.polynomial 63, [81, 14, 72], ⟨257, true, (39021/100000)⟩⟩]
def state86 : List Endpoint := [⟨257, true, (39021/100000)⟩, ⟨124, true, (529331/1000000)⟩, ⟨16, true, (35013/100000)⟩, ⟨58, true, (69847/125000)⟩, ⟨15, true, (405329/1000000)⟩, ⟨14, true, (236641/500000)⟩, ⟨35, true, (297191/500000)⟩, ⟨29, true, (323659/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 98, [82, 49, 26], ⟨259, true, (481087/1000000)⟩⟩, ⟨.polynomial 99, [21, 82, 73], ⟨129, true, (155803/500000)⟩⟩, ⟨.polynomial 115, [32, 81, 78], ⟨134, true, (457717/1000000)⟩⟩, ⟨.polynomial 122, [35, 51, 29], ⟨359, true, (118077/250000)⟩⟩, ⟨.polynomial 123, [39, 83, 16], ⟨367, false, (333147/1000000)⟩⟩, ⟨.polynomial 64, [83, 56, 33], ⟨145, true, (397679/1000000)⟩⟩, ⟨.polynomial 65, [84, 40, 79], ⟨457, true, (315867/1000000)⟩⟩, ⟨.polynomial 66, [35, 34, 18], ⟨158, true, (594917/1000000)⟩⟩]
def state87 : List Endpoint := [⟨158, true, (594917/1000000)⟩, ⟨457, true, (315867/1000000)⟩, ⟨145, true, (397679/1000000)⟩, ⟨367, false, (333147/1000000)⟩, ⟨359, true, (118077/250000)⟩, ⟨134, true, (457717/1000000)⟩, ⟨129, true, (155803/500000)⟩, ⟨259, true, (481087/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 67, [81, 35, 18], ⟨578, true, (433929/1000000)⟩⟩, ⟨.polynomial 124, [97, 66, 15, 92, 56], ⟨38, true, (108329/1000000)⟩⟩, ⟨.polynomial 71, [68, 18, 56, 66, 49], ⟨235, true, (185531/1000000)⟩⟩, ⟨.polynomial 108, [57, 91, 94, 8, 54], ⟨234, true, (55481/500000)⟩⟩, ⟨.polynomial 2, [58, 69, 95, 20, 59], ⟨138, true, (158977/1000000)⟩⟩, ⟨.polynomial 125, [2, 54, 59, 9, 50], ⟨239, true, (206639/1000000)⟩⟩, ⟨.polynomial 72, [70, 1, 94, 22, 53], ⟨358, true, (14841/100000)⟩⟩, ⟨.polynomial 3, [102, 92, 59, 95, 51], ⟨48, true, (220139/1000000)⟩⟩]
def state88 : List Endpoint := [⟨48, true, (220139/1000000)⟩, ⟨358, true, (14841/100000)⟩, ⟨239, true, (206639/1000000)⟩, ⟨138, true, (158977/1000000)⟩, ⟨234, true, (55481/500000)⟩, ⟨235, true, (185531/1000000)⟩, ⟨38, true, (108329/1000000)⟩, ⟨578, true, (433929/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 4, [13, 93, 96, 10, 52], ⟨148, true, (34029/125000)⟩⟩, ⟨.polynomial 73, [47, 94, 97, 10, 53], ⟨478, true, (187/1000)⟩⟩, ⟨.polynomial 8, [7, 46, 100, 26, 87], ⟨356, true, (22559/200000)⟩⟩, ⟨.polynomial 100, [28, 96, 74, 13, 83], ⟨245, true, (212943/1000000)⟩⟩, ⟨.polynomial 126, [0, 93, 102, 13, 45], ⟨456, true, (47199/500000)⟩⟩, ⟨.polynomial 110, [103, 12, 76, 94, 46], ⟨568, true, (127537/1000000)⟩⟩, ⟨.polynomial 118, [104, 44, 21, 95, 47], ⟨569, true, (14821/125000)⟩⟩, ⟨.polynomial 76, [31, 100, 8, 17, 87], ⟨345, true, (74939/500000)⟩⟩]
def state89 : List Endpoint := [⟨345, true, (74939/500000)⟩, ⟨569, true, (14821/125000)⟩, ⟨568, true, (127537/1000000)⟩, ⟨456, true, (47199/500000)⟩, ⟨245, true, (212943/1000000)⟩, ⟨356, true, (22559/200000)⟩, ⟨478, true, (187/1000)⟩, ⟨148, true, (34029/125000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 127, [64, 16, 28, 11, 61], ⟨18, true, (356221/1000000)⟩⟩, ⟨.polynomial 77, [65, 37, 27, 104, 60], ⟨17, true, (71141/500000)⟩⟩, ⟨.polynomial 78, [72, 49, 35, 105, 63], ⟨127, true, (125633/1000000)⟩⟩, ⟨.polynomial 80, [77, 101, 25, 19, 96], ⟨189, true, (127267/500000)⟩⟩, ⟨.polynomial 81, [36, 104, 107, 22, 67], ⟨157, true, (170721/1000000)⟩⟩, ⟨.polynomial 128, [26, 48, 70, 80, 64], ⟨149, true, (12949/62500)⟩⟩, ⟨.polynomial 129, [63, 49, 44, 105, 59], ⟨369, true, (12719/50000)⟩⟩, ⟨.polynomial 130, [12, 43, 45, 104, 26], ⟨156, true, (79103/500000)⟩⟩]
def state90 : List Endpoint := [⟨156, true, (79103/500000)⟩, ⟨369, true, (12719/50000)⟩, ⟨149, true, (12949/62500)⟩, ⟨157, true, (170721/1000000)⟩, ⟨189, true, (127267/500000)⟩, ⟨127, true, (125633/1000000)⟩, ⟨17, true, (71141/500000)⟩, ⟨18, true, (356221/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 131, [37, 114, 83, 77, 34, 12, 101], ⟨46, true, (230587/1000000)⟩⟩, ⟨.polynomial 132, [35, 88, 44, 78, 8, 115, 102], ⟨68, true, (345097/1000000)⟩⟩, ⟨.polynomial 14, [53, 14, 109, 43, 4, 116, 102], ⟨146, true, (37641/250000)⟩⟩, ⟨.polynomial 84, [44, 115, 27, 23, 85, 11, 74], ⟨258, true, (11781/40000)⟩⟩, ⟨.polynomial 85, [81, 50, 118, 76, 122, 82, 73], ⟨26, true, (81723/250000)⟩⟩, ⟨.polynomial 133, [118, 77, 121, 83, 44, 116, 79], ⟨27, true, (70279/500000)⟩⟩, ⟨.polynomial 116, [82, 117, 31, 78, 123, 35, 75], ⟨47, true, (24357/100000)⟩⟩, ⟨.polynomial 111, [125, 118, 112, 79, 124, 53, 76], ⟨67, true, (2539/25000)⟩⟩]
def state91 : List Endpoint := [⟨67, true, (2539/25000)⟩, ⟨47, true, (24357/100000)⟩, ⟨27, true, (70279/500000)⟩, ⟨26, true, (81723/250000)⟩, ⟨258, true, (11781/40000)⟩, ⟨146, true, (37641/250000)⟩, ⟨68, true, (345097/1000000)⟩, ⟨46, true, (230587/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨67, true, (2539/25000)⟩, ⟨47, true, (24357/100000)⟩, ⟨27, true, (70279/500000)⟩, ⟨26, true, (81723/250000)⟩, ⟨258, true, (11781/40000)⟩, ⟨146, true, (37641/250000)⟩, ⟨68, true, (345097/1000000)⟩, ⟨46, true, (230587/1000000)⟩, ⟨156, true, (79103/500000)⟩, ⟨369, true, (12719/50000)⟩, ⟨157, true, (170721/1000000)⟩, ⟨189, true, (127267/500000)⟩, ⟨127, true, (125633/1000000)⟩, ⟨17, true, (71141/500000)⟩, ⟨345, true, (74939/500000)⟩, ⟨569, true, (14821/125000)⟩, ⟨568, true, (127537/1000000)⟩, ⟨456, true, (47199/500000)⟩, ⟨245, true, (212943/1000000)⟩, ⟨356, true, (22559/200000)⟩, ⟨478, true, (187/1000)⟩, ⟨148, true, (34029/125000)⟩, ⟨48, true, (220139/1000000)⟩, ⟨358, true, (14841/100000)⟩, ⟨239, true, (206639/1000000)⟩, ⟨138, true, (158977/1000000)⟩, ⟨234, true, (55481/500000)⟩, ⟨235, true, (185531/1000000)⟩, ⟨38, true, (108329/1000000)⟩, ⟨578, true, (433929/1000000)⟩, ⟨158, true, (594917/1000000)⟩, ⟨457, true, (315867/1000000)⟩, ⟨134, true, (457717/1000000)⟩, ⟨129, true, (155803/500000)⟩, ⟨257, true, (39021/100000)⟩, ⟨124, true, (529331/1000000)⟩, ⟨58, true, (69847/125000)⟩, ⟨15, true, (405329/1000000)⟩, ⟨135, true, (354013/500000)⟩, ⟨125, true, (354013/500000)⟩, ⟨678, true, (54167/250000)⟩, ⟨168, true, (157643/500000)⟩, ⟨167, true, (6761/62500)⟩, ⟨367, true, (46797/200000)⟩, ⟨36, true, (97507/250000)⟩, ⟨169, true, (4147/31250)⟩, ⟨579, true, (45781/250000)⟩, ⟨357, false, (565959/1000000)⟩, ⟨257, false, (520977/1000000)⟩, ⟨169, false, (1713/5000)⟩, ⟨346, true, (166317/1000000)⟩, ⟨467, true, (129867/1000000)⟩, ⟨136, false, (534323/1000000)⟩, ⟨135, false, (212973/250000)⟩, ⟨145, false, (275553/500000)⟩, ⟨134, false, (602329/1000000)⟩, ⟨13, true, (401777/1000000)⟩, ⟨25, true, (62761/125000)⟩, ⟨123, true, (48253/200000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 40, 41, 43, 44, 48, 49, 50, 51, 52, 53, 57, 59, 62, 64, 65, 71, 73, 74, 75, 77, 78, 79, 80, 85, 86, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 86, [84, 25, 29, 56, 36, 78, 53], ⟨78, true, (283009/1000000)⟩⟩, ⟨.polynomial 18, [19, 79, 32, 59, 35, 33, 54], ⟨247, true, (322361/1000000)⟩⟩, ⟨.polynomial 20, [83, 78, 75, 37, 36, 7, 56], ⟨267, true, (105813/500000)⟩⟩, ⟨.polynomial 102, [30, 8, 42, 53, 61, 20, 56], ⟨246, true, (39551/200000)⟩⟩, ⟨.polynomial 22, [43, 79, 78, 0, 37, 21, 72], ⟨146, true, (30187/200000)⟩⟩, ⟨.polynomial 134, [61, 34, 30, 89, 33, 15, 52], ⟨18, true, (366849/1000000)⟩⟩, ⟨.polynomial 113, [64, 35, 31, 40, 88, 16, 53], ⟨128, true, (80661/250000)⟩⟩, ⟨.polynomial 28, [25, 52, 46, 82, 42, 22, 61], ⟨269, true, (284639/1000000)⟩⟩]
def state92 : List Endpoint := [⟨269, true, (284639/1000000)⟩, ⟨128, true, (80661/250000)⟩, ⟨18, true, (366849/1000000)⟩, ⟨146, true, (30187/200000)⟩, ⟨246, true, (39551/200000)⟩, ⟨267, true, (105813/500000)⟩, ⟨247, true, (322361/1000000)⟩, ⟨78, true, (283009/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 30, [35, 80, 46, 88, 66, 54, 77], ⟨379, true, (151647/1000000)⟩⟩, ⟨.polynomial 91, [39, 89, 2, 55, 13, 81, 78], ⟨789, true, (84473/500000)⟩⟩, ⟨.polynomial 103, [73, 67, 80], ⟨235, false, (623407/1000000)⟩⟩, ⟨.polynomial 92, [98, 71, 67], ⟨123, true, (245777/1000000)⟩⟩, ⟨.polynomial 120, [72, 49, 81], ⟨25, false, (683001/1000000)⟩⟩, ⟨.polynomial 31, [16, 98, 94], ⟨25, true, (128223/250000)⟩⟩, ⟨.polynomial 135, [16, 97, 94], ⟨29, true, (163279/500000)⟩⟩, ⟨.polynomial 93, [59, 100, 34], ⟨35, true, (595823/1000000)⟩⟩]
def state93 : List Endpoint := [⟨35, true, (595823/1000000)⟩, ⟨29, true, (163279/500000)⟩, ⟨25, true, (128223/250000)⟩, ⟨25, false, (683001/1000000)⟩, ⟨123, true, (245777/1000000)⟩, ⟨235, false, (623407/1000000)⟩, ⟨789, true, (84473/500000)⟩, ⟨379, true, (151647/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 104, [72, 75, 94], ⟨37, true, (286009/1000000)⟩⟩, ⟨.polynomial 105, [0, 100, 8], ⟨39, true, (16583/31250)⟩⟩, ⟨.polynomial 33, [102, 31, 28], ⟨15, true, (406003/1000000)⟩⟩, ⟨.polynomial 34, [104, 25, 35], ⟨58, true, (282817/500000)⟩⟩, ⟨.polynomial 94, [33, 20, 62], ⟨16, true, (176009/500000)⟩⟩, ⟨.polynomial 95, [20, 104, 11], ⟨89, true, (108991/200000)⟩⟩, ⟨.polynomial 114, [20, 34, 98], ⟨124, true, (270497/500000)⟩⟩, ⟨.polynomial 136, [92, 104, 31], ⟨126, false, (147031/250000)⟩⟩]
def state94 : List Endpoint := [⟨126, false, (147031/250000)⟩, ⟨124, true, (270497/500000)⟩, ⟨89, true, (108991/200000)⟩, ⟨16, true, (176009/500000)⟩, ⟨58, true, (282817/500000)⟩, ⟨15, true, (406003/1000000)⟩, ⟨39, true, (16583/31250)⟩, ⟨37, true, (286009/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 35, [105, 21, 97], ⟨257, true, (198813/500000)⟩⟩, ⟨.polynomial 36, [106, 17, 40], ⟨259, true, (496207/1000000)⟩⟩, ⟨.polynomial 37, [38, 23, 68], ⟨126, true, (89087/200000)⟩⟩, ⟨.polynomial 37, [3, 24, 69], ⟨127, false, (134161/500000)⟩⟩, ⟨.polynomial 106, [83, 90, 49], ⟨138, false, (579097/1000000)⟩⟩, ⟨.polynomial 38, [48, 72, 102], ⟨357, true, (21989/50000)⟩⟩, ⟨.polynomial 39, [49, 39, 45], ⟨359, true, (485743/1000000)⟩⟩, ⟨.polynomial 121, [83, 40, 80], ⟨139, false, (622543/1000000)⟩⟩]
def state95 : List Endpoint := [⟨139, false, (622543/1000000)⟩, ⟨359, true, (485743/1000000)⟩, ⟨357, true, (21989/50000)⟩, ⟨138, false, (579097/1000000)⟩, ⟨127, false, (134161/500000)⟩, ⟨126, true, (89087/200000)⟩, ⟨259, true, (496207/1000000)⟩, ⟨257, true, (198813/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 41, [110, 23, 104], ⟨139, true, (337647/1000000)⟩⟩, ⟨.polynomial 42, [50, 28, 41], ⟨145, true, (403539/1000000)⟩⟩, ⟨.polynomial 137, [51, 85, 107], ⟨457, true, (63453/200000)⟩⟩, ⟨.polynomial 97, [52, 110, 50], ⟨459, true, (152983/500000)⟩⟩, ⟨.polynomial 43, [44, 52, 77], ⟨158, true, (601029/1000000)⟩⟩, ⟨.polynomial 44, [110, 53, 77], ⟨578, true, (87441/200000)⟩⟩, ⟨.polynomial 45, [19], ⟨13, true, (406003/1000000)⟩⟩, ⟨.polynomial 46, [5], ⟨134, false, (596461/1000000)⟩⟩]
def state96 : List Endpoint := [⟨134, false, (596461/1000000)⟩, ⟨13, true, (406003/1000000)⟩, ⟨578, true, (87441/200000)⟩, ⟨158, true, (601029/1000000)⟩, ⟨459, true, (152983/500000)⟩, ⟨457, true, (63453/200000)⟩, ⟨145, true, (403539/1000000)⟩, ⟨139, true, (337647/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨134, false, (596461/1000000)⟩, ⟨13, true, (406003/1000000)⟩, ⟨578, true, (87441/200000)⟩, ⟨158, true, (601029/1000000)⟩, ⟨459, true, (152983/500000)⟩, ⟨457, true, (63453/200000)⟩, ⟨145, true, (403539/1000000)⟩, ⟨139, true, (337647/1000000)⟩, ⟨139, false, (622543/1000000)⟩, ⟨359, true, (485743/1000000)⟩, ⟨357, true, (21989/50000)⟩, ⟨138, false, (579097/1000000)⟩, ⟨127, false, (134161/500000)⟩, ⟨126, true, (89087/200000)⟩, ⟨259, true, (496207/1000000)⟩, ⟨257, true, (198813/500000)⟩, ⟨124, true, (270497/500000)⟩, ⟨89, true, (108991/200000)⟩, ⟨16, true, (176009/500000)⟩, ⟨58, true, (282817/500000)⟩, ⟨39, true, (16583/31250)⟩, ⟨35, true, (595823/1000000)⟩, ⟨29, true, (163279/500000)⟩, ⟨25, true, (128223/250000)⟩, ⟨25, false, (683001/1000000)⟩, ⟨123, true, (245777/1000000)⟩, ⟨235, false, (623407/1000000)⟩, ⟨789, true, (84473/500000)⟩, ⟨379, true, (151647/1000000)⟩, ⟨128, true, (80661/250000)⟩, ⟨18, true, (366849/1000000)⟩, ⟨146, true, (30187/200000)⟩, ⟨246, true, (39551/200000)⟩, ⟨267, true, (105813/500000)⟩, ⟨247, true, (322361/1000000)⟩, ⟨67, true, (2539/25000)⟩, ⟨47, true, (24357/100000)⟩, ⟨27, true, (70279/500000)⟩, ⟨26, true, (81723/250000)⟩, ⟨258, true, (11781/40000)⟩, ⟨46, true, (230587/1000000)⟩, ⟨156, true, (79103/500000)⟩, ⟨369, true, (12719/50000)⟩, ⟨157, true, (170721/1000000)⟩, ⟨189, true, (127267/500000)⟩, ⟨127, true, (125633/1000000)⟩, ⟨345, true, (74939/500000)⟩, ⟨245, true, (212943/1000000)⟩, ⟨478, true, (187/1000)⟩, ⟨148, true, (34029/125000)⟩, ⟨48, true, (220139/1000000)⟩, ⟨358, true, (14841/100000)⟩, ⟨239, true, (206639/1000000)⟩, ⟨234, true, (55481/500000)⟩, ⟨235, true, (185531/1000000)⟩, ⟨134, true, (457717/1000000)⟩, ⟨135, true, (354013/500000)⟩, ⟨167, true, (6761/62500)⟩, ⟨367, true, (46797/200000)⟩, ⟨169, true, (4147/31250)⟩, ⟨579, true, (45781/250000)⟩, ⟨257, false, (520977/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 54, 58, 60, 61, 62, 63, 64, 66, 67, 72, 78, 82, 83, 85, 86, 88, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 46, [55], ⟨145, false, (542283/1000000)⟩⟩, ⟨.polynomial 47, [47], ⟨135, false, (425061/500000)⟩⟩, ⟨.polynomial 47, [58], ⟨345, false, (145987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [27, 87, 91, 41, 4, 28, 1], ⟨136, false, (264931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,8, true⟩, [28, 88, 92, 42, 34, 33, 71], ⟨168, false, (10247/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [79, 88, 91, 42, 45, 37, 83], ⟨467, true, (33039/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [78, 47, 19, 90, 59, 52, 61], ⟨346, true, (42509/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [79, 48, 20, 91, 61, 63], ⟨356, true, (56711/500000)⟩⟩]
def state97 : List Endpoint := [⟨356, true, (56711/500000)⟩, ⟨346, true, (42509/250000)⟩, ⟨467, true, (33039/250000)⟩, ⟨168, false, (10247/20000)⟩, ⟨136, false, (264931/500000)⟩, ⟨345, false, (145987/500000)⟩, ⟨135, false, (425061/500000)⟩, ⟨145, false, (542283/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 1,9, false⟩, [80, 49, 21, 92, 78, 72], ⟨169, false, (42311/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [81, 52, 54, 24, 62, 55, 64], ⟨347, true, (281059/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [71, 86, 43, 94, 82, 22], ⟨126, false, (58757/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,9, false⟩, [72, 87, 44, 95, 63, 80, 39], ⟨369, false, (210099/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [73, 88, 45, 96, 59, 17], ⟨456, true, (94647/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, false⟩, [74, 89, 46, 97, 29, 12, 92], ⟨146, false, (117751/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [75, 90, 47, 98, 53, 16], ⟨568, true, (130621/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,9, false⟩, [76, 91, 48, 99, 29, 75], ⟨569, true, (121267/1000000)⟩⟩]
def state98 : List Endpoint := [⟨569, true, (121267/1000000)⟩, ⟨568, true, (130621/1000000)⟩, ⟨146, false, (117751/500000)⟩, ⟨456, true, (94647/1000000)⟩, ⟨369, false, (210099/500000)⟩, ⟨126, false, (58757/100000)⟩, ⟨347, true, (281059/1000000)⟩, ⟨169, false, (42311/125000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [16, 95, 97, 6, 70, 63, 88], ⟨257, false, (64433/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [17, 96, 98, 7, 63, 15], ⟨357, false, (140413/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [18, 97, 99, 8, 74, 24], ⟨157, true, (86657/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 98, 100, 9, 28, 23, 96], ⟨579, true, (187441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 6,9, false⟩, [20, 99, 101, 10, 62, 98, 79], ⟨679, true, (136871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,5, true⟩, [3, 97, 79, 13, 75, 4], ⟨256, false, (184649/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 98, 80, 14, 29, 99, 97], ⟨169, true, (133509/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [19, 80, 81, 104, 24, 41], ⟨17, true, (72337/500000)⟩⟩]
def state99 : List Endpoint := [⟨17, true, (72337/500000)⟩, ⟨169, true, (133509/1000000)⟩, ⟨256, false, (184649/1000000)⟩, ⟨679, true, (136871/1000000)⟩, ⟨579, true, (187441/1000000)⟩, ⟨157, true, (86657/500000)⟩, ⟨357, false, (140413/250000)⟩, ⟨257, false, (64433/125000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [20, 81, 82, 105, 78, 96, 2], ⟨257, false, (128797/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [21, 82, 83, 106, 50, 38], ⟨127, true, (128359/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [25, 67, 57, 13, 79, 80, 51], ⟨236, true, (77623/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [95, 11, 105, 14, 116, 48, 47], ⟨36, true, (49161/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [96, 12, 106, 15, 78, 47, 45], ⟨68, true, (176109/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [97, 13, 107, 16, 84, 85, 36], ⟨136, true, (440593/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [98, 14, 108, 17, 20, 40, 58], ⟨367, true, (48181/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [99, 15, 109, 18, 110, 12, 106], ⟨167, true, (10869/100000)⟩⟩]
def state100 : List Endpoint := [⟨167, true, (10869/100000)⟩, ⟨367, true, (48181/200000)⟩, ⟨136, true, (440593/1000000)⟩, ⟨68, true, (176109/500000)⟩, ⟨36, true, (49161/125000)⟩, ⟨236, true, (77623/500000)⟩, ⟨127, true, (128359/1000000)⟩, ⟨257, false, (128797/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨167, true, (10869/100000)⟩, ⟨367, true, (48181/200000)⟩, ⟨136, true, (440593/1000000)⟩, ⟨68, true, (176109/500000)⟩, ⟨36, true, (49161/125000)⟩, ⟨236, true, (77623/500000)⟩, ⟨127, true, (128359/1000000)⟩, ⟨257, false, (128797/250000)⟩, ⟨17, true, (72337/500000)⟩, ⟨169, true, (133509/1000000)⟩, ⟨679, true, (136871/1000000)⟩, ⟨579, true, (187441/1000000)⟩, ⟨157, true, (86657/500000)⟩, ⟨357, false, (140413/250000)⟩, ⟨569, true, (121267/1000000)⟩, ⟨568, true, (130621/1000000)⟩, ⟨146, false, (117751/500000)⟩, ⟨456, true, (94647/1000000)⟩, ⟨369, false, (210099/500000)⟩, ⟨126, false, (58757/100000)⟩, ⟨347, true, (281059/1000000)⟩, ⟨169, false, (42311/125000)⟩, ⟨356, true, (56711/500000)⟩, ⟨346, true, (42509/250000)⟩, ⟨467, true, (33039/250000)⟩, ⟨168, false, (10247/20000)⟩, ⟨136, false, (264931/500000)⟩, ⟨345, false, (145987/500000)⟩, ⟨135, false, (425061/500000)⟩, ⟨145, false, (542283/1000000)⟩, ⟨134, false, (596461/1000000)⟩, ⟨13, true, (406003/1000000)⟩, ⟨578, true, (87441/200000)⟩, ⟨158, true, (601029/1000000)⟩, ⟨139, true, (337647/1000000)⟩, ⟨139, false, (622543/1000000)⟩, ⟨138, false, (579097/1000000)⟩, ⟨257, true, (198813/500000)⟩, ⟨29, true, (163279/500000)⟩, ⟨25, true, (128223/250000)⟩, ⟨123, true, (245777/1000000)⟩, ⟨235, false, (623407/1000000)⟩, ⟨789, true, (84473/500000)⟩, ⟨128, true, (80661/250000)⟩, ⟨146, true, (30187/200000)⟩, ⟨267, true, (105813/500000)⟩, ⟨247, true, (322361/1000000)⟩, ⟨67, true, (2539/25000)⟩, ⟨47, true, (24357/100000)⟩, ⟨258, true, (11781/40000)⟩, ⟨46, true, (230587/1000000)⟩, ⟨156, true, (79103/500000)⟩, ⟨369, true, (12719/50000)⟩, ⟨189, true, (127267/500000)⟩, ⟨345, true, (74939/500000)⟩, ⟨478, true, (187/1000)⟩, ⟨148, true, (34029/125000)⟩, ⟨358, true, (14841/100000)⟩, ⟨234, true, (55481/500000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 43, 47, 54, 55, 57, 58, 59, 61, 63, 65, 66, 67, 68, 71, 72, 73, 74, 76, 78, 80, 81, 83, 85, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [64, 14, 73, 17, 56, 33, 53], ⟨168, true, (65347/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [65, 15, 74, 18, 56, 33, 43], ⟨678, true, (225953/1000000)⟩⟩, ⟨.polynomial 53, [73, 2], ⟨125, true, (35427/50000)⟩⟩, ⟨.polynomial 57, [7, 86, 25], ⟨35, true, (59971/100000)⟩⟩, ⟨.polynomial 138, [54, 87, 21], ⟨45, true, (209117/500000)⟩⟩, ⟨.polynomial 117, [53, 13, 79], ⟨14, true, (120311/250000)⟩⟩, ⟨.polynomial 59, [88, 14, 18], ⟨15, true, (102747/250000)⟩⟩, ⟨.polynomial 60, [90, 10, 22], ⟨58, true, (575839/1000000)⟩⟩]
def state101 : List Endpoint := [⟨58, true, (575839/1000000)⟩, ⟨15, true, (102747/250000)⟩, ⟨14, true, (120311/250000)⟩, ⟨45, true, (209117/500000)⟩, ⟨35, true, (59971/100000)⟩, ⟨125, true, (35427/50000)⟩, ⟨678, true, (225953/1000000)⟩, ⟨168, true, (65347/200000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 62, [16, 55, 8], ⟨16, true, (88731/250000)⟩⟩, ⟨.polynomial 107, [55, 15, 83], ⟨124, true, (13593/25000)⟩⟩, ⟨.polynomial 139, [16, 55, 10], ⟨126, true, (17947/40000)⟩⟩, ⟨.polynomial 99, [17, 89, 81], ⟨129, true, (314359/1000000)⟩⟩, ⟨.polynomial 115, [32, 88, 86], ⟨134, true, (467059/1000000)⟩⟩, ⟨.polynomial 140, [35, 15, 64], ⟨135, true, (712221/1000000)⟩⟩, ⟨.polynomial 141, [36, 15, 85], ⟨357, true, (447327/1000000)⟩⟩, ⟨.polynomial 122, [37, 67, 29], ⟨359, true, (489069/1000000)⟩⟩]
def state102 : List Endpoint := [⟨359, true, (489069/1000000)⟩, ⟨357, true, (447327/1000000)⟩, ⟨135, true, (712221/1000000)⟩, ⟨134, true, (467059/1000000)⟩, ⟨129, true, (314359/1000000)⟩, ⟨126, true, (17947/40000)⟩, ⟨124, true, (13593/25000)⟩, ⟨16, true, (88731/250000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 123, [92, 17, 16], ⟨136, true, (88519/200000)⟩⟩, ⟨.polynomial 123, [43, 93, 17], ⟨367, false, (82043/250000)⟩⟩, ⟨.polynomial 64, [35, 62, 69], ⟨145, true, (100947/250000)⟩⟩, ⟨.polynomial 65, [36, 43, 90], ⟨457, true, (319803/1000000)⟩⟩, ⟨.polynomial 66, [71, 35, 19], ⟨158, true, (307781/500000)⟩⟩, ⟨.polynomial 67, [92, 36, 19], ⟨578, true, (224787/500000)⟩⟩, ⟨.polynomial 124, [107, 79, 18, 102, 63], ⟨38, true, (27901/250000)⟩⟩, ⟨.polynomial 71, [81, 9, 63, 77, 53], ⟨235, true, (38851/200000)⟩⟩]
def state103 : List Endpoint := [⟨235, true, (38851/200000)⟩, ⟨38, true, (27901/250000)⟩, ⟨578, true, (224787/500000)⟩, ⟨158, true, (307781/500000)⟩, ⟨457, true, (319803/1000000)⟩, ⟨145, true, (100947/250000)⟩, ⟨367, false, (82043/250000)⟩, ⟨136, true, (88519/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 108, [64, 101, 104, 11, 60], ⟨234, true, (114477/1000000)⟩⟩, ⟨.polynomial 2, [65, 82, 105, 11, 66], ⟨138, true, (164759/1000000)⟩⟩, ⟨.polynomial 125, [2, 60, 66, 10, 54], ⟨239, true, (109273/500000)⟩⟩, ⟨.polynomial 72, [81, 1, 104, 13, 57], ⟨358, true, (152449/1000000)⟩⟩, ⟨.polynomial 3, [112, 103, 23, 105, 55], ⟨48, true, (223323/1000000)⟩⟩, ⟨.polynomial 142, [4, 85, 19, 106, 59], ⟨248, true, (5481/40000)⟩⟩, ⟨.polynomial 4, [17, 105, 107, 11, 57], ⟨148, true, (277383/1000000)⟩⟩, ⟨.polynomial 143, [7, 102, 110, 16, 38], ⟨356, true, (14477/125000)⟩⟩]
def state104 : List Endpoint := [⟨356, true, (14477/125000)⟩, ⟨148, true, (277383/1000000)⟩, ⟨248, true, (5481/40000)⟩, ⟨48, true, (223323/1000000)⟩, ⟨358, true, (152449/1000000)⟩, ⟨239, true, (109273/500000)⟩, ⟨138, true, (164759/1000000)⟩, ⟨234, true, (114477/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨356, true, (14477/125000)⟩, ⟨148, true, (277383/1000000)⟩, ⟨248, true, (5481/40000)⟩, ⟨48, true, (223323/1000000)⟩, ⟨358, true, (152449/1000000)⟩, ⟨239, true, (109273/500000)⟩, ⟨138, true, (164759/1000000)⟩, ⟨234, true, (114477/1000000)⟩, ⟨235, true, (38851/200000)⟩, ⟨38, true, (27901/250000)⟩, ⟨578, true, (224787/500000)⟩, ⟨158, true, (307781/500000)⟩, ⟨457, true, (319803/1000000)⟩, ⟨145, true, (100947/250000)⟩, ⟨367, false, (82043/250000)⟩, ⟨136, true, (88519/200000)⟩, ⟨357, true, (447327/1000000)⟩, ⟨135, true, (712221/1000000)⟩, ⟨134, true, (467059/1000000)⟩, ⟨129, true, (314359/1000000)⟩, ⟨126, true, (17947/40000)⟩, ⟨124, true, (13593/25000)⟩, ⟨16, true, (88731/250000)⟩, ⟨58, true, (575839/1000000)⟩, ⟨15, true, (102747/250000)⟩, ⟨14, true, (120311/250000)⟩, ⟨45, true, (209117/500000)⟩, ⟨125, true, (35427/50000)⟩, ⟨678, true, (225953/1000000)⟩, ⟨168, true, (65347/200000)⟩, ⟨167, true, (10869/100000)⟩, ⟨367, true, (48181/200000)⟩, ⟨236, true, (77623/500000)⟩, ⟨257, false, (128797/250000)⟩, ⟨169, true, (133509/1000000)⟩, ⟨679, true, (136871/1000000)⟩, ⟨579, true, (187441/1000000)⟩, ⟨357, false, (140413/250000)⟩, ⟨146, false, (117751/500000)⟩, ⟨369, false, (210099/500000)⟩, ⟨126, false, (58757/100000)⟩, ⟨169, false, (42311/125000)⟩, ⟨346, true, (42509/250000)⟩, ⟨467, true, (33039/250000)⟩, ⟨168, false, (10247/20000)⟩, ⟨136, false, (264931/500000)⟩, ⟨135, false, (425061/500000)⟩, ⟨145, false, (542283/1000000)⟩, ⟨134, false, (596461/1000000)⟩, ⟨13, true, (406003/1000000)⟩, ⟨139, true, (337647/1000000)⟩, ⟨139, false, (622543/1000000)⟩, ⟨257, true, (198813/500000)⟩, ⟨29, true, (163279/500000)⟩, ⟨25, true, (128223/250000)⟩, ⟨123, true, (245777/1000000)⟩, ⟨128, true, (80661/250000)⟩, ⟨146, true, (30187/200000)⟩, ⟨258, true, (11781/40000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 37, 39, 41, 42, 43, 45, 48, 50, 51, 53, 55, 56, 57, 58, 60, 61, 62, 63, 66, 67, 69, 70, 71, 72, 75, 76, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 100, [27, 75, 58, 13, 63], ⟨245, true, (110921/500000)⟩⟩, ⟨.polynomial 126, [0, 72, 80, 13, 34], ⟨456, true, (3911/40000)⟩⟩, ⟨.polynomial 110, [81, 12, 60, 73, 35], ⟨568, true, (67161/500000)⟩⟩, ⟨.polynomial 76, [20, 78, 7, 16, 66], ⟨345, true, (9587/62500)⟩⟩, ⟨.polynomial 127, [53, 15, 28, 10, 50], ⟨18, true, (373633/1000000)⟩⟩, ⟨.polynomial 77, [54, 35, 27, 81, 50], ⟨17, true, (72789/500000)⟩⟩, ⟨.polynomial 144, [61, 36, 26, 82, 51], ⟨127, true, (64583/500000)⟩⟩, ⟨.polynomial 80, [63, 79, 26, 18, 74], ⟨189, true, (266299/1000000)⟩⟩]
def state105 : List Endpoint := [⟨189, true, (266299/1000000)⟩, ⟨127, true, (64583/500000)⟩, ⟨17, true, (72789/500000)⟩, ⟨18, true, (373633/1000000)⟩, ⟨345, true, (9587/62500)⟩, ⟨568, true, (67161/500000)⟩, ⟨456, true, (3911/40000)⟩, ⟨245, true, (110921/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 128, [26, 42, 58, 65, 53], ⟨149, true, (42773/200000)⟩⟩, ⟨.polynomial 129, [51, 43, 24, 82, 47], ⟨369, true, (33897/125000)⟩⟩, ⟨.polynomial 129, [52, 44, 25, 83, 49], ⟨146, true, (75991/500000)⟩⟩, ⟨.polynomial 130, [11, 41, 26, 82, 25], ⟨156, true, (20473/125000)⟩⟩, ⟨.polynomial 145, [12, 47, 2, 83, 26], ⟨569, true, (125151/1000000)⟩⟩, ⟨.polynomial 146, [29, 43, 89, 84, 27], ⟨157, true, (174509/1000000)⟩⟩, ⟨.polynomial 147, [63, 93, 29, 68, 36, 22, 81], ⟨36, true, (99397/250000)⟩⟩, ⟨.polynomial 131, [40, 94, 4, 69, 37, 14, 82], ⟨46, true, (60001/250000)⟩⟩]
def state106 : List Endpoint := [⟨46, true, (60001/250000)⟩, ⟨36, true, (99397/250000)⟩, ⟨157, true, (174509/1000000)⟩, ⟨569, true, (125151/1000000)⟩, ⟨156, true, (20473/125000)⟩, ⟨146, true, (75991/500000)⟩, ⟨369, true, (33897/125000)⟩, ⟨149, true, (42773/200000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 132, [38, 74, 45, 70, 11, 95, 83], ⟨68, true, (365603/1000000)⟩⟩, ⟨.polynomial 14, [51, 16, 90, 44, 8, 96, 83], ⟨146, true, (76629/500000)⟩⟩, ⟨.polynomial 15, [14, 38, 31, 50, 36, 97, 64], ⟨246, true, (205789/1000000)⟩⟩, ⟨.polynomial 84, [46, 96, 30, 26, 75, 15, 67], ⟨258, true, (38949/125000)⟩⟩, ⟨.polynomial 85, [74, 35, 99, 69, 103, 75, 66], ⟨26, true, (169163/500000)⟩⟩, ⟨.polynomial 133, [99, 70, 102, 76, 74, 97, 72], ⟨27, true, (146151/1000000)⟩⟩, ⟨.polynomial 116, [48, 98, 34, 71, 104, 40, 68], ⟨47, true, (249579/1000000)⟩⟩, ⟨.polynomial 111, [106, 99, 94, 72, 105, 38, 69], ⟨67, true, (103007/1000000)⟩⟩]
def state107 : List Endpoint := [⟨67, true, (103007/1000000)⟩, ⟨47, true, (249579/1000000)⟩, ⟨27, true, (146151/1000000)⟩, ⟨26, true, (169163/500000)⟩, ⟨258, true, (38949/125000)⟩, ⟨246, true, (205789/1000000)⟩, ⟨146, true, (76629/500000)⟩, ⟨68, true, (365603/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 86, [106, 30, 34, 73, 47, 100, 70], ⟨78, true, (147863/500000)⟩⟩, ⟨.polynomial 18, [24, 101, 37, 80, 77, 43, 71], ⟨247, true, (167591/500000)⟩⟩, ⟨.polynomial 20, [105, 100, 97, 47, 78, 8, 73], ⟨267, true, (221571/1000000)⟩⟩, ⟨.polynomial 22, [54, 100, 99, 8, 46, 25, 93], ⟨146, true, (76873/500000)⟩⟩, ⟨.polynomial 134, [77, 38, 34, 110, 37, 14, 65], ⟨18, true, (193471/500000)⟩⟩, ⟨.polynomial 113, [84, 39, 35, 81, 109, 15, 66], ⟨128, true, (34227/100000)⟩⟩, ⟨.polynomial 89, [105, 45, 34, 2, 107, 18, 74], ⟨345, true, (77907/500000)⟩⟩, ⟨.polynomial 30, [39, 101, 48, 109, 86, 67, 98], ⟨379, true, (155327/1000000)⟩⟩]
def state108 : List Endpoint := [⟨379, true, (155327/1000000)⟩, ⟨345, true, (77907/500000)⟩, ⟨128, true, (34227/100000)⟩, ⟨18, true, (193471/500000)⟩, ⟨146, true, (76873/500000)⟩, ⟨267, true, (221571/1000000)⟩, ⟨247, true, (167591/500000)⟩, ⟨78, true, (147863/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨379, true, (155327/1000000)⟩, ⟨345, true, (77907/500000)⟩, ⟨128, true, (34227/100000)⟩, ⟨18, true, (193471/500000)⟩, ⟨146, true, (76873/500000)⟩, ⟨267, true, (221571/1000000)⟩, ⟨247, true, (167591/500000)⟩, ⟨78, true, (147863/500000)⟩, ⟨67, true, (103007/1000000)⟩, ⟨47, true, (249579/1000000)⟩, ⟨27, true, (146151/1000000)⟩, ⟨26, true, (169163/500000)⟩, ⟨258, true, (38949/125000)⟩, ⟨246, true, (205789/1000000)⟩, ⟨68, true, (365603/1000000)⟩, ⟨46, true, (60001/250000)⟩, ⟨36, true, (99397/250000)⟩, ⟨157, true, (174509/1000000)⟩, ⟨569, true, (125151/1000000)⟩, ⟨156, true, (20473/125000)⟩, ⟨369, true, (33897/125000)⟩, ⟨149, true, (42773/200000)⟩, ⟨189, true, (266299/1000000)⟩, ⟨127, true, (64583/500000)⟩, ⟨17, true, (72789/500000)⟩, ⟨568, true, (67161/500000)⟩, ⟨456, true, (3911/40000)⟩, ⟨245, true, (110921/500000)⟩, ⟨356, true, (14477/125000)⟩, ⟨148, true, (277383/1000000)⟩, ⟨248, true, (5481/40000)⟩, ⟨48, true, (223323/1000000)⟩, ⟨358, true, (152449/1000000)⟩, ⟨239, true, (109273/500000)⟩, ⟨234, true, (114477/1000000)⟩, ⟨235, true, (38851/200000)⟩, ⟨158, true, (307781/500000)⟩, ⟨136, true, (88519/200000)⟩, ⟨134, true, (467059/1000000)⟩, ⟨16, true, (88731/250000)⟩, ⟨15, true, (102747/250000)⟩, ⟨678, true, (225953/1000000)⟩, ⟨168, true, (65347/200000)⟩, ⟨167, true, (10869/100000)⟩, ⟨367, true, (48181/200000)⟩, ⟨257, false, (128797/250000)⟩, ⟨169, true, (133509/1000000)⟩, ⟨579, true, (187441/1000000)⟩, ⟨126, false, (58757/100000)⟩, ⟨169, false, (42311/125000)⟩, ⟨467, true, (33039/250000)⟩, ⟨136, false, (264931/500000)⟩, ⟨134, false, (596461/1000000)⟩, ⟨13, true, (406003/1000000)⟩, ⟨25, true, (128223/250000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 47, 50, 54, 56, 60, 61, 62, 63, 65, 66, 68, 72, 73, 75, 77, 80, 81, 86, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 91, [36, 74, 2, 47, 12, 66, 63], ⟨789, true, (179167/1000000)⟩⟩, ⟨.polynomial 103, [59, 55, 65], ⟨235, false, (612603/1000000)⟩⟩, ⟨.polynomial 92, [83, 58, 55], ⟨123, true, (250003/1000000)⟩⟩, ⟨.polynomial 120, [59, 43, 66], ⟨25, false, (338671/500000)⟩⟩, ⟨.polynomial 120, [58, 60, 67], ⟨15, false, (287719/500000)⟩⟩, ⟨.polynomial 31, [16, 84, 80], ⟨25, true, (262163/500000)⟩⟩, ⟨.polynomial 148, [17, 45, 54], ⟨12, true, (1321/12500)⟩⟩, ⟨.polynomial 93, [23, 86, 35], ⟨35, true, (151601/250000)⟩⟩]
def state109 : List Endpoint := [⟨35, true, (151601/250000)⟩, ⟨12, true, (1321/12500)⟩, ⟨25, true, (262163/500000)⟩, ⟨15, false, (287719/500000)⟩, ⟨25, false, (338671/500000)⟩, ⟨123, true, (250003/1000000)⟩, ⟨235, false, (612603/1000000)⟩, ⟨789, true, (179167/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 33, [86, 32, 25], ⟨15, true, (413087/1000000)⟩⟩, ⟨.polynomial 34, [88, 23, 34], ⟨58, true, (23717/40000)⟩⟩, ⟨.polynomial 94, [34, 18, 53], ⟨16, true, (14291/40000)⟩⟩, ⟨.polynomial 95, [18, 88, 10], ⟨89, true, (567893/1000000)⟩⟩, ⟨.polynomial 114, [18, 35, 82], ⟨124, true, (139337/250000)⟩⟩, ⟨.polynomial 35, [88, 18, 80], ⟨257, true, (407571/1000000)⟩⟩, ⟨.polynomial 37, [37, 19, 57], ⟨126, true, (459427/1000000)⟩⟩, ⟨.polynomial 106, [67, 72, 44], ⟨138, false, (284039/500000)⟩⟩]
def state110 : List Endpoint := [⟨138, false, (284039/500000)⟩, ⟨126, true, (459427/1000000)⟩, ⟨257, true, (407571/1000000)⟩, ⟨124, true, (139337/250000)⟩, ⟨89, true, (567893/1000000)⟩, ⟨16, true, (14291/40000)⟩, ⟨58, true, (23717/40000)⟩, ⟨15, true, (413087/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 149, [44, 53, 35], ⟨135, true, (144439/200000)⟩⟩, ⟨.polynomial 38, [45, 61, 84], ⟨357, true, (449721/1000000)⟩⟩, ⟨.polynomial 39, [46, 38, 36], ⟨359, true, (512143/1000000)⟩⟩, ⟨.polynomial 121, [70, 39, 68], ⟨139, false, (298587/500000)⟩⟩, ⟨.polynomial 41, [92, 20, 86], ⟨139, true, (341327/1000000)⟩⟩, ⟨.polynomial 42, [47, 25, 40], ⟨145, true, (83061/200000)⟩⟩, ⟨.polynomial 137, [48, 72, 89], ⟨457, true, (322931/1000000)⟩⟩, ⟨.polynomial 97, [49, 92, 41], ⟨459, true, (157963/500000)⟩⟩]
def state111 : List Endpoint := [⟨459, true, (157963/500000)⟩, ⟨457, true, (322931/1000000)⟩, ⟨145, true, (83061/200000)⟩, ⟨139, true, (341327/1000000)⟩, ⟨139, false, (298587/500000)⟩, ⟨359, true, (512143/1000000)⟩, ⟨357, true, (449721/1000000)⟩, ⟨135, true, (144439/200000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 43, [43, 49, 66], ⟨158, true, (624841/1000000)⟩⟩, ⟨.polynomial 44, [92, 50, 66], ⟨578, true, (18131/40000)⟩⟩, ⟨.polynomial 45, [17], ⟨13, true, (413087/1000000)⟩⟩, ⟨.polynomial 46, [5], ⟨134, false, (116939/200000)⟩⟩, ⟨.polynomial 46, [66], ⟨145, false, (532941/1000000)⟩⟩, ⟨.polynomial 47, [30], ⟨135, false, (422093/500000)⟩⟩, ⟨.polynomial 47, [13], ⟨345, false, (55561/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [27, 106, 110, 42, 4, 28, 1], ⟨136, false, (521327/1000000)⟩⟩]
def state112 : List Endpoint := [⟨136, false, (521327/1000000)⟩, ⟨345, false, (55561/200000)⟩, ⟨135, false, (422093/500000)⟩, ⟨145, false, (532941/1000000)⟩, ⟨134, false, (116939/200000)⟩, ⟨13, true, (413087/1000000)⟩, ⟨578, true, (18131/40000)⟩, ⟨158, true, (624841/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,8, true⟩, [28, 107, 111, 43, 35, 34, 91], ⟨168, false, (63027/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [98, 107, 110, 43, 48, 46, 102], ⟨467, true, (2109/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, false⟩, [29, 51, 58, 112, 28, 27], ⟨27, true, (74863/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [98, 54, 20, 110, 69, 36, 73], ⟨346, true, (17617/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [99, 55, 21, 111, 71, 19], ⟨356, true, (117927/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [100, 56, 22, 112, 67, 108, 66], ⟨468, true, (122021/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [101, 55, 61, 24, 72, 39, 76], ⟨347, true, (292049/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [102, 56, 62, 25, 69, 110, 68], ⟨478, true, (23961/125000)⟩⟩]
def state113 : List Endpoint := [⟨478, true, (23961/125000)⟩, ⟨347, true, (292049/1000000)⟩, ⟨468, true, (122021/1000000)⟩, ⟨356, true, (117927/1000000)⟩, ⟨346, true, (17617/100000)⟩, ⟨27, true, (74863/500000)⟩, ⟨467, true, (2109/15625)⟩, ⟨168, false, (63027/125000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨478, true, (23961/125000)⟩, ⟨347, true, (292049/1000000)⟩, ⟨468, true, (122021/1000000)⟩, ⟨356, true, (117927/1000000)⟩, ⟨346, true, (17617/100000)⟩, ⟨27, true, (74863/500000)⟩, ⟨467, true, (2109/15625)⟩, ⟨168, false, (63027/125000)⟩, ⟨136, false, (521327/1000000)⟩, ⟨345, false, (55561/200000)⟩, ⟨135, false, (422093/500000)⟩, ⟨145, false, (532941/1000000)⟩, ⟨134, false, (116939/200000)⟩, ⟨13, true, (413087/1000000)⟩, ⟨578, true, (18131/40000)⟩, ⟨158, true, (624841/1000000)⟩, ⟨459, true, (157963/500000)⟩, ⟨457, true, (322931/1000000)⟩, ⟨145, true, (83061/200000)⟩, ⟨139, true, (341327/1000000)⟩, ⟨139, false, (298587/500000)⟩, ⟨359, true, (512143/1000000)⟩, ⟨357, true, (449721/1000000)⟩, ⟨135, true, (144439/200000)⟩, ⟨138, false, (284039/500000)⟩, ⟨126, true, (459427/1000000)⟩, ⟨257, true, (407571/1000000)⟩, ⟨124, true, (139337/250000)⟩, ⟨89, true, (567893/1000000)⟩, ⟨16, true, (14291/40000)⟩, ⟨58, true, (23717/40000)⟩, ⟨35, true, (151601/250000)⟩, ⟨25, true, (262163/500000)⟩, ⟨123, true, (250003/1000000)⟩, ⟨235, false, (612603/1000000)⟩, ⟨789, true, (179167/1000000)⟩, ⟨379, true, (155327/1000000)⟩, ⟨345, true, (77907/500000)⟩, ⟨128, true, (34227/100000)⟩, ⟨146, true, (76873/500000)⟩, ⟨267, true, (221571/1000000)⟩, ⟨247, true, (167591/500000)⟩, ⟨67, true, (103007/1000000)⟩, ⟨47, true, (249579/1000000)⟩, ⟨258, true, (38949/125000)⟩, ⟨46, true, (60001/250000)⟩, ⟨156, true, (20473/125000)⟩, ⟨369, true, (33897/125000)⟩, ⟨149, true, (42773/200000)⟩, ⟨189, true, (266299/1000000)⟩, ⟨245, true, (110921/500000)⟩, ⟨148, true, (277383/1000000)⟩, ⟨48, true, (223323/1000000)⟩, ⟨358, true, (152449/1000000)⟩, ⟨239, true, (109273/500000)⟩, ⟨234, true, (114477/1000000)⟩, ⟨235, true, (38851/200000)⟩, ⟨134, true, (467059/1000000)⟩, ⟨167, true, (10869/100000)⟩, ⟨367, true, (48181/200000)⟩, ⟨257, false, (128797/250000)⟩, ⟨169, true, (133509/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 52, 55, 59, 60, 61, 62, 67, 69, 71, 72, 73, 74, 75, 78, 83, 84, 85, 86, 95, 96, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 3,9, false⟩, [60, 71, 40, 79, 54, 66, 36], ⟨369, false, (82729/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [61, 72, 41, 80, 51, 18], ⟨456, true, (4917/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, false⟩, [62, 73, 42, 81, 29, 13, 76], ⟨146, false, (223133/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [63, 74, 43, 82, 47, 17], ⟨568, true, (138071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [16, 78, 80, 5, 60, 54, 72], ⟨257, false, (15817/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [17, 79, 81, 6, 17], ⟨347, false, (79739/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [18, 80, 82, 7, 43, 16], ⟨357, false, (110171/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [19, 81, 83, 8, 16, 18], ⟨457, false, (50949/125000)⟩⟩]
def state114 : List Endpoint := [⟨457, false, (50949/125000)⟩, ⟨357, false, (110171/200000)⟩, ⟨347, false, (79739/200000)⟩, ⟨257, false, (15817/31250)⟩, ⟨568, true, (138071/1000000)⟩, ⟨146, false, (223133/1000000)⟩, ⟨456, true, (4917/50000)⟩, ⟨369, false, (82729/200000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [20, 82, 84, 9, 31, 26], ⟨157, true, (180927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 83, 85, 10, 30, 25, 81], ⟨579, true, (1561/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 6,9, false⟩, [22, 84, 86, 11, 57, 83, 71], ⟨679, true, (70787/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,5, true⟩, [4, 82, 70, 14, 67, 6], ⟨256, false, (83273/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [5, 83, 71, 15, 33, 2], ⟨569, true, (32059/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [6, 84, 72, 16, 32, 85, 83], ⟨169, true, (33731/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [22, 72, 73, 90, 27, 43], ⟨17, true, (149857/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [23, 73, 74, 91, 71, 83, 3], ⟨257, false, (251911/500000)⟩⟩]
def state115 : List Endpoint := [⟨257, false, (251911/500000)⟩, ⟨17, true, (149857/1000000)⟩, ⟨169, true, (33731/250000)⟩, ⟨569, true, (32059/250000)⟩, ⟨256, false, (83273/500000)⟩, ⟨679, true, (70787/500000)⟩, ⟨579, true, (1561/8000)⟩, ⟨157, true, (180927/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [24, 74, 75, 92, 49, 41], ⟨127, true, (419/3125)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [25, 75, 76, 93, 36, 3], ⟨179, true, (95231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [29, 64, 57, 16, 102, 49, 31], ⟨36, true, (400243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,4, true⟩, [11, 90, 25, 17, 28, 13], ⟨346, false, (66923/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,8, false⟩, [85, 7, 93, 18, 72, 50, 48], ⟨68, true, (45839/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [86, 8, 94, 19, 78, 44, 40], ⟨136, true, (89921/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [87, 9, 95, 20, 23, 44, 58], ⟨367, true, (31209/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [88, 10, 96, 21, 97, 14, 5], ⟨167, true, (55319/500000)⟩⟩]
def state116 : List Endpoint := [⟨167, true, (55319/500000)⟩, ⟨367, true, (31209/125000)⟩, ⟨136, true, (89921/200000)⟩, ⟨68, true, (45839/125000)⟩, ⟨346, false, (66923/250000)⟩, ⟨36, true, (400243/1000000)⟩, ⟨179, true, (95231/1000000)⟩, ⟨127, true, (419/3125)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,8, false⟩, [89, 11, 97, 22, 75, 39, 73], ⟨168, true, (339331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 7,8, false⟩, [90, 12, 98, 23, 25, 39, 60], ⟨678, true, (236091/1000000)⟩⟩, ⟨.polynomial 56, [31, 107, 104], ⟨29, true, (167863/500000)⟩⟩, ⟨.polynomial 57, [8, 110, 30], ⟨35, true, (61117/100000)⟩⟩, ⟨.polynomial 138, [73, 111, 26], ⟨45, true, (26959/62500)⟩⟩, ⟨.polynomial 117, [72, 14, 103], ⟨14, true, (123109/250000)⟩⟩, ⟨.polynomial 59, [112, 15, 21], ⟨15, true, (52973/125000)⟩⟩, ⟨.polynomial 60, [114, 10, 27], ⟨58, true, (597783/1000000)⟩⟩]
def state117 : List Endpoint := [⟨58, true, (597783/1000000)⟩, ⟨15, true, (52973/125000)⟩, ⟨14, true, (123109/250000)⟩, ⟨45, true, (26959/62500)⟩, ⟨35, true, (61117/100000)⟩, ⟨29, true, (167863/500000)⟩, ⟨678, true, (236091/1000000)⟩, ⟨168, true, (339331/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨58, true, (597783/1000000)⟩, ⟨15, true, (52973/125000)⟩, ⟨14, true, (123109/250000)⟩, ⟨45, true, (26959/62500)⟩, ⟨35, true, (61117/100000)⟩, ⟨29, true, (167863/500000)⟩, ⟨678, true, (236091/1000000)⟩, ⟨168, true, (339331/1000000)⟩, ⟨167, true, (55319/500000)⟩, ⟨367, true, (31209/125000)⟩, ⟨136, true, (89921/200000)⟩, ⟨346, false, (66923/250000)⟩, ⟨179, true, (95231/1000000)⟩, ⟨127, true, (419/3125)⟩, ⟨257, false, (251911/500000)⟩, ⟨17, true, (149857/1000000)⟩, ⟨169, true, (33731/250000)⟩, ⟨679, true, (70787/500000)⟩, ⟨579, true, (1561/8000)⟩, ⟨157, true, (180927/1000000)⟩, ⟨457, false, (50949/125000)⟩, ⟨357, false, (110171/200000)⟩, ⟨568, true, (138071/1000000)⟩, ⟨146, false, (223133/1000000)⟩, ⟨456, true, (4917/50000)⟩, ⟨369, false, (82729/200000)⟩, ⟨347, true, (292049/1000000)⟩, ⟨468, true, (122021/1000000)⟩, ⟨356, true, (117927/1000000)⟩, ⟨346, true, (17617/100000)⟩, ⟨467, true, (2109/15625)⟩, ⟨168, false, (63027/125000)⟩, ⟨136, false, (521327/1000000)⟩, ⟨345, false, (55561/200000)⟩, ⟨135, false, (422093/500000)⟩, ⟨145, false, (532941/1000000)⟩, ⟨134, false, (116939/200000)⟩, ⟨13, true, (413087/1000000)⟩, ⟨139, false, (298587/500000)⟩, ⟨138, false, (284039/500000)⟩, ⟨257, true, (407571/1000000)⟩, ⟨25, true, (262163/500000)⟩, ⟨123, true, (250003/1000000)⟩, ⟨235, false, (612603/1000000)⟩, ⟨379, true, (155327/1000000)⟩, ⟨345, true, (77907/500000)⟩, ⟨128, true, (34227/100000)⟩, ⟨146, true, (76873/500000)⟩, ⟨267, true, (221571/1000000)⟩, ⟨247, true, (167591/500000)⟩, ⟨67, true, (103007/1000000)⟩, ⟨258, true, (38949/125000)⟩, ⟨156, true, (20473/125000)⟩, ⟨149, true, (42773/200000)⟩, ⟨148, true, (277383/1000000)⟩, ⟨358, true, (152449/1000000)⟩, ⟨234, true, (114477/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 52, 56, 58, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 78, 80, 83, 85, 87, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.polynomial 61, [75, 74, 18], ⟨59, true, (3049/8000)⟩⟩, ⟨.polynomial 62, [16, 51, 9], ⟨16, true, (181751/500000)⟩⟩, ⟨.polynomial 107, [51, 15, 69], ⟨124, true, (281131/500000)⟩⟩, ⟨.polynomial 150, [43, 16, 22], ⟨125, true, (361289/500000)⟩⟩, ⟨.polynomial 139, [17, 52, 12], ⟨126, true, (466289/1000000)⟩⟩, ⟨.polynomial 99, [18, 76, 17], ⟨129, true, (322311/1000000)⟩⟩, ⟨.polynomial 115, [32, 75, 73], ⟨134, true, (478049/1000000)⟩⟩, ⟨.polynomial 140, [35, 17, 59], ⟨135, true, (182829/250000)⟩⟩]
def state118 : List Endpoint := [⟨135, true, (182829/250000)⟩, ⟨134, true, (478049/1000000)⟩, ⟨129, true, (322311/1000000)⟩, ⟨126, true, (466289/1000000)⟩, ⟨125, true, (361289/500000)⟩, ⟨124, true, (281131/500000)⟩, ⟨16, true, (181751/500000)⟩, ⟨59, true, (3049/8000)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 141, [36, 17, 72], ⟨357, true, (460599/1000000)⟩⟩, ⟨.polynomial 123, [78, 18, 17], ⟨136, true, (45331/100000)⟩⟩, ⟨.polynomial 123, [42, 79, 18], ⟨367, false, (317689/1000000)⟩⟩, ⟨.polynomial 151, [80, 55, 23], ⟨139, true, (171779/500000)⟩⟩, ⟨.polynomial 64, [36, 59, 64], ⟨145, true, (41587/100000)⟩⟩, ⟨.polynomial 65, [37, 43, 77], ⟨457, true, (81579/250000)⟩⟩, ⟨.polynomial 66, [66, 36, 21], ⟨158, true, (320593/500000)⟩⟩, ⟨.polynomial 67, [79, 37, 21], ⟨578, true, (233581/500000)⟩⟩]
def state119 : List Endpoint := [⟨578, true, (233581/500000)⟩, ⟨158, true, (320593/500000)⟩, ⟨457, true, (81579/250000)⟩, ⟨145, true, (41587/100000)⟩, ⟨139, true, (171779/500000)⟩, ⟨367, false, (317689/1000000)⟩, ⟨136, true, (45331/100000)⟩, ⟨357, true, (460599/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 71, [72, 8, 58, 61, 52], ⟨235, true, (104903/500000)⟩⟩, ⟨.polynomial 152, [73, 7, 59, 46, 53], ⟨236, true, (164079/1000000)⟩⟩, ⟨.polynomial 108, [60, 88, 91, 11, 57], ⟨234, true, (119189/1000000)⟩⟩, ⟨.polynomial 2, [61, 74, 92, 11, 62], ⟨138, true, (43309/250000)⟩⟩, ⟨.polynomial 72, [65, 0, 90, 12, 56], ⟨358, true, (81243/500000)⟩⟩, ⟨.polynomial 142, [2, 75, 18, 91, 57], ⟨248, true, (5839/40000)⟩⟩, ⟨.polynomial 4, [15, 90, 92, 9, 55], ⟨148, true, (149627/500000)⟩⟩, ⟨.polynomial 153, [0, 89, 76, 50, 46], ⟨489, true, (241679/1000000)⟩⟩]
def state120 : List Endpoint := [⟨489, true, (241679/1000000)⟩, ⟨148, true, (149627/500000)⟩, ⟨248, true, (5839/40000)⟩, ⟨358, true, (81243/500000)⟩, ⟨138, true, (43309/250000)⟩, ⟨234, true, (119189/1000000)⟩, ⟨236, true, (164079/1000000)⟩, ⟨235, true, (104903/500000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 154, [7, 10, 64, 69, 45], ⟨245, true, (239569/1000000)⟩⟩, ⟨.polynomial 143, [8, 89, 97, 16, 39], ⟨356, true, (123749/1000000)⟩⟩, ⟨.polynomial 126, [1, 90, 98, 12, 40], ⟨456, true, (13057/125000)⟩⟩, ⟨.polynomial 110, [99, 11, 78, 91, 41], ⟨568, true, (143749/1000000)⟩⟩, ⟨.polynomial 76, [20, 96, 7, 15, 87], ⟨345, true, (32549/200000)⟩⟩, ⟨.polynomial 77, [66, 37, 27, 98, 61], ⟨17, true, (2383/15625)⟩⟩, ⟨.polynomial 144, [72, 38, 25, 99, 62], ⟨127, true, (68119/500000)⟩⟩, ⟨.polynomial 128, [24, 47, 19, 78, 63], ⟨149, true, (112521/500000)⟩⟩]
def state121 : List Endpoint := [⟨149, true, (112521/500000)⟩, ⟨127, true, (68119/500000)⟩, ⟨17, true, (2383/15625)⟩, ⟨345, true, (32549/200000)⟩, ⟨568, true, (143749/1000000)⟩, ⟨456, true, (13057/125000)⟩, ⟨356, true, (123749/1000000)⟩, ⟨245, true, (239569/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 155, [101, 48, 20, 40, 64], ⟨179, true, (4849/50000)⟩⟩, ⟨.polynomial 129, [62, 49, 23, 99, 56], ⟨369, true, (147731/500000)⟩⟩, ⟨.polynomial 129, [59, 57, 24, 100, 63], ⟨169, false, (71153/250000)⟩⟩, ⟨.polynomial 130, [9, 43, 25, 99, 24], ⟨156, true, (87899/500000)⟩⟩, ⟨.polynomial 145, [10, 53, 2, 100, 25], ⟨569, true, (3541/25000)⟩⟩, ⟨.polynomial 146, [28, 45, 106, 101, 26], ⟨157, true, (11727/62500)⟩⟩, ⟨.polynomial 14, [54, 13, 104, 34, 6, 110, 99], ⟨146, true, (31993/200000)⟩⟩, ⟨.polynomial 15, [10, 34, 26, 21, 32, 111, 73], ⟨246, true, (223387/1000000)⟩⟩]
def state122 : List Endpoint := [⟨246, true, (223387/1000000)⟩, ⟨146, true, (31993/200000)⟩, ⟨157, true, (11727/62500)⟩, ⟨569, true, (3541/25000)⟩, ⟨156, true, (87899/500000)⟩, ⟨169, false, (71153/250000)⟩, ⟨369, true, (147731/500000)⟩, ⟨179, true, (4849/50000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def kept123 : List Endpoint := [⟨246, true, (223387/1000000)⟩, ⟨146, true, (31993/200000)⟩, ⟨157, true, (11727/62500)⟩, ⟨569, true, (3541/25000)⟩, ⟨156, true, (87899/500000)⟩, ⟨169, false, (71153/250000)⟩, ⟨179, true, (4849/50000)⟩, ⟨127, true, (68119/500000)⟩, ⟨17, true, (2383/15625)⟩, ⟨345, true, (32549/200000)⟩, ⟨568, true, (143749/1000000)⟩, ⟨456, true, (13057/125000)⟩, ⟨356, true, (123749/1000000)⟩, ⟨245, true, (239569/1000000)⟩, ⟨489, true, (241679/1000000)⟩, ⟨148, true, (149627/500000)⟩, ⟨248, true, (5839/40000)⟩, ⟨358, true, (81243/500000)⟩, ⟨138, true, (43309/250000)⟩, ⟨234, true, (119189/1000000)⟩, ⟨236, true, (164079/1000000)⟩, ⟨235, true, (104903/500000)⟩, ⟨578, true, (233581/500000)⟩, ⟨158, true, (320593/500000)⟩, ⟨457, true, (81579/250000)⟩, ⟨145, true, (41587/100000)⟩, ⟨136, true, (45331/100000)⟩, ⟨135, true, (182829/250000)⟩, ⟨134, true, (478049/1000000)⟩, ⟨129, true, (322311/1000000)⟩, ⟨126, true, (466289/1000000)⟩, ⟨125, true, (361289/500000)⟩, ⟨124, true, (281131/500000)⟩, ⟨16, true, (181751/500000)⟩, ⟨59, true, (3049/8000)⟩, ⟨58, true, (597783/1000000)⟩, ⟨15, true, (52973/125000)⟩, ⟨14, true, (123109/250000)⟩, ⟨45, true, (26959/62500)⟩, ⟨35, true, (61117/100000)⟩, ⟨29, true, (167863/500000)⟩, ⟨167, true, (55319/500000)⟩, ⟨367, true, (31209/125000)⟩, ⟨346, false, (66923/250000)⟩, ⟨169, true, (33731/250000)⟩, ⟨579, true, (1561/8000)⟩, ⟨457, false, (50949/125000)⟩, ⟨357, false, (110171/200000)⟩, ⟨146, false, (223133/1000000)⟩, ⟨369, false, (82729/200000)⟩, ⟨468, true, (122021/1000000)⟩, ⟨467, true, (2109/15625)⟩, ⟨168, false, (63027/125000)⟩, ⟨136, false, (521327/1000000)⟩, ⟨135, false, (422093/500000)⟩, ⟨145, false, (532941/1000000)⟩, ⟨134, false, (116939/200000)⟩, ⟨13, true, (413087/1000000)⟩, ⟨139, false, (298587/500000)⟩, ⟨257, true, (407571/1000000)⟩, ⟨25, true, (262163/500000)⟩, ⟨123, true, (250003/1000000)⟩, ⟨128, true, (34227/100000)⟩, ⟨17, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked123 : references state122 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 51, 56, 58, 60, 61, 63, 65, 67, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 86, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept123 := by decide +kernel

def steps123 : List Step := [⟨.polynomial 156, [9, 62, 25, 78, 27, 16, 56], ⟨258, true, (68799/200000)⟩⟩, ⟨.polynomial 119, [38, 13, 2, 40, 34, 10, 55], ⟨46, true, (258073/1000000)⟩⟩, ⟨.polynomial 85, [62, 28, 79, 59, 83, 63, 56], ⟨26, true, (354601/1000000)⟩⟩, ⟨.polynomial 133, [79, 60, 82, 64, 43, 77, 61], ⟨27, true, (155549/1000000)⟩⟩, ⟨.polynomial 116, [42, 78, 28, 61, 84, 32, 58], ⟨47, true, (12993/50000)⟩⟩, ⟨.polynomial 111, [86, 79, 74, 62, 85, 31, 59], ⟨67, true, (26423/250000)⟩⟩, ⟨.polynomial 86, [86, 24, 28, 63, 41, 80, 60], ⟨78, true, (4899/15625)⟩⟩, ⟨.polynomial 18, [20, 81, 31, 68, 66, 35, 61], ⟨247, true, (35383/100000)⟩⟩]
def state123 : List Endpoint := [⟨247, true, (35383/100000)⟩, ⟨78, true, (4899/15625)⟩, ⟨67, true, (26423/250000)⟩, ⟨47, true, (12993/50000)⟩, ⟨27, true, (155549/1000000)⟩, ⟨26, true, (354601/1000000)⟩, ⟨46, true, (258073/1000000)⟩, ⟨258, true, (68799/200000)⟩] ++ kept123
theorem checked123 : replayWithCorners facts clauses kept123 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 20, [85, 80, 77, 40, 67, 9, 63], ⟨267, true, (236679/1000000)⟩⟩, ⟨.polynomial 22, [40, 80, 79, 9, 38, 20, 57], ⟨259, true, (272577/500000)⟩⟩, ⟨.polynomial 22, [41, 81, 80, 10, 39, 21, 76], ⟨146, true, (32309/200000)⟩⟩, ⟨.polynomial 23, [81, 3, 40, 35, 1, 83, 78], ⟨479, true, (112459/500000)⟩⟩, ⟨.polynomial 113, [73, 34, 30, 71, 90, 14, 59], ⟨128, true, (11621/31250)⟩⟩, ⟨.polynomial 157, [63, 58, 27, 82, 84, 35, 59], ⟨689, true, (4403/20000)⟩⟩, ⟨.polynomial 158, [33, 18, 23, 44, 35, 3, 67], ⟨245, true, (15673/62500)⟩⟩, ⟨.polynomial 89, [88, 41, 32, 4, 90, 19, 67], ⟨345, true, (84047/500000)⟩⟩]
def state124 : List Endpoint := [⟨345, true, (84047/500000)⟩, ⟨245, true, (15673/62500)⟩, ⟨689, true, (4403/20000)⟩, ⟨128, true, (11621/31250)⟩, ⟨479, true, (112459/500000)⟩, ⟨146, true, (32309/200000)⟩, ⟨259, true, (272577/500000)⟩, ⟨267, true, (236679/1000000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 28, [1, 60, 47, 87, 48, 19, 71], ⟨269, true, (339011/1000000)⟩⟩, ⟨.polynomial 29, [1, 61, 44, 88, 45, 20, 72], ⟨369, true, (37153/125000)⟩⟩, ⟨.polynomial 30, [39, 24, 45, 94, 79, 63, 85], ⟨379, true, (163393/1000000)⟩⟩, ⟨.polynomial 91, [42, 95, 6, 64, 18, 25, 86], ⟨789, true, (197243/1000000)⟩⟩, ⟨.polynomial 92, [102, 84, 77], ⟨123, true, (257087/1000000)⟩⟩, ⟨.polynomial 120, [85, 57, 88], ⟨25, false, (332273/500000)⟩⟩, ⟨.polynomial 31, [19, 103, 99], ⟨25, true, (540601/1000000)⟩⟩, ⟨.polynomial 148, [87, 20, 56], ⟨126, true, (469103/1000000)⟩⟩]
def state125 : List Endpoint := [⟨126, true, (469103/1000000)⟩, ⟨25, true, (540601/1000000)⟩, ⟨25, false, (332273/500000)⟩, ⟨123, true, (257087/1000000)⟩, ⟨789, true, (197243/1000000)⟩, ⟨379, true, (163393/1000000)⟩, ⟨369, true, (37153/125000)⟩, ⟨269, true, (339011/1000000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def kept126 : List Endpoint := [⟨126, true, (469103/1000000)⟩, ⟨25, true, (540601/1000000)⟩, ⟨25, false, (332273/500000)⟩, ⟨123, true, (257087/1000000)⟩, ⟨789, true, (197243/1000000)⟩, ⟨379, true, (163393/1000000)⟩, ⟨369, true, (37153/125000)⟩, ⟨269, true, (339011/1000000)⟩, ⟨345, true, (84047/500000)⟩, ⟨689, true, (4403/20000)⟩, ⟨479, true, (112459/500000)⟩, ⟨146, true, (32309/200000)⟩, ⟨267, true, (236679/1000000)⟩, ⟨247, true, (35383/100000)⟩, ⟨78, true, (4899/15625)⟩, ⟨67, true, (26423/250000)⟩, ⟨47, true, (12993/50000)⟩, ⟨27, true, (155549/1000000)⟩, ⟨26, true, (354601/1000000)⟩, ⟨46, true, (258073/1000000)⟩, ⟨246, true, (223387/1000000)⟩, ⟨157, true, (11727/62500)⟩, ⟨569, true, (3541/25000)⟩, ⟨156, true, (87899/500000)⟩, ⟨169, false, (71153/250000)⟩, ⟨179, true, (4849/50000)⟩, ⟨127, true, (68119/500000)⟩, ⟨17, true, (2383/15625)⟩, ⟨568, true, (143749/1000000)⟩, ⟨456, true, (13057/125000)⟩, ⟨356, true, (123749/1000000)⟩, ⟨489, true, (241679/1000000)⟩, ⟨148, true, (149627/500000)⟩, ⟨358, true, (81243/500000)⟩, ⟨234, true, (119189/1000000)⟩, ⟨236, true, (164079/1000000)⟩, ⟨235, true, (104903/500000)⟩, ⟨136, true, (45331/100000)⟩, ⟨134, true, (478049/1000000)⟩, ⟨59, true, (3049/8000)⟩, ⟨167, true, (55319/500000)⟩, ⟨367, true, (31209/125000)⟩, ⟨346, false, (66923/250000)⟩, ⟨369, false, (82729/200000)⟩, ⟨467, true, (2109/15625)⟩, ⟨13, true, (413087/1000000)⟩, ⟨17, false, (3262/15625)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked126 : references state125 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 41, 43, 44, 45, 50, 52, 58, 65, 66, 67, 73, 75, 81, 87, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept126 := by decide +kernel

def steps126 : List Step := [⟨.polynomial 104, [45, 46, 54], ⟨37, true, (297319/1000000)⟩⟩, ⟨.polynomial 105, [0, 60, 6], ⟨39, true, (34607/62500)⟩⟩, ⟨.polynomial 159, [18, 29, 55], ⟨14, true, (126343/250000)⟩⟩, ⟨.polynomial 160, [19, 62, 13], ⟨49, true, (288889/500000)⟩⟩, ⟨.polynomial 33, [64, 31, 25], ⟨15, true, (54143/125000)⟩⟩, ⟨.polynomial 94, [32, 20, 45], ⟨16, true, (184421/500000)⟩⟩, ⟨.polynomial 95, [20, 65, 10], ⟨89, true, (603779/1000000)⟩⟩, ⟨.polynomial 114, [20, 33, 60], ⟨124, true, (145767/250000)⟩⟩]
def state126 : List Endpoint := [⟨124, true, (145767/250000)⟩, ⟨89, true, (603779/1000000)⟩, ⟨16, true, (184421/500000)⟩, ⟨15, true, (54143/125000)⟩, ⟨49, true, (288889/500000)⟩, ⟨14, true, (126343/250000)⟩, ⟨39, true, (34607/62500)⟩, ⟨37, true, (297319/1000000)⟩] ++ kept126
theorem checked126 : replayWithCorners facts clauses kept126 steps126 = some state126 := by
  decide +kernel

def steps127 : List Step := [⟨.polynomial 136, [65, 8, 31], ⟨125, true, (737901/1000000)⟩⟩, ⟨.polynomial 136, [57, 66, 32], ⟨126, false, (142633/250000)⟩⟩, ⟨.polynomial 35, [67, 22, 60], ⟨257, true, (422679/1000000)⟩⟩, ⟨.polynomial 36, [68, 18, 33], ⟨259, true, (573651/1000000)⟩⟩, ⟨.polynomial 37, [38, 24, 52], ⟨126, true, (96711/200000)⟩⟩, ⟨.polynomial 161, [3, 20, 37], ⟨129, false, (516133/1000000)⟩⟩, ⟨.polynomial 96, [40, 70, 39], ⟨129, true, (163109/500000)⟩⟩, ⟨.polynomial 162, [57, 58, 67], ⟨349, false, (588337/1000000)⟩⟩]
def state127 : List Endpoint := [⟨349, false, (588337/1000000)⟩, ⟨129, true, (163109/500000)⟩, ⟨129, false, (516133/1000000)⟩, ⟨126, true, (96711/200000)⟩, ⟨259, true, (573651/1000000)⟩, ⟨257, true, (422679/1000000)⟩, ⟨126, false, (142633/250000)⟩, ⟨125, true, (737901/1000000)⟩] ++ state126
theorem checked127 : replayWithCorners facts clauses state126 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.polynomial 149, [46, 53, 39], ⟨135, true, (752857/1000000)⟩⟩, ⟨.polynomial 38, [47, 58, 67], ⟨357, true, (466421/1000000)⟩⟩, ⟨.polynomial 39, [48, 24, 40], ⟨359, true, (562613/1000000)⟩⟩, ⟨.polynomial 41, [73, 24, 44], ⟨139, true, (353373/1000000)⟩⟩, ⟨.polynomial 42, [49, 31, 43], ⟨145, true, (441799/1000000)⟩⟩, ⟨.polynomial 137, [50, 65, 71], ⟨457, true, (20777/62500)⟩⟩, ⟨.polynomial 97, [51, 74, 44], ⟨459, true, (42387/125000)⟩⟩, ⟨.polynomial 163, [51, 45, 32], ⟨589, true, (505539/1000000)⟩⟩]
def state128 : List Endpoint := [⟨589, true, (505539/1000000)⟩, ⟨459, true, (42387/125000)⟩, ⟨457, true, (20777/62500)⟩, ⟨145, true, (441799/1000000)⟩, ⟨139, true, (353373/1000000)⟩, ⟨359, true, (562613/1000000)⟩, ⟨357, true, (466421/1000000)⟩, ⟨135, true, (752857/1000000)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def steps129 : List Step := [⟨.polynomial 45, [19], ⟨13, true, (54143/125000)⟩⟩, ⟨.polynomial 46, [4], ⟨134, false, (558201/1000000)⟩⟩, ⟨.polynomial 46, [64], ⟨145, false, (521951/1000000)⟩⟩, ⟨.polynomial 47, [35], ⟨135, false, (415953/500000)⟩⟩, ⟨.polynomial 47, [11], ⟨345, false, (247143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [31, 86, 90, 47, 4, 32, 1], ⟨136, false, (50247/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [79, 86, 89, 47, 49, 50, 82], ⟨467, true, (140739/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [79, 54, 18, 88, 67, 14], ⟨356, true, (63681/500000)⟩⟩]
def state129 : List Endpoint := [⟨356, true, (63681/500000)⟩, ⟨467, true, (140739/1000000)⟩, ⟨136, false, (50247/100000)⟩, ⟨345, false, (247143/1000000)⟩, ⟨135, false, (415953/500000)⟩, ⟨145, false, (521951/1000000)⟩, ⟨134, false, (558201/1000000)⟩, ⟨13, true, (54143/125000)⟩] ++ state128
theorem checked129 : replayWithCorners facts clauses state128 steps129 = some state129 := by
  decide +kernel

def kept130 : List Endpoint := [⟨356, true, (63681/500000)⟩, ⟨467, true, (140739/1000000)⟩, ⟨136, false, (50247/100000)⟩, ⟨345, false, (247143/1000000)⟩, ⟨135, false, (415953/500000)⟩, ⟨145, false, (521951/1000000)⟩, ⟨134, false, (558201/1000000)⟩, ⟨13, true, (54143/125000)⟩, ⟨589, true, (505539/1000000)⟩, ⟨459, true, (42387/125000)⟩, ⟨457, true, (20777/62500)⟩, ⟨145, true, (441799/1000000)⟩, ⟨139, true, (353373/1000000)⟩, ⟨359, true, (562613/1000000)⟩, ⟨357, true, (466421/1000000)⟩, ⟨135, true, (752857/1000000)⟩, ⟨349, false, (588337/1000000)⟩, ⟨129, true, (163109/500000)⟩, ⟨129, false, (516133/1000000)⟩, ⟨259, true, (573651/1000000)⟩, ⟨257, true, (422679/1000000)⟩, ⟨125, true, (737901/1000000)⟩, ⟨124, true, (145767/250000)⟩, ⟨89, true, (603779/1000000)⟩, ⟨16, true, (184421/500000)⟩, ⟨15, true, (54143/125000)⟩, ⟨49, true, (288889/500000)⟩, ⟨14, true, (126343/250000)⟩, ⟨39, true, (34607/62500)⟩, ⟨25, true, (540601/1000000)⟩, ⟨123, true, (257087/1000000)⟩, ⟨369, true, (37153/125000)⟩, ⟨345, true, (84047/500000)⟩, ⟨146, true, (32309/200000)⟩, ⟨47, true, (12993/50000)⟩, ⟨26, true, (354601/1000000)⟩, ⟨157, true, (11727/62500)⟩, ⟨179, true, (4849/50000)⟩, ⟨127, true, (68119/500000)⟩, ⟨489, true, (241679/1000000)⟩, ⟨148, true, (149627/500000)⟩, ⟨358, true, (81243/500000)⟩, ⟨234, true, (119189/1000000)⟩, ⟨236, true, (164079/1000000)⟩, ⟨235, true, (104903/500000)⟩, ⟨136, true, (45331/100000)⟩, ⟨134, true, (478049/1000000)⟩, ⟨59, true, (3049/8000)⟩, ⟨167, true, (55319/500000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked130 : references state129 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 38, 40, 43, 48, 50, 53, 57, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92] = some kept130 := by decide +kernel

def steps130 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 36, 38, 20, 42, 32, 46], ⟨347, true, (61569/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [19, 38, 58, 39, 44, 46, 32], ⟨367, true, (251339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [8, 56, 57, 1, 34, 6], ⟨357, false, (526699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 57, 58, 2, 6, 8], ⟨457, false, (194603/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 58, 59, 3, 19, 15], ⟨157, true, (199037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [11, 59, 60, 4, 18, 14, 57], ⟨579, true, (212241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, false⟩, [10, 1, 61, 20, 50, 36], ⟨237, true, (83797/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [11, 2, 62, 21, 11], ⟨157, false, (54497/200000)⟩⟩]
def state130 : List Endpoint := [⟨157, false, (54497/200000)⟩, ⟨237, true, (83797/500000)⟩, ⟨579, true, (212241/1000000)⟩, ⟨157, true, (199037/1000000)⟩, ⟨457, false, (194603/500000)⟩, ⟨357, false, (526699/1000000)⟩, ⟨367, true, (251339/1000000)⟩, ⟨347, true, (61569/200000)⟩] ++ kept130
theorem checked130 : replayWithCorners facts clauses kept130 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,5, false⟩, [5, 59, 6, 8, 40, 18], ⟨456, true, (55033/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [6, 60, 7, 9, 24, 4], ⟨156, true, (90531/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [7, 61, 8, 10, 23, 4], ⟨569, true, (150663/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 59, 9, 66, 18, 35], ⟨17, true, (4091/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [17, 2, 45, 3, 17], ⟨156, false, (12517/50000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 4,5, true⟩, [9, 64, 14, 4, 9], ⟨456, false, (155467/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [63, 3, 67, 5, 36, 35, 31], ⟨126, true, (487939/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [64, 4, 68, 6, 61, 30, 27], ⟨136, true, (470877/1000000)⟩⟩]
def state131 : List Endpoint := [⟨136, true, (470877/1000000)⟩, ⟨126, true, (487939/1000000)⟩, ⟨456, false, (155467/1000000)⟩, ⟨156, false, (12517/50000)⟩, ⟨17, true, (4091/25000)⟩, ⟨569, true, (150663/1000000)⟩, ⟨156, true, (90531/500000)⟩, ⟨456, true, (55033/500000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-540601/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-34607/62500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-54143/125000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-603779/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-288889/500000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-126343/250000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-3049/8000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-54143/125000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-573651/1000000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-737901/1000000),[])]
def factor11 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-163109/500000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-81243/500000),[])]
def factor14 : Polynomial := [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3]), ((588337/1000000),[])]
def factor15 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((558201/1000000),[])]
def factor16 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-241679/1000000),[])]
def factor17 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-149627/500000),[])]
def factor18 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-505539/1000000),[])]
def factor19 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((82613/125000),[]), (1,[3, 12])]
def factor20 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-354601/1000000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((444967/500000),[]), (1,[3, 6])]
def factor23 : Polynomial := [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), ((-844533/1000000),[]), (-1,[3, 6])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-150663/1000000),[])]
def factor25 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-184421/500000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-470877/1000000),[])]
def factor27 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((12517/50000),[])]
def factor28 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-83797/500000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((41723/62500),[]), (1,[3, 8])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-212241/1000000),[])]
def factor31 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-4091/25000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((54497/200000),[])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-140739/1000000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-12993/50000),[])]
def factor35 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-32309/200000),[])]
def factor36 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-487939/1000000),[])]
def factor40 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2]),(-1,[4])]
def factor42 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state131, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨25, true, (540601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((540601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (34607/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((34607/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (54143/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((54143/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (603779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((603779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (288889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((288889/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (126343/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((126343/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (3049/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((3049/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (54143/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((54143/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (573651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((573651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (737901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((737901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (163109/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((163109/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (81243/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((81243/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, false, (588337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,9)) ≤ (((588337/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (558201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((558201/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (241679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((241679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (149627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((149627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (505539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((505539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (42387/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((42387/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (354601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((354601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (55033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((55033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, false, (155467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,6)) ≤ (((155467/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (150663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((150663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (184421/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((184421/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (470877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((470877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (12517/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((12517/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (83797/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((83797/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (20777/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((20777/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (212241/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((212241/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (4091/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((4091/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (54497/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((54497/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (140739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((140739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (12993/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((12993/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (32309/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((32309/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (487939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((487939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((91761/500000),(371123/1000000)), ((14633/40000),(14041/25000)), ((760773/1000000),(13634/15625)), ((23343/55000),(268873/500000)), ((760773/1000000),(13634/15625)), ((628877/1000000),(173331/200000)), ((597913/1000000),(71849/100000)), ((344349/500000),(97997/125000)), ((110099/500000),(22497/62500)), ((28113/62500),(173921/250000)), ((11952/15625),1), ((91761/500000),(37387/125000)), ((179059/1000000),(75711/250000)), ((864753/1000000),1)]

def box0 : Box := [((31/251),(382317/1000000)), ((242339/1000000),(31657/55000)), ((575233/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((617683/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((46153/62500),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(242339/1000000)⟩, ⟨1,2,true,(133573/250000)⟩, ⟨1,13,true,(84267/125000)⟩, ⟨2,0,false,(382317/1000000)⟩, ⟨2,2,true,(575233/1000000)⟩, ⟨2,5,true,(617683/1000000)⟩, ⟨3,13,true,(181821/250000)⟩, ⟨4,13,true,(46153/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(371123/1000000)), ((242339/1000000),(31657/55000)), ((575233/1000000),(220/251)), ((23343/55000),(220/251)), ((174289/250000),(220/251)), ((628877/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((146651/1000000),(31657/55000)), ((31/251),(75711/250000)), ((46153/62500),1)]
def cutGroup1 : List Cut := [⟨5,0,false,(371123/1000000)⟩, ⟨5,5,true,(628877/1000000)⟩, ⟨6,4,true,(279167/500000)⟩, ⟨6,12,false,(220833/500000)⟩, ⟨7,4,true,(575233/1000000)⟩, ⟨8,11,true,(146651/1000000)⟩, ⟨9,4,true,(174289/250000)⟩, ⟨9,12,false,(75711/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(371123/1000000)), ((14633/40000),(31657/55000)), ((575233/1000000),(13634/15625)), ((23343/55000),(839249/1000000)), ((760773/1000000),(220/251)), ((628877/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((11952/15625),1), ((146651/1000000),(31657/55000)), ((179059/1000000),(75711/250000)), ((864753/1000000),1)]
def cutGroup2 : List Cut := [⟨10,4,true,(760773/1000000)⟩, ⟨11,1,true,(14633/40000)⟩, ⟨11,12,true,(179059/1000000)⟩, ⟨11,13,true,(864753/1000000)⟩, ⟨12,2,false,(13634/15625)⟩, ⟨12,10,true,(752407/1000000)⟩, ⟨13,10,true,(11952/15625)⟩, ⟨14,3,false,(839249/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(371123/1000000)), ((14633/40000),(31657/55000)), ((575233/1000000),(13634/15625)), ((23343/55000),(268873/500000)), ((760773/1000000),(220/251)), ((628877/1000000),(173331/200000)), ((370523/1000000),(102721/125000)), ((105513/250000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((11952/15625),1), ((146651/1000000),(37387/125000)), ((179059/1000000),(75711/250000)), ((864753/1000000),1)]
def cutGroup3 : List Cut := [⟨15,3,false,(547881/1000000)⟩, ⟨16,11,false,(382951/1000000)⟩, ⟨17,11,false,(2607/8000)⟩, ⟨18,11,false,(37387/125000)⟩, ⟨19,3,false,(268873/500000)⟩, ⟨20,5,false,(173331/200000)⟩, ⟨21,7,true,(105513/250000)⟩, ⟨22,6,false,(102721/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(371123/1000000)), ((14633/40000),(31657/55000)), ((57973/100000),(13634/15625)), ((23343/55000),(268873/500000)), ((760773/1000000),(220/251)), ((628877/1000000),(173331/200000)), ((133389/250000),(102721/125000)), ((280049/500000),(97997/125000)), ((31/251),(452077/1000000)), ((88279/250000),(156699/200000)), ((11952/15625),1), ((146651/1000000),(37387/125000)), ((179059/1000000),(75711/250000)), ((864753/1000000),1)]
def cutGroup4 : List Cut := [⟨23,6,true,(244183/500000)⟩, ⟨24,7,false,(97997/125000)⟩, ⟨25,6,true,(496323/1000000)⟩, ⟨26,6,true,(133389/250000)⟩, ⟨26,7,true,(447151/1000000)⟩, ⟨27,7,true,(280049/500000)⟩, ⟨28,2,true,(57973/100000)⟩, ⟨29,8,false,(452077/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(371123/1000000)), ((14633/40000),(31657/55000)), ((57973/100000),(13634/15625)), ((23343/55000),(268873/500000)), ((760773/1000000),(220/251)), ((628877/1000000),(173331/200000)), ((133389/250000),(71849/100000)), ((155601/250000),(97997/125000)), ((110099/500000),(22497/62500)), ((224813/500000),(173921/250000)), ((11952/15625),1), ((146651/1000000),(37387/125000)), ((179059/1000000),(75711/250000)), ((864753/1000000),1)]
def cutGroup5 : List Cut := [⟨30,9,false,(173921/250000)⟩, ⟨31,8,true,(110099/500000)⟩, ⟨32,9,true,(189063/500000)⟩, ⟨33,7,true,(72151/125000)⟩, ⟨34,9,true,(224813/500000)⟩, ⟨35,7,true,(155601/250000)⟩, ⟨36,6,false,(71849/100000)⟩, ⟨37,8,false,(22497/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((91761/500000),(371123/1000000)), ((14633/40000),(14041/25000)), ((760773/1000000),(13634/15625)), ((23343/55000),(268873/500000)), ((760773/1000000),(13634/15625)), ((628877/1000000),(173331/200000)), ((597913/1000000),(71849/100000)), ((344349/500000),(97997/125000)), ((110099/500000),(22497/62500)), ((28113/62500),(173921/250000)), ((11952/15625),1), ((146651/1000000),(37387/125000)), ((179059/1000000),(75711/250000)), ((864753/1000000),1)]
def cutGroup6 : List Cut := [⟨38,6,true,(540859/1000000)⟩, ⟨38,7,true,(344349/500000)⟩, ⟨39,6,true,(597913/1000000)⟩, ⟨40,9,true,(28113/62500)⟩, ⟨41,2,true,(760773/1000000)⟩, ⟨41,4,false,(13634/15625)⟩, ⟨42,0,true,(91761/500000)⟩, ⟨43,1,false,(14041/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨43,11,true,(91761/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state131, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state131, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor44.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor44 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : False := by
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hkept123 := retain_endpoints hstate122 retainChecked123
  have hstate123 := replayWithCorners_sound hs hx hr hkept123 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hkept126 := retain_endpoints hstate125 retainChecked126
  have hstate126 := replayWithCorners_sound hs hx hr hkept126 checked126
  have hstate127 := replayWithCorners_sound hs hx hr hstate126 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  have hstate129 := replayWithCorners_sound hs hx hr hstate128 checked129
  have hkept130 := retain_endpoints hstate129 retainChecked130
  have hstate130 := replayWithCorners_sound hs hx hr hkept130 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  exact coordinate_false p hbox hs hstate131


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hEPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmppmp
