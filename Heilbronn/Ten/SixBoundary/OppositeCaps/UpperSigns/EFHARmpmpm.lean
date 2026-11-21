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

/-! The scalar contradiction of the EF/HA route Rmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpm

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

def facts : List SFact := [Bracket.fact (4,7,9) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf9 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb10 := (Bracket.fact (7,2,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 7) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) ((hQ 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,7,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (7,2,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb12 := (Bracket.fact (6,8,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb13 := (Bracket.fact (6,8,1) false) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,0) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,2) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,3) true
    change 0 < sarea (W 6) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,9,3) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (4,1,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb19 := (Bracket.fact (5,0,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (8,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (4,7,9) false) :=
    Plucker.infer_sound (p := ⟨4,0,1,7,9⟩) ht21
      (by decide : Plucker.infer ⟨4,0,1,7,9⟩ tb21 = some (Bracket.fact (4,7,9) false))
  let tb22 := (Bracket.fact (4,7,9) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (82145203/172562500) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (-1,[124, 456]), (1,[246, 145])]]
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
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(1,[46, 156]), (-1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (1,[45, 367]), (-1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (3,4,5,7,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(1,[45, 367]), (-1,[457, 36]), (-1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [[(-1,[35, 467]), (1,[357, 46]), (-1,[57, 346]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(-1,[35, 146]), (1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,4,5,7,9⟩
def clause : Clause := [[(-1,[145, 179]), (-1,[147, 159]), (1,[149, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 6 0 3 4 1
def clause : Clause := [[(-1,[34, 156]), (1,[134, 56]), (-1,[14, 356]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 5 1 6 7 9
def clause : Clause := [[(-1,[167, 359]), (1,[679, 135]), (-1,[179, 356]), (-1,[169, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(-1,[134, 468]), (1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.2
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 4 5 7 0 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,7,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,7,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 29, 26], ⟨346, false, (284329/1000000)⟩⟩, ⟨.polynomial 1, [2, 27, 24], ⟨156, false, (76673/200000)⟩⟩, ⟨.polynomial 2, [41, 25, 40, 28, 3], ⟨246, true, (23677/200000)⟩⟩, ⟨.polynomial 3, [36, 26, 35, 29, 4], ⟨346, true, (115911/1000000)⟩⟩, ⟨.polynomial 4, [55, 30, 54, 33, 7], ⟨56, true, (159901/1000000)⟩⟩, ⟨.polynomial 5, [56, 30, 53, 38, 15], ⟨357, true, (10071/40000)⟩⟩, ⟨.polynomial 6, [36, 32, 35, 33, 9], ⟨156, true, (159901/1000000)⟩⟩, ⟨.polynomial 7, [36, 32, 1, 33, 10], ⟨567, true, (13119/125000)⟩⟩]
def state0 : List Endpoint := [⟨567, true, (13119/125000)⟩, ⟨156, true, (159901/1000000)⟩, ⟨357, true, (10071/40000)⟩, ⟨56, true, (159901/1000000)⟩, ⟨346, true, (115911/1000000)⟩, ⟨246, true, (23677/200000)⟩, ⟨156, false, (76673/200000)⟩, ⟨346, false, (284329/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 31, 54, 34, 6], ⟨46, true, (13309/125000)⟩⟩, ⟨.polynomial 9, [61, 1, 42, 52, 60, 30, 19], ⟨367, true, (152023/1000000)⟩⟩, ⟨.polynomial 10, [7, 47, 36], ⟨245, true, (60877/200000)⟩⟩, ⟨.polynomial 11, [7, 40, 37], ⟨345, true, (301911/1000000)⟩⟩, ⟨.polynomial 12, [40, 2, 28], ⟨136, true, (338023/1000000)⟩⟩, ⟨.polynomial 13, [39, 36, 6], ⟨145, true, (345901/1000000)⟩⟩, ⟨.polynomial 14, [40, 35, 6], ⟨457, true, (36369/125000)⟩⟩, ⟨.polynomial 15, [64], ⟨13, true, (279/1000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨457, true, (36369/125000)⟩, ⟨145, true, (345901/1000000)⟩, ⟨136, true, (338023/1000000)⟩, ⟨345, true, (301911/1000000)⟩, ⟨245, true, (60877/200000)⟩, ⟨367, true, (152023/1000000)⟩, ⟨46, true, (13309/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2], ⟨134, false, (654099/1000000)⟩⟩, ⟨.polynomial 17, [5], ⟨135, false, (698089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, false⟩, [28, 44, 13, 9, 27, 25], ⟨16, false, (637149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,9, false⟩, [29, 45, 14, 10, 72, 24, 23], ⟨269, false, (363383/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [27, 39, 65, 68, 74, 57, 56], ⟨267, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [28, 40, 66, 69, 73, 9, 53], ⟨347, true, (306389/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [3, 38, 65, 67, 69, 40, 39], ⟨579, true, (120149/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 37, 57, 2, 78, 69, 67], ⟨17, true, (116801/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (116801/1000000)⟩, ⟨579, true, (120149/1000000)⟩, ⟨347, true, (306389/1000000)⟩, ⟨267, true, (119209/1000000)⟩, ⟨269, false, (363383/500000)⟩, ⟨16, false, (637149/1000000)⟩, ⟨135, false, (698089/1000000)⟩, ⟨134, false, (654099/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, true⟩, [27, 50, 53, 20, 37, 36], ⟨36, false, (693263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, false⟩, [28, 51, 54, 21, 8, 7], ⟨136, false, (110271/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [29, 52, 55, 22, 56, 12], ⟨156, true, (17313/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [30, 53, 56, 23, 21, 12], ⟨567, true, (21463/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [11, 50, 56, 6, 11], ⟨347, false, (468099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 51, 57, 7, 59, 15], ⟨157, true, (124489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [12, 0, 58, 24, 81, 14], ⟨37, true, (42797/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [5, 47, 21, 59, 42, 6], ⟨37, false, (567153/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (567153/1000000)⟩, ⟨37, true, (42797/250000)⟩, ⟨157, true, (124489/1000000)⟩, ⟨347, false, (468099/1000000)⟩, ⟨567, true, (21463/200000)⟩, ⟨156, true, (17313/100000)⟩, ⟨136, false, (110271/200000)⟩, ⟨36, false, (693263/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [6, 48, 22, 60, 14, 61], ⟨357, false, (223451/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [34, 6, 56, 59, 85, 84, 17], ⟨36, true, (321127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [35, 7, 57, 60, 43, 41], ⟨16, false, (122961/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [36, 8, 58, 61, 24, 73], ⟨246, true, (30633/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [37, 9, 59, 62, 24, 68], ⟨346, true, (59827/500000)⟩⟩, ⟨.polynomial 18, [8, 5], ⟨34, false, (675113/1000000)⟩⟩, ⟨.polynomial 19, [86, 14, 8], ⟨15, true, (33429/100000)⟩⟩, ⟨.polynomial 20, [87, 81, 16], ⟨59, true, (306149/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (306149/1000000)⟩, ⟨15, true, (33429/100000)⟩, ⟨34, false, (675113/1000000)⟩, ⟨346, true, (59827/500000)⟩, ⟨246, true, (30633/250000)⟩, ⟨16, false, (122961/200000)⟩, ⟨36, true, (321127/1000000)⟩, ⟨357, false, (223451/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (306149/1000000)⟩, ⟨15, true, (33429/100000)⟩, ⟨34, false, (675113/1000000)⟩, ⟨346, true, (59827/500000)⟩, ⟨246, true, (30633/250000)⟩, ⟨16, false, (122961/200000)⟩, ⟨36, true, (321127/1000000)⟩, ⟨357, false, (223451/500000)⟩, ⟨37, true, (42797/250000)⟩, ⟨567, true, (21463/200000)⟩, ⟨156, true, (17313/100000)⟩, ⟨17, true, (116801/1000000)⟩, ⟨347, true, (306389/1000000)⟩, ⟨135, false, (698089/1000000)⟩, ⟨134, false, (654099/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨136, true, (338023/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 16, 18, 22, 23, 24, 27, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 74, 75, 77, 78, 80, 81, 82, 84, 88, 91, 92, 95, 96, 97] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [4, 46, 39], ⟨245, true, (77133/250000)⟩⟩, ⟨.polynomial 0, [4, 42, 40], ⟨345, true, (152827/500000)⟩⟩, ⟨.polynomial 22, [14, 42, 38], ⟨134, true, (492389/1000000)⟩⟩, ⟨.polynomial 1, [42, 40, 13], ⟨145, true, (35913/100000)⟩⟩, ⟨.polynomial 23, [43, 39, 13], ⟨457, true, (58663/200000)⟩⟩, ⟨.polynomial 24, [62, 2, 20, 54, 7], ⟨123, true, (53131/500000)⟩⟩, ⟨.polynomial 2, [5, 43, 53, 45, 25], ⟨246, true, (123209/1000000)⟩⟩, ⟨.polynomial 3, [5, 44, 4, 46, 26], ⟨346, true, (8147/62500)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (8147/62500)⟩, ⟨246, true, (123209/1000000)⟩, ⟨123, true, (53131/500000)⟩, ⟨457, true, (58663/200000)⟩, ⟨145, true, (35913/100000)⟩, ⟨134, true, (492389/1000000)⟩, ⟨345, true, (152827/500000)⟩, ⟨245, true, (77133/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 25, [61, 4, 9, 6, 21], ⟨45, true, (209427/500000)⟩⟩, ⟨.polynomial 4, [62, 48, 0, 50, 30], ⟨56, true, (37511/200000)⟩⟩, ⟨.polynomial 5, [63, 5, 62, 8, 37], ⟨357, true, (66589/250000)⟩⟩, ⟨.polynomial 6, [53, 50, 52, 7, 32], ⟨156, true, (87873/500000)⟩⟩, ⟨.polynomial 7, [53, 7, 1, 51, 33], ⟨567, true, (22133/200000)⟩⟩, ⟨.polynomial 26, [55, 49, 53, 9, 27], ⟨157, true, (12637/100000)⟩⟩, ⟨.polynomial 27, [5, 54, 9, 29, 66, 11, 27], ⟨47, true, (238623/1000000)⟩⟩, ⟨.polynomial 28, [5, 55, 2, 30, 67, 31, 28], ⟨67, true, (57123/500000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (57123/500000)⟩, ⟨47, true, (238623/1000000)⟩, ⟨157, true, (12637/100000)⟩, ⟨567, true, (22133/200000)⟩, ⟨156, true, (87873/500000)⟩, ⟨357, true, (66589/250000)⟩, ⟨56, true, (37511/200000)⟩, ⟨45, true, (209427/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [11, 22, 68, 8, 1, 57, 43], ⟨367, true, (582/3125)⟩⟩, ⟨.polynomial 30, [70, 52, 69, 9, 25, 56, 24], ⟨46, true, (86487/500000)⟩⟩, ⟨.polynomial 31, [67, 6, 65, 59, 12, 57, 32], ⟨256, true, (103477/1000000)⟩⟩, ⟨.polynomial 32, [72, 71, 26], ⟨37, true, (175769/1000000)⟩⟩, ⟨.polynomial 33, [2, 10, 59], ⟨45, true, (453529/1000000)⟩⟩, ⟨.polynomial 34, [6, 32, 57], ⟨14, true, (56053/125000)⟩⟩, ⟨.polynomial 35, [74, 33, 8], ⟨15, true, (336171/1000000)⟩⟩, ⟨.polynomial 10, [16, 4, 62], ⟨245, true, (159843/500000)⟩⟩]
def state7 : List Endpoint := [⟨245, true, (159843/500000)⟩, ⟨15, true, (336171/1000000)⟩, ⟨14, true, (56053/125000)⟩, ⟨45, true, (453529/1000000)⟩, ⟨37, true, (175769/1000000)⟩, ⟨256, true, (103477/1000000)⟩, ⟨46, true, (86487/500000)⟩, ⟨367, true, (582/3125)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [16, 65, 63], ⟨345, true, (4943/15625)⟩⟩, ⟨.polynomial 13, [64, 62, 13], ⟨145, true, (180873/500000)⟩⟩, ⟨.polynomial 14, [65, 61, 13], ⟨457, true, (59333/200000)⟩⟩, ⟨.polynomial 36, [0, 45], ⟨479, true, (79309/500000)⟩⟩, ⟨.polynomial 15, [5], ⟨13, true, (336171/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨134, false, (319127/500000)⟩⟩, ⟨.polynomial 16, [27], ⟨145, false, (507611/1000000)⟩⟩, ⟨.polynomial 17, [6], ⟨135, false, (10682/15625)⟩⟩]
def state8 : List Endpoint := [⟨135, false, (10682/15625)⟩, ⟨145, false, (507611/1000000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (336171/1000000)⟩, ⟨479, true, (79309/500000)⟩, ⟨457, true, (59333/200000)⟩, ⟨145, true, (180873/500000)⟩, ⟨345, true, (4943/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [59, 71, 22, 14, 3, 2, 0], ⟨136, false, (16683/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 19, 44, 85, 89, 9, 80], ⟨247, true, (228987/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [58, 20, 45, 86, 88, 9, 31], ⟨347, true, (79583/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [40, 66, 19, 46, 35, 68, 67], ⟨579, true, (62621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 8, 80, 2, 91, 14, 87], ⟨17, true, (16339/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, true⟩, [58, 76, 78, 29, 39, 66], ⟨36, false, (331681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [59, 77, 79, 30, 91, 17], ⟨56, true, (194411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [60, 78, 80, 31, 19, 24, 91], ⟨67, true, (1727/12500)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (1727/12500)⟩, ⟨56, true, (194411/1000000)⟩, ⟨36, false, (331681/500000)⟩, ⟨17, true, (16339/125000)⟩, ⟨579, true, (62621/500000)⟩, ⟨347, true, (79583/250000)⟩, ⟨247, true, (228987/1000000)⟩, ⟨136, false, (16683/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨67, true, (1727/12500)⟩, ⟨56, true, (194411/1000000)⟩, ⟨36, false, (331681/500000)⟩, ⟨17, true, (16339/125000)⟩, ⟨579, true, (62621/500000)⟩, ⟨347, true, (79583/250000)⟩, ⟨136, false, (16683/31250)⟩, ⟨135, false, (10682/15625)⟩, ⟨145, false, (507611/1000000)⟩, ⟨134, false, (319127/500000)⟩, ⟨13, true, (336171/1000000)⟩, ⟨457, true, (59333/200000)⟩, ⟨145, true, (180873/500000)⟩, ⟨345, true, (4943/15625)⟩, ⟨245, true, (159843/500000)⟩, ⟨256, true, (103477/1000000)⟩, ⟨46, true, (86487/500000)⟩, ⟨367, true, (582/3125)⟩, ⟨357, true, (66589/250000)⟩, ⟨346, true, (8147/62500)⟩, ⟨134, true, (492389/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 21, 22, 23, 29, 32, 37, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [24, 42, 44, 19, 45, 12], ⟨156, true, (176263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [25, 43, 45, 20, 19, 12], ⟨567, true, (3479/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,3, false⟩, [11, 41, 45, 7, 58, 12], ⟨37, true, (104443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [12, 42, 46, 8, 12], ⟨347, false, (226127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 43, 47, 9, 49, 16], ⟨157, true, (4059/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [11, 39, 22, 48, 36, 7], ⟨37, false, (4373/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [14, 5, 46, 48, 62, 61, 16], ⟨36, true, (42233/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [15, 6, 47, 49, 36, 34], ⟨16, false, (298997/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, false, (298997/500000)⟩, ⟨36, true, (42233/125000)⟩, ⟨37, false, (4373/8000)⟩, ⟨157, true, (4059/31250)⟩, ⟨347, false, (226127/500000)⟩, ⟨37, true, (104443/500000)⟩, ⟨567, true, (3479/31250)⟩, ⟨156, true, (176263/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [16, 7, 48, 50, 22, 57], ⟨246, true, (70121/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [17, 8, 49, 51, 22, 29], ⟨346, true, (14817/100000)⟩⟩, ⟨.polynomial 18, [6, 4], ⟨34, false, (10031/15625)⟩⟩, ⟨.polynomial 37, [27, 12, 53], ⟨45, true, (92077/200000)⟩⟩, ⟨.polynomial 19, [66, 15, 7], ⟨15, true, (221/625)⟩⟩, ⟨.polynomial 20, [67, 65, 17], ⟨59, true, (155621/500000)⟩⟩, ⟨.polynomial 21, [5, 29, 56], ⟨245, true, (336719/1000000)⟩⟩, ⟨.polynomial 0, [5, 59, 57], ⟨345, true, (33417/100000)⟩⟩]
def state11 : List Endpoint := [⟨345, true, (33417/100000)⟩, ⟨245, true, (336719/1000000)⟩, ⟨59, true, (155621/500000)⟩, ⟨15, true, (221/625)⟩, ⟨45, true, (92077/200000)⟩, ⟨34, false, (10031/15625)⟩, ⟨346, true, (14817/100000)⟩, ⟨246, true, (70121/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [21, 59, 55], ⟨134, true, (126083/250000)⟩⟩, ⟨.polynomial 1, [59, 57, 16], ⟨145, true, (362263/1000000)⟩⟩, ⟨.polynomial 23, [60, 56, 16], ⟨457, true, (18583/62500)⟩⟩, ⟨.polynomial 24, [78, 2, 29, 70, 8], ⟨123, true, (60879/500000)⟩⟩, ⟨.polynomial 38, [71, 65, 0, 4, 29], ⟨235, true, (140927/1000000)⟩⟩, ⟨.polynomial 39, [0, 67, 71, 5, 44], ⟨234, true, (46971/500000)⟩⟩, ⟨.polynomial 2, [7, 62, 71, 64, 30], ⟨246, true, (143363/1000000)⟩⟩, ⟨.polynomial 3, [7, 63, 6, 65, 31], ⟨346, true, (76811/500000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (76811/500000)⟩, ⟨246, true, (143363/1000000)⟩, ⟨234, true, (46971/500000)⟩, ⟨235, true, (140927/1000000)⟩, ⟨123, true, (60879/500000)⟩, ⟨457, true, (18583/62500)⟩, ⟨145, true, (362263/1000000)⟩, ⟨134, true, (126083/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [79, 66, 12, 68, 48], ⟨56, true, (195767/1000000)⟩⟩, ⟨.polynomial 5, [80, 6, 79, 9, 55], ⟨357, true, (854/3125)⟩⟩, ⟨.polynomial 6, [71, 68, 70, 8, 50], ⟨156, true, (35273/200000)⟩⟩, ⟨.polynomial 7, [71, 8, 1, 69, 51], ⟨567, true, (28207/250000)⟩⟩, ⟨.polynomial 26, [73, 67, 71, 10, 37], ⟨157, true, (129963/1000000)⟩⟩, ⟨.polynomial 27, [17, 72, 10, 39, 83, 12, 36], ⟨47, true, (867/3125)⟩⟩, ⟨.polynomial 29, [11, 23, 84, 6, 0, 74, 60], ⟨367, true, (25461/125000)⟩⟩, ⟨.polynomial 40, [86, 71, 18, 7, 41, 73, 38], ⟨46, true, (197241/1000000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (197241/1000000)⟩, ⟨367, true, (25461/125000)⟩, ⟨47, true, (867/3125)⟩, ⟨157, true, (129963/1000000)⟩, ⟨567, true, (28207/250000)⟩, ⟨156, true, (35273/200000)⟩, ⟨357, true, (854/3125)⟩, ⟨56, true, (195767/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨46, true, (197241/1000000)⟩, ⟨367, true, (25461/125000)⟩, ⟨47, true, (867/3125)⟩, ⟨157, true, (129963/1000000)⟩, ⟨567, true, (28207/250000)⟩, ⟨156, true, (35273/200000)⟩, ⟨357, true, (854/3125)⟩, ⟨56, true, (195767/1000000)⟩, ⟨346, true, (76811/500000)⟩, ⟨246, true, (143363/1000000)⟩, ⟨234, true, (46971/500000)⟩, ⟨123, true, (60879/500000)⟩, ⟨134, true, (126083/250000)⟩, ⟨59, true, (155621/500000)⟩, ⟨34, false, (10031/15625)⟩, ⟨16, false, (298997/500000)⟩, ⟨37, true, (104443/500000)⟩, ⟨67, true, (1727/12500)⟩, ⟨17, true, (16339/125000)⟩, ⟨134, false, (319127/500000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 21, 24, 29, 32, 35, 41, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [10, 5, 48, 43, 11, 41, 19], ⟨256, true, (54327/500000)⟩⟩, ⟨.polynomial 33, [1, 8, 42], ⟨45, true, (60751/125000)⟩⟩, ⟨.polynomial 34, [4, 20, 40], ⟨14, true, (15661/31250)⟩⟩, ⟨.polynomial 35, [55, 21, 6], ⟨15, true, (14147/40000)⟩⟩, ⟨.polynomial 10, [13, 3, 45], ⟨245, true, (345017/1000000)⟩⟩, ⟨.polynomial 11, [13, 48, 46], ⟨345, true, (169811/500000)⟩⟩, ⟨.polynomial 13, [47, 45, 11], ⟨145, true, (72473/200000)⟩⟩, ⟨.polynomial 14, [48, 44, 11], ⟨457, true, (74707/250000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (74707/250000)⟩, ⟨145, true, (72473/200000)⟩, ⟨345, true, (169811/500000)⟩, ⟨245, true, (345017/1000000)⟩, ⟨15, true, (14147/40000)⟩, ⟨14, true, (15661/31250)⟩, ⟨45, true, (60751/125000)⟩, ⟨256, true, (54327/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [0, 29], ⟨479, true, (79887/500000)⟩⟩, ⟨.polynomial 15, [5], ⟨13, true, (14147/40000)⟩⟩, ⟨.polynomial 16, [3], ⟨134, false, (127527/200000)⟩⟩, ⟨.polynomial 16, [23], ⟨145, false, (123917/250000)⟩⟩, ⟨.polynomial 17, [6], ⟨135, false, (330189/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [42, 54, 20, 13, 3, 2, 0], ⟨136, false, (517249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 17, 32, 66, 70, 9, 62], ⟨247, true, (59339/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 18, 33, 67, 69, 9, 27], ⟨347, true, (325329/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (325329/1000000)⟩, ⟨247, true, (59339/250000)⟩, ⟨136, false, (517249/1000000)⟩, ⟨135, false, (330189/500000)⟩, ⟨145, false, (123917/250000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (14147/40000)⟩, ⟨479, true, (79887/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [31, 49, 33, 34, 29, 51, 50], ⟨579, true, (6347/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 8, 63, 2, 72, 14, 68], ⟨17, true, (68153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, true⟩, [41, 59, 61, 26, 32, 49], ⟨36, false, (656811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [42, 60, 62, 27, 72, 17], ⟨56, true, (100417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [43, 61, 63, 28, 36, 22, 72], ⟨67, true, (2381/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [44, 62, 64, 29, 65, 14], ⟨156, true, (35277/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [45, 63, 65, 30, 28, 14], ⟨567, true, (181/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,3, false⟩, [12, 61, 65, 7, 77, 13], ⟨37, true, (221709/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (221709/1000000)⟩, ⟨567, true, (181/1600)⟩, ⟨156, true, (35277/200000)⟩, ⟨67, true, (2381/15625)⟩, ⟨56, true, (100417/500000)⟩, ⟨36, false, (656811/1000000)⟩, ⟨17, true, (68153/500000)⟩, ⟨579, true, (6347/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [13, 62, 66, 8, 13], ⟨347, false, (90327/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 63, 67, 9, 69, 18], ⟨157, true, (16263/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [13, 0, 68, 32, 13], ⟨157, false, (147049/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [13, 60, 28, 69, 57, 8], ⟨37, false, (270377/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [14, 61, 29, 70, 14], ⟨367, false, (331249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [17, 7, 68, 70, 83, 82, 19], ⟨36, true, (342473/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [18, 8, 69, 71, 58, 56], ⟨16, false, (29713/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [19, 9, 70, 72, 26, 79], ⟨246, true, (74187/500000)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (74187/500000)⟩, ⟨16, false, (29713/50000)⟩, ⟨36, true, (342473/1000000)⟩, ⟨367, false, (331249/1000000)⟩, ⟨37, false, (270377/500000)⟩, ⟨157, false, (147049/500000)⟩, ⟨157, true, (16263/125000)⟩, ⟨347, false, (90327/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [20, 10, 71, 73, 26, 44], ⟨346, true, (158347/1000000)⟩⟩, ⟨.polynomial 18, [8, 5], ⟨34, false, (63823/100000)⟩⟩, ⟨.polynomial 37, [34, 14, 75], ⟨45, true, (19643/40000)⟩⟩, ⟨.polynomial 41, [37, 17, 73], ⟨14, true, (253373/500000)⟩⟩, ⟨.polynomial 19, [88, 18, 10], ⟨15, true, (35941/100000)⟩⟩, ⟨.polynomial 20, [89, 87, 20], ⟨59, true, (15647/50000)⟩⟩, ⟨.polynomial 21, [6, 37, 79], ⟨245, true, (87507/250000)⟩⟩, ⟨.polynomial 0, [6, 82, 80], ⟨345, true, (344347/1000000)⟩⟩]
def state18 : List Endpoint := [⟨345, true, (344347/1000000)⟩, ⟨245, true, (87507/250000)⟩, ⟨59, true, (15647/50000)⟩, ⟨15, true, (35941/100000)⟩, ⟨14, true, (253373/500000)⟩, ⟨45, true, (19643/40000)⟩, ⟨34, false, (63823/100000)⟩, ⟨346, true, (158347/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨345, true, (344347/1000000)⟩, ⟨245, true, (87507/250000)⟩, ⟨59, true, (15647/50000)⟩, ⟨15, true, (35941/100000)⟩, ⟨14, true, (253373/500000)⟩, ⟨45, true, (19643/40000)⟩, ⟨34, false, (63823/100000)⟩, ⟨16, false, (29713/50000)⟩, ⟨36, true, (342473/1000000)⟩, ⟨367, false, (331249/1000000)⟩, ⟨157, false, (147049/500000)⟩, ⟨37, true, (221709/1000000)⟩, ⟨567, true, (181/1600)⟩, ⟨156, true, (35277/200000)⟩, ⟨67, true, (2381/15625)⟩, ⟨17, true, (68153/500000)⟩, ⟨347, true, (325329/1000000)⟩, ⟨135, false, (330189/500000)⟩, ⟨145, false, (123917/250000)⟩, ⟨134, false, (127527/200000)⟩, ⟨13, true, (14147/40000)⟩, ⟨234, true, (46971/500000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 16, 17, 18, 19, 22, 24, 27, 28, 29, 30, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [16, 43, 39], ⟨134, true, (511329/1000000)⟩⟩, ⟨.polynomial 1, [43, 41, 14], ⟨145, true, (72477/200000)⟩⟩, ⟨.polynomial 23, [44, 40, 14], ⟨457, true, (2393/8000)⟩⟩, ⟨.polynomial 24, [61, 2, 23, 24, 9], ⟨123, true, (63283/500000)⟩⟩, ⟨.polynomial 38, [25, 49, 0, 4, 23], ⟨235, true, (73193/500000)⟩⟩, ⟨.polynomial 39, [0, 51, 55, 5, 29], ⟨234, true, (48517/500000)⟩⟩, ⟨.polynomial 2, [7, 46, 55, 48, 24], ⟨246, true, (74657/500000)⟩⟩, ⟨.polynomial 3, [7, 47, 6, 49, 25], ⟨346, true, (80273/500000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (80273/500000)⟩, ⟨246, true, (74657/500000)⟩, ⟨234, true, (48517/500000)⟩, ⟨235, true, (73193/500000)⟩, ⟨123, true, (63283/500000)⟩, ⟨457, true, (2393/8000)⟩, ⟨145, true, (72477/200000)⟩, ⟨134, true, (511329/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [62, 5, 61, 8, 39], ⟨357, true, (4313/15625)⟩⟩, ⟨.polynomial 6, [54, 51, 53, 7, 34], ⟨156, true, (176389/1000000)⟩⟩, ⟨.polynomial 7, [54, 7, 1, 52, 35], ⟨567, true, (1777/15625)⟩⟩, ⟨.polynomial 26, [56, 50, 54, 9, 30], ⟨157, true, (130107/1000000)⟩⟩, ⟨.polynomial 42, [10, 45, 51, 48, 22], ⟨149, true, (72001/500000)⟩⟩, ⟨.polynomial 27, [18, 56, 10, 33, 66, 12, 30], ⟨47, true, (301367/1000000)⟩⟩, ⟨.polynomial 29, [11, 22, 67, 6, 0, 58, 45], ⟨367, true, (52681/250000)⟩⟩, ⟨.polynomial 29, [46, 24, 68, 7, 1, 59, 12], ⟨36, false, (62049/100000)⟩⟩]
def state20 : List Endpoint := [⟨36, false, (62049/100000)⟩, ⟨367, true, (52681/250000)⟩, ⟨47, true, (301367/1000000)⟩, ⟨149, true, (72001/500000)⟩, ⟨157, true, (130107/1000000)⟩, ⟨567, true, (1777/15625)⟩, ⟨156, true, (176389/1000000)⟩, ⟨357, true, (4313/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [70, 56, 19, 8, 36, 58, 33], ⟨46, true, (211777/1000000)⟩⟩, ⟨.polynomial 43, [72, 7, 21, 61, 37, 59, 36], ⟨56, true, (203749/1000000)⟩⟩, ⟨.polynomial 31, [12, 8, 67, 62, 14, 60, 37], ⟨256, true, (1379/12500)⟩⟩, ⟨.polynomial 33, [2, 1, 61], ⟨45, true, (254263/500000)⟩⟩, ⟨.polynomial 34, [6, 35, 59], ⟨14, true, (530673/1000000)⟩⟩, ⟨.polynomial 35, [74, 36, 9], ⟨15, true, (359413/1000000)⟩⟩, ⟨.polynomial 10, [15, 3, 64], ⟨245, true, (176317/500000)⟩⟩, ⟨.polynomial 11, [15, 67, 65], ⟨345, true, (173273/500000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (173273/500000)⟩, ⟨245, true, (176317/500000)⟩, ⟨15, true, (359413/1000000)⟩, ⟨14, true, (530673/1000000)⟩, ⟨45, true, (254263/500000)⟩, ⟨256, true, (1379/12500)⟩, ⟨56, true, (203749/1000000)⟩, ⟨46, true, (211777/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [66, 64, 14], ⟨145, true, (362389/1000000)⟩⟩, ⟨.polynomial 14, [67, 63, 14], ⟨457, true, (18733/62500)⟩⟩, ⟨.polynomial 36, [0, 49], ⟨479, true, (32051/200000)⟩⟩, ⟨.polynomial 15, [5], ⟨13, true, (359413/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨134, false, (637611/1000000)⟩⟩, ⟨.polynomial 16, [28], ⟨145, false, (488671/1000000)⟩⟩, ⟨.polynomial 17, [6], ⟨135, false, (326727/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [62, 73, 13, 14, 3, 2, 0], ⟨136, false, (512259/1000000)⟩⟩]
def state22 : List Endpoint := [⟨136, false, (512259/1000000)⟩, ⟨135, false, (326727/500000)⟩, ⟨145, false, (488671/1000000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (359413/1000000)⟩, ⟨479, true, (32051/200000)⟩, ⟨457, true, (18733/62500)⟩, ⟨145, true, (362389/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 20, 47, 85, 89, 9, 81], ⟨247, true, (240491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 21, 48, 86, 88, 9, 32], ⟨347, true, (164113/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [41, 68, 48, 49, 36, 70, 69], ⟨579, true, (127419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 8, 82, 2, 91, 14, 87], ⟨17, true, (139439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [61, 78, 80, 28, 90, 16], ⟨56, true, (102643/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [62, 79, 81, 29, 48, 23, 90], ⟨67, true, (159651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [63, 80, 82, 30, 83, 13], ⟨156, true, (17639/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [64, 81, 83, 31, 30, 13], ⟨567, true, (113847/1000000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (113847/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨67, true, (159651/1000000)⟩, ⟨56, true, (102643/500000)⟩, ⟨17, true, (139439/1000000)⟩, ⟨579, true, (127419/1000000)⟩, ⟨347, true, (164113/500000)⟩, ⟨247, true, (240491/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨567, true, (113847/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨67, true, (159651/1000000)⟩, ⟨56, true, (102643/500000)⟩, ⟨17, true, (139439/1000000)⟩, ⟨579, true, (127419/1000000)⟩, ⟨347, true, (164113/500000)⟩, ⟨136, false, (512259/1000000)⟩, ⟨135, false, (326727/500000)⟩, ⟨145, false, (488671/1000000)⟩, ⟨134, false, (637611/1000000)⟩, ⟨13, true, (359413/1000000)⟩, ⟨145, true, (362389/1000000)⟩, ⟨345, true, (173273/500000)⟩, ⟨245, true, (176317/500000)⟩, ⟨256, true, (1379/12500)⟩, ⟨46, true, (211777/1000000)⟩, ⟨36, false, (62049/100000)⟩, ⟨367, true, (52681/250000)⟩, ⟨47, true, (301367/1000000)⟩, ⟨149, true, (72001/500000)⟩, ⟨357, true, (4313/15625)⟩, ⟨234, true, (48517/500000)⟩, ⟨134, true, (511329/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 21, 23, 24, 25, 26, 27, 31, 34, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [10, 41, 45, 6, 10], ⟨347, false, (451611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 42, 46, 7, 48, 13], ⟨157, true, (130113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [10, 0, 47, 23, 58, 13], ⟨37, true, (113603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [11, 1, 48, 24, 11], ⟨157, false, (142211/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [11, 40, 22, 49, 38, 21], ⟨37, false, (532999/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [12, 41, 23, 50, 12], ⟨367, false, (326259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [15, 7, 48, 50, 63, 62, 17], ⟨36, true, (172209/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [16, 8, 49, 51, 39, 37], ⟨16, false, (591987/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, false, (591987/1000000)⟩, ⟨36, true, (172209/500000)⟩, ⟨367, false, (326259/1000000)⟩, ⟨37, false, (532999/1000000)⟩, ⟨157, false, (142211/500000)⟩, ⟨37, true, (113603/500000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨347, false, (451611/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [17, 9, 50, 52, 22, 59], ⟨246, true, (37987/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [18, 10, 51, 53, 22, 32], ⟨346, true, (163263/1000000)⟩⟩, ⟨.polynomial 18, [9, 5], ⟨34, false, (634437/1000000)⟩⟩, ⟨.polynomial 37, [27, 14, 55], ⟨45, true, (510063/1000000)⟩⟩, ⟨.polynomial 41, [31, 16, 53], ⟨14, true, (266903/500000)⟩⟩, ⟨.polynomial 19, [68, 17, 11], ⟨15, true, (45319/125000)⟩⟩, ⟨.polynomial 20, [69, 67, 19], ⟨59, true, (313419/1000000)⟩⟩, ⟨.polynomial 21, [6, 30, 59], ⟨245, true, (88817/250000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (88817/250000)⟩, ⟨59, true, (313419/1000000)⟩, ⟨15, true, (45319/125000)⟩, ⟨14, true, (266903/500000)⟩, ⟨45, true, (510063/1000000)⟩, ⟨34, false, (634437/1000000)⟩, ⟨346, true, (163263/1000000)⟩, ⟨246, true, (37987/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [6, 62, 60], ⟨345, true, (349263/1000000)⟩⟩, ⟨.polynomial 22, [23, 62, 58], ⟨134, true, (257113/500000)⟩⟩, ⟨.polynomial 1, [62, 60, 19], ⟨145, true, (36239/100000)⟩⟩, ⟨.polynomial 23, [63, 59, 19], ⟨457, true, (299847/1000000)⟩⟩, ⟨.polynomial 24, [80, 2, 31, 42, 9], ⟨123, true, (130349/1000000)⟩⟩, ⟨.polynomial 38, [43, 68, 0, 4, 31], ⟨235, true, (19001/125000)⟩⟩, ⟨.polynomial 39, [0, 70, 74, 5, 48], ⟨234, true, (49559/500000)⟩⟩, ⟨.polynomial 2, [7, 65, 74, 67, 32], ⟨246, true, (152449/1000000)⟩⟩]
def state26 : List Endpoint := [⟨246, true, (152449/1000000)⟩, ⟨234, true, (49559/500000)⟩, ⟨235, true, (19001/125000)⟩, ⟨123, true, (130349/1000000)⟩, ⟨457, true, (299847/1000000)⟩, ⟨145, true, (36239/100000)⟩, ⟨134, true, (257113/500000)⟩, ⟨345, true, (349263/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 3, [7, 66, 6, 68, 33], ⟨346, true, (41083/250000)⟩⟩, ⟨.polynomial 5, [81, 5, 80, 8, 58], ⟨357, true, (4332/15625)⟩⟩, ⟨.polynomial 7, [72, 6, 0, 70, 53], ⟨567, true, (114111/1000000)⟩⟩, ⟨.polynomial 44, [38, 47, 81, 9, 59], ⟨139, true, (26449/200000)⟩⟩, ⟨.polynomial 42, [9, 63, 69, 66, 24], ⟨149, true, (74451/500000)⟩⟩, ⟨.polynomial 27, [17, 74, 9, 40, 84, 11, 37], ⟨47, true, (310699/1000000)⟩⟩, ⟨.polynomial 29, [10, 23, 85, 5, 0, 76, 63], ⟨367, true, (3339/15625)⟩⟩, ⟨.polynomial 29, [64, 25, 86, 6, 1, 77, 11], ⟨36, false, (150861/250000)⟩⟩]
def state27 : List Endpoint := [⟨36, false, (150861/250000)⟩, ⟨367, true, (3339/15625)⟩, ⟨47, true, (310699/1000000)⟩, ⟨149, true, (74451/500000)⟩, ⟨139, true, (26449/200000)⟩, ⟨567, true, (114111/1000000)⟩, ⟨357, true, (4332/15625)⟩, ⟨346, true, (41083/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [88, 74, 18, 7, 43, 76, 40], ⟨46, true, (21771/100000)⟩⟩, ⟨.polynomial 43, [90, 34, 20, 79, 44, 77, 43], ⟨56, true, (208541/1000000)⟩⟩, ⟨.polynomial 31, [11, 35, 85, 80, 13, 78, 44], ⟨256, true, (27863/250000)⟩⟩, ⟨.polynomial 33, [2, 1, 79], ⟨45, true, (519251/1000000)⟩⟩, ⟨.polynomial 34, [6, 40, 77], ⟨14, true, (271569/500000)⟩⟩, ⟨.polynomial 10, [13, 2, 81], ⟨245, true, (356901/1000000)⟩⟩, ⟨.polynomial 11, [13, 84, 82], ⟨345, true, (87583/250000)⟩⟩, ⟨.polynomial 14, [83, 79, 12], ⟨457, true, (300111/1000000)⟩⟩]
def state28 : List Endpoint := [⟨457, true, (300111/1000000)⟩, ⟨345, true, (87583/250000)⟩, ⟨245, true, (356901/1000000)⟩, ⟨14, true, (271569/500000)⟩, ⟨45, true, (519251/1000000)⟩, ⟨256, true, (27863/250000)⟩, ⟨56, true, (208541/1000000)⟩, ⟨46, true, (21771/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨457, true, (300111/1000000)⟩, ⟨345, true, (87583/250000)⟩, ⟨245, true, (356901/1000000)⟩, ⟨14, true, (271569/500000)⟩, ⟨45, true, (519251/1000000)⟩, ⟨256, true, (27863/250000)⟩, ⟨56, true, (208541/1000000)⟩, ⟨46, true, (21771/100000)⟩, ⟨36, false, (150861/250000)⟩, ⟨367, true, (3339/15625)⟩, ⟨47, true, (310699/1000000)⟩, ⟨149, true, (74451/500000)⟩, ⟨139, true, (26449/200000)⟩, ⟨357, true, (4332/15625)⟩, ⟨346, true, (41083/250000)⟩, ⟨234, true, (49559/500000)⟩, ⟨145, true, (36239/100000)⟩, ⟨134, true, (257113/500000)⟩, ⟨59, true, (313419/1000000)⟩, ⟨15, true, (45319/125000)⟩, ⟨16, false, (591987/1000000)⟩, ⟨37, true, (113603/500000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨67, true, (159651/1000000)⟩, ⟨17, true, (139439/1000000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 25, 26, 32, 37, 38, 41, 42, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [0, 27], ⟨479, true, (8023/50000)⟩⟩, ⟨.polynomial 15, [20], ⟨13, true, (45319/125000)⟩⟩, ⟨.polynomial 16, [18], ⟨134, false, (63761/100000)⟩⟩, ⟨.polynomial 16, [20], ⟨145, false, (242887/500000)⟩⟩, ⟨.polynomial 17, [5], ⟨135, false, (162417/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [40, 51, 11, 12, 3, 2, 0], ⟨136, false, (101919/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 28, 31, 63, 67, 8, 59], ⟨247, true, (3786/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [39, 29, 32, 64, 66, 8, 24], ⟨347, true, (41217/125000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (41217/125000)⟩, ⟨247, true, (3786/15625)⟩, ⟨136, false, (101919/200000)⟩, ⟨135, false, (162417/250000)⟩, ⟨145, false, (242887/500000)⟩, ⟨134, false, (63761/100000)⟩, ⟨13, true, (45319/125000)⟩, ⟨479, true, (8023/50000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [28, 46, 32, 33, 26, 48, 47], ⟨579, true, (127627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 8, 60, 2, 69, 12, 65], ⟨17, true, (140761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [39, 56, 58, 24, 31, 20, 67], ⟨67, true, (162583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [40, 57, 59, 25, 24, 11], ⟨567, true, (114163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [41, 58, 60, 26, 24, 23, 52], ⟨169, true, (111813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [10, 56, 60, 5, 10], ⟨347, false, (45161/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [9, 36, 61, 27, 72, 12], ⟨37, true, (115271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [10, 37, 62, 28, 10], ⟨157, false, (13971/50000)⟩⟩]
def state30 : List Endpoint := [⟨157, false, (13971/50000)⟩, ⟨37, true, (115271/500000)⟩, ⟨347, false, (45161/100000)⟩, ⟨169, true, (111813/1000000)⟩, ⟨567, true, (114163/1000000)⟩, ⟨67, true, (162583/1000000)⟩, ⟨17, true, (140761/1000000)⟩, ⟨579, true, (127627/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,3, true⟩, [10, 54, 25, 63, 52, 24], ⟨37, false, (66153/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [11, 55, 26, 64, 11], ⟨367, false, (64719/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [14, 41, 62, 64, 77, 76, 16], ⟨36, true, (172693/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [15, 42, 63, 65, 53, 51], ⟨16, false, (591027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,9, false⟩, [16, 43, 64, 66, 53, 51, 76], ⟨69, false, (78313/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [17, 44, 65, 67, 23, 74], ⟨246, true, (153671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [18, 45, 66, 68, 23, 39], ⟨346, true, (165517/1000000)⟩⟩, ⟨.polynomial 18, [9, 6], ⟨34, false, (316311/500000)⟩⟩]
def state31 : List Endpoint := [⟨34, false, (316311/500000)⟩, ⟨346, true, (165517/1000000)⟩, ⟨246, true, (153671/1000000)⟩, ⟨69, false, (78313/125000)⟩, ⟨16, false, (591027/1000000)⟩, ⟨36, true, (172693/500000)⟩, ⟨367, false, (64719/200000)⟩, ⟨37, false, (66153/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [34, 14, 67], ⟨14, true, (27223/50000)⟩⟩, ⟨.polynomial 19, [82, 15, 47], ⟨15, true, (181937/500000)⟩⟩, ⟨.polynomial 20, [83, 81, 17], ⟨59, true, (313627/1000000)⟩⟩, ⟨.polynomial 21, [5, 32, 73], ⟨245, true, (358123/1000000)⟩⟩, ⟨.polynomial 45, [21, 79, 27], ⟨249, true, (123941/250000)⟩⟩, ⟨.polynomial 0, [6, 77, 75], ⟨345, true, (351517/1000000)⟩⟩, ⟨.polynomial 22, [22, 77, 73], ⟨134, true, (64467/125000)⟩⟩, ⟨.polynomial 23, [77, 73, 19], ⟨457, true, (300163/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (300163/1000000)⟩, ⟨134, true, (64467/125000)⟩, ⟨345, true, (351517/1000000)⟩, ⟨249, true, (123941/250000)⟩, ⟨245, true, (358123/1000000)⟩, ⟨59, true, (313627/1000000)⟩, ⟨15, true, (181937/500000)⟩, ⟨14, true, (27223/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [94, 1, 30, 47, 8], ⟨123, true, (6631/50000)⟩⟩, ⟨.polynomial 38, [48, 82, 0, 3, 30], ⟨235, true, (38863/250000)⟩⟩, ⟨.polynomial 39, [0, 84, 88, 4, 62], ⟨234, true, (25061/250000)⟩⟩, ⟨.polynomial 2, [7, 79, 88, 81, 31], ⟨246, true, (30781/200000)⟩⟩, ⟨.polynomial 3, [6, 80, 5, 82, 32], ⟨346, true, (166033/1000000)⟩⟩, ⟨.polynomial 5, [95, 5, 94, 7, 72], ⟨357, true, (55559/200000)⟩⟩, ⟨.polynomial 46, [96, 83, 11, 8, 73], ⟨359, true, (115583/500000)⟩⟩, ⟨.polynomial 7, [87, 7, 1, 85, 68], ⟨567, true, (114281/1000000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (114281/1000000)⟩, ⟨359, true, (115583/500000)⟩, ⟨357, true, (55559/200000)⟩, ⟨346, true, (166033/1000000)⟩, ⟨246, true, (30781/200000)⟩, ⟨234, true, (25061/250000)⟩, ⟨235, true, (38863/250000)⟩, ⟨123, true, (6631/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨567, true, (114281/1000000)⟩, ⟨359, true, (115583/500000)⟩, ⟨357, true, (55559/200000)⟩, ⟨346, true, (166033/1000000)⟩, ⟨246, true, (30781/200000)⟩, ⟨234, true, (25061/250000)⟩, ⟨235, true, (38863/250000)⟩, ⟨123, true, (6631/50000)⟩, ⟨457, true, (300163/1000000)⟩, ⟨134, true, (64467/125000)⟩, ⟨249, true, (123941/250000)⟩, ⟨59, true, (313627/1000000)⟩, ⟨15, true, (181937/500000)⟩, ⟨14, true, (27223/50000)⟩, ⟨69, false, (78313/125000)⟩, ⟨16, false, (591027/1000000)⟩, ⟨36, true, (172693/500000)⟩, ⟨367, false, (64719/200000)⟩, ⟨157, false, (13971/50000)⟩, ⟨37, true, (115271/500000)⟩, ⟨169, true, (111813/1000000)⟩, ⟨67, true, (162583/1000000)⟩, ⟨17, true, (140761/1000000)⟩, ⟨247, true, (3786/15625)⟩, ⟨135, false, (162417/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨13, true, (45319/125000)⟩, ⟨45, true, (519251/1000000)⟩, ⟨47, true, (310699/1000000)⟩, ⟨149, true, (74451/500000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 21, 22, 24, 25, 27, 29, 30, 33, 35, 37, 38, 44, 50, 51, 56, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [26, 29, 62, 9, 41], ⟨139, true, (135391/1000000)⟩⟩, ⟨.polynomial 42, [31, 44, 50, 47, 19], ⟨149, true, (9473/62500)⟩⟩, ⟨.polynomial 47, [45, 69, 59, 15, 60, 30, 42], ⟨127, true, (28139/250000)⟩⟩, ⟨.polynomial 48, [47, 4, 46, 57, 23, 5, 27], ⟨679, true, (18843/200000)⟩⟩, ⟨.polynomial 27, [31, 57, 12, 30, 67, 13, 28], ⟨47, true, (157833/500000)⟩⟩, ⟨.polynomial 29, [13, 21, 68, 8, 0, 59, 47], ⟨367, true, (107587/500000)⟩⟩, ⟨.polynomial 29, [48, 23, 69, 9, 1, 60, 14], ⟨36, false, (594619/1000000)⟩⟩, ⟨.polynomial 40, [71, 57, 19, 10, 33, 59, 31], ⟨46, true, (44143/200000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (44143/200000)⟩, ⟨36, false, (594619/1000000)⟩, ⟨367, true, (107587/500000)⟩, ⟨47, true, (157833/500000)⟩, ⟨679, true, (18843/200000)⟩, ⟨127, true, (28139/250000)⟩, ⟨149, true, (9473/62500)⟩, ⟨139, true, (135391/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [73, 40, 21, 62, 34, 60, 33], ⟨56, true, (210553/1000000)⟩⟩, ⟨.polynomial 31, [14, 41, 68, 63, 16, 61, 34], ⟨256, true, (22419/200000)⟩⟩, ⟨.polynomial 33, [2, 1, 62], ⟨45, true, (131067/250000)⟩⟩, ⟨.polynomial 34, [6, 33, 60], ⟨14, true, (549427/1000000)⟩⟩, ⟨.polynomial 10, [16, 2, 64], ⟨245, true, (359/1000)⟩⟩, ⟨.polynomial 49, [36, 10, 62], ⟨124, true, (22393/50000)⟩⟩, ⟨.polynomial 11, [17, 68, 66], ⟨345, true, (352033/1000000)⟩⟩, ⟨.polynomial 12, [68, 9, 59], ⟨136, true, (200587/500000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (200587/500000)⟩, ⟨345, true, (352033/1000000)⟩, ⟨124, true, (22393/50000)⟩, ⟨245, true, (359/1000)⟩, ⟨14, true, (549427/1000000)⟩, ⟨45, true, (131067/250000)⟩, ⟨256, true, (22419/200000)⟩, ⟨56, true, (210553/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [68, 64, 16], ⟨457, true, (300281/1000000)⟩⟩, ⟨.polynomial 36, [0, 51], ⟨479, true, (160551/1000000)⟩⟩, ⟨.polynomial 15, [30], ⟨13, true, (181937/500000)⟩⟩, ⟨.polynomial 16, [28], ⟨145, false, (60533/125000)⟩⟩, ⟨.polynomial 17, [5], ⟨135, false, (647967/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [63, 73, 12, 13, 2, 46, 0], ⟨136, false, (127107/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 53, 44, 85, 87, 7, 31], ⟨347, true, (330447/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [38, 67, 44, 45, 34, 69, 68], ⟨579, true, (31929/250000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (31929/250000)⟩, ⟨347, true, (330447/1000000)⟩, ⟨136, false, (127107/250000)⟩, ⟨135, false, (647967/1000000)⟩, ⟨145, false, (60533/125000)⟩, ⟨13, true, (181937/500000)⟩, ⟨479, true, (160551/1000000)⟩, ⟨457, true, (300281/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [38, 20, 85, 45, 91, 28, 34], ⟨247, true, (243637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 7, 82, 0, 91, 13, 87], ⟨17, true, (35357/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [62, 78, 80, 29, 45, 21, 89], ⟨67, true, (6569/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [63, 79, 81, 30, 29, 10], ⟨567, true, (22861/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [64, 80, 82, 31, 27, 26, 74], ⟨169, true, (112963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [8, 60, 82, 31, 93, 10], ⟨37, true, (11601/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [9, 61, 83, 32, 9], ⟨157, false, (69293/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [9, 75, 25, 84, 9], ⟨367, false, (80607/250000)⟩⟩]
def state37 : List Endpoint := [⟨367, false, (80607/250000)⟩, ⟨157, false, (69293/250000)⟩, ⟨37, true, (11601/50000)⟩, ⟨169, true, (112963/1000000)⟩, ⟨567, true, (22861/200000)⟩, ⟨67, true, (6569/40000)⟩, ⟨17, true, (35357/250000)⟩, ⟨247, true, (243637/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨367, false, (80607/250000)⟩, ⟨157, false, (69293/250000)⟩, ⟨37, true, (11601/50000)⟩, ⟨169, true, (112963/1000000)⟩, ⟨567, true, (22861/200000)⟩, ⟨67, true, (6569/40000)⟩, ⟨17, true, (35357/250000)⟩, ⟨247, true, (243637/1000000)⟩, ⟨579, true, (31929/250000)⟩, ⟨347, true, (330447/1000000)⟩, ⟨135, false, (647967/1000000)⟩, ⟨145, false, (60533/125000)⟩, ⟨13, true, (181937/500000)⟩, ⟨479, true, (160551/1000000)⟩, ⟨136, true, (200587/500000)⟩, ⟨345, true, (352033/1000000)⟩, ⟨124, true, (22393/50000)⟩, ⟨245, true, (359/1000)⟩, ⟨45, true, (131067/250000)⟩, ⟨256, true, (22419/200000)⟩, ⟨36, false, (594619/1000000)⟩, ⟨47, true, (157833/500000)⟩, ⟨127, true, (28139/250000)⟩, ⟨149, true, (9473/62500)⟩, ⟨234, true, (25061/250000)⟩, ⟨235, true, (38863/250000)⟩, ⟨123, true, (6631/50000)⟩, ⟨134, true, (64467/125000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 25, 27, 29, 30, 37, 38, 39, 41, 57, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [11, 31, 49, 51, 63, 62, 12], ⟨36, true, (69167/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [12, 32, 50, 52, 41, 39], ⟨16, false, (295261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,9, false⟩, [13, 33, 51, 53, 41, 39, 62], ⟨69, false, (625841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [14, 34, 52, 54, 27, 28, 29], ⟨236, true, (117063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [15, 35, 53, 55, 21, 20], ⟨246, true, (19369/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [16, 36, 54, 56, 20, 32], ⟨346, true, (166649/1000000)⟩⟩, ⟨.polynomial 41, [27, 12, 54], ⟨14, true, (275047/500000)⟩⟩, ⟨.polynomial 19, [68, 13, 37], ⟨15, true, (364541/1000000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (364541/1000000)⟩, ⟨14, true, (275047/500000)⟩, ⟨346, true, (166649/1000000)⟩, ⟨246, true, (19369/125000)⟩, ⟨236, true, (117063/1000000)⟩, ⟨69, false, (625841/1000000)⟩, ⟨16, false, (295261/500000)⟩, ⟨36, true, (69167/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 20, [69, 67, 16], ⟨59, true, (78429/250000)⟩⟩, ⟨.polynomial 21, [4, 28, 60], ⟨245, true, (360047/1000000)⟩⟩, ⟨.polynomial 50, [17, 32, 58], ⟨124, true, (449193/1000000)⟩⟩, ⟨.polynomial 45, [18, 67, 24], ⟨249, true, (124297/250000)⟩⟩, ⟨.polynomial 0, [6, 65, 63], ⟨345, true, (352649/1000000)⟩⟩, ⟨.polynomial 22, [22, 65, 61], ⟨134, true, (516447/1000000)⟩⟩, ⟨.polynomial 23, [65, 61, 18], ⟨457, true, (60061/200000)⟩⟩, ⟨.polynomial 51, [81, 29, 27, 11, 35], ⟨123, true, (6719/50000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (6719/50000)⟩, ⟨457, true, (60061/200000)⟩, ⟨134, true, (516447/1000000)⟩, ⟨345, true, (352649/1000000)⟩, ⟨249, true, (124297/250000)⟩, ⟨124, true, (449193/1000000)⟩, ⟨245, true, (360047/1000000)⟩, ⟨59, true, (78429/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [40, 70, 0, 3, 44], ⟨235, true, (39399/250000)⟩⟩, ⟨.polynomial 39, [0, 72, 75, 4, 51], ⟨234, true, (25223/250000)⟩⟩, ⟨.polynomial 2, [8, 67, 7, 69, 29], ⟨246, true, (155409/1000000)⟩⟩, ⟨.polynomial 3, [6, 68, 5, 70, 30], ⟨346, true, (20863/125000)⟩⟩, ⟨.polynomial 5, [82, 5, 81, 7, 61], ⟨357, true, (34757/125000)⟩⟩, ⟨.polynomial 46, [83, 71, 12, 8, 62], ⟨359, true, (115863/500000)⟩⟩, ⟨.polynomial 7, [75, 7, 1, 73, 57], ⟨567, true, (114361/1000000)⟩⟩, ⟨.polynomial 44, [35, 46, 83, 9, 63], ⟨139, true, (137029/1000000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (137029/1000000)⟩, ⟨567, true, (114361/1000000)⟩, ⟨359, true, (115863/500000)⟩, ⟨357, true, (34757/125000)⟩, ⟨346, true, (20863/125000)⟩, ⟨246, true, (155409/1000000)⟩, ⟨234, true, (25223/250000)⟩, ⟨235, true, (39399/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [53, 66, 72, 69, 25], ⟨149, true, (152797/1000000)⟩⟩, ⟨.polynomial 47, [67, 90, 81, 18, 82, 46, 64], ⟨127, true, (113731/1000000)⟩⟩, ⟨.polynomial 48, [69, 4, 68, 79, 29, 5, 36], ⟨679, true, (95081/1000000)⟩⟩, ⟨.polynomial 27, [45, 79, 12, 39, 88, 13, 37], ⟨47, true, (318009/1000000)⟩⟩, ⟨.polynomial 29, [13, 27, 89, 8, 0, 81, 69], ⟨367, true, (215873/1000000)⟩⟩, ⟨.polynomial 29, [70, 29, 90, 9, 1, 82, 14], ⟨36, false, (590661/1000000)⟩⟩, ⟨.polynomial 40, [92, 79, 22, 10, 42, 81, 40], ⟨46, true, (44429/200000)⟩⟩, ⟨.polynomial 43, [94, 62, 24, 84, 43, 82, 59], ⟨56, true, (13223/62500)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (13223/62500)⟩, ⟨46, true, (44429/200000)⟩, ⟨36, false, (590661/1000000)⟩, ⟨367, true, (215873/1000000)⟩, ⟨47, true, (318009/1000000)⟩, ⟨679, true, (95081/1000000)⟩, ⟨127, true, (113731/1000000)⟩, ⟨149, true, (152797/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨56, true, (13223/62500)⟩, ⟨46, true, (44429/200000)⟩, ⟨36, false, (590661/1000000)⟩, ⟨367, true, (215873/1000000)⟩, ⟨47, true, (318009/1000000)⟩, ⟨679, true, (95081/1000000)⟩, ⟨127, true, (113731/1000000)⟩, ⟨149, true, (152797/1000000)⟩, ⟨139, true, (137029/1000000)⟩, ⟨567, true, (114361/1000000)⟩, ⟨357, true, (34757/125000)⟩, ⟨346, true, (20863/125000)⟩, ⟨246, true, (155409/1000000)⟩, ⟨234, true, (25223/250000)⟩, ⟨235, true, (39399/250000)⟩, ⟨123, true, (6719/50000)⟩, ⟨134, true, (516447/1000000)⟩, ⟨249, true, (124297/250000)⟩, ⟨124, true, (449193/1000000)⟩, ⟨59, true, (78429/250000)⟩, ⟨15, true, (364541/1000000)⟩, ⟨69, false, (625841/1000000)⟩, ⟨16, false, (295261/500000)⟩, ⟨37, true, (11601/50000)⟩, ⟨67, true, (6569/40000)⟩, ⟨17, true, (35357/250000)⟩, ⟨247, true, (243637/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 29, 30, 34, 37, 38, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 31, [13, 30, 18, 52, 15, 50, 27], ⟨256, true, (113029/1000000)⟩⟩, ⟨.polynomial 33, [2, 1, 51], ⟨45, true, (526713/1000000)⟩⟩, ⟨.polynomial 34, [6, 27, 49], ⟨14, true, (552437/1000000)⟩⟩, ⟨.polynomial 10, [15, 2, 53], ⟨245, true, (180719/500000)⟩⟩, ⟨.polynomial 49, [30, 10, 51], ⟨124, true, (7037/15625)⟩⟩, ⟨.polynomial 11, [16, 57, 55], ⟨345, true, (44113/125000)⟩⟩, ⟨.polynomial 12, [57, 9, 48], ⟨136, true, (401873/1000000)⟩⟩, ⟨.polynomial 14, [57, 53, 16], ⟨457, true, (300361/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (300361/1000000)⟩, ⟨136, true, (401873/1000000)⟩, ⟨345, true, (44113/125000)⟩, ⟨124, true, (7037/15625)⟩, ⟨245, true, (180719/500000)⟩, ⟨14, true, (552437/1000000)⟩, ⟨45, true, (526713/1000000)⟩, ⟨256, true, (113029/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [0, 40], ⟨479, true, (80297/500000)⟩⟩, ⟨.polynomial 15, [29], ⟨13, true, (364541/1000000)⟩⟩, ⟨.polynomial 16, [26], ⟨145, false, (483553/1000000)⟩⟩, ⟨.polynomial 17, [5], ⟨135, false, (80887/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [52, 62, 12, 13, 2, 39, 0], ⟨136, false, (507837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 42, 38, 73, 75, 7, 29], ⟨347, true, (82701/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [36, 56, 38, 39, 33, 58, 57], ⟨579, true, (1597/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [36, 20, 73, 39, 79, 27, 32], ⟨247, true, (245893/1000000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (245893/1000000)⟩, ⟨579, true, (1597/12500)⟩, ⟨347, true, (82701/250000)⟩, ⟨136, false, (507837/1000000)⟩, ⟨135, false, (80887/125000)⟩, ⟨145, false, (483553/1000000)⟩, ⟨13, true, (364541/1000000)⟩, ⟨479, true, (80297/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 7, 71, 0, 79, 13, 75], ⟨17, true, (35437/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [51, 67, 69, 28, 40, 21, 77], ⟨67, true, (8249/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [52, 68, 70, 29, 28, 10], ⟨567, true, (28593/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [53, 69, 71, 30, 27, 26, 63], ⟨169, true, (113529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [8, 49, 71, 30, 81, 10], ⟨37, true, (116383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [9, 50, 72, 31, 9], ⟨157, false, (6901/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [9, 64, 25, 73, 9], ⟨367, false, (321837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [12, 53, 71, 73, 85, 84, 13], ⟨36, true, (43257/125000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (43257/125000)⟩, ⟨367, false, (321837/1000000)⟩, ⟨157, false, (6901/25000)⟩, ⟨37, true, (116383/500000)⟩, ⟨169, true, (113529/1000000)⟩, ⟨567, true, (28593/250000)⟩, ⟨67, true, (8249/50000)⟩, ⟨17, true, (35437/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [13, 54, 72, 74, 63, 61], ⟨16, false, (590283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,9, false⟩, [14, 55, 73, 75, 63, 61, 84], ⟨69, false, (625527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [15, 56, 74, 76, 39, 40, 41], ⟨236, true, (59119/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [16, 57, 75, 77, 23, 22], ⟨246, true, (156131/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [17, 58, 76, 78, 22, 44], ⟨346, true, (167199/1000000)⟩⟩, ⟨.polynomial 41, [33, 12, 76], ⟨14, true, (552757/1000000)⟩⟩, ⟨.polynomial 19, [90, 13, 59], ⟨15, true, (364861/1000000)⟩⟩, ⟨.polynomial 20, [91, 89, 16], ⟨59, true, (1961/6250)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (1961/6250)⟩, ⟨15, true, (364861/1000000)⟩, ⟨14, true, (552757/1000000)⟩, ⟨346, true, (167199/1000000)⟩, ⟨246, true, (156131/1000000)⟩, ⟨236, true, (59119/500000)⟩, ⟨69, false, (625527/1000000)⟩, ⟨16, false, (590283/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 21, [4, 31, 82], ⟨245, true, (4527/12500)⟩⟩, ⟨.polynomial 50, [17, 39, 80], ⟨124, true, (28289/62500)⟩⟩, ⟨.polynomial 45, [18, 89, 25], ⟨249, true, (499487/1000000)⟩⟩, ⟨.polynomial 0, [6, 87, 85], ⟨345, true, (353199/1000000)⟩⟩, ⟨.polynomial 22, [22, 87, 83], ⟨134, true, (129201/250000)⟩⟩, ⟨.polynomial 23, [87, 83, 18], ⟨457, true, (75093/250000)⟩⟩, ⟨.polynomial 51, [103, 31, 28, 11, 40], ⟨123, true, (17031/125000)⟩⟩, ⟨.polynomial 38, [52, 92, 0, 3, 66], ⟨235, true, (31857/200000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (31857/200000)⟩, ⟨123, true, (17031/125000)⟩, ⟨457, true, (75093/250000)⟩, ⟨134, true, (129201/250000)⟩, ⟨345, true, (353199/1000000)⟩, ⟨249, true, (499487/1000000)⟩, ⟨124, true, (28289/62500)⟩, ⟨245, true, (4527/12500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨235, true, (31857/200000)⟩, ⟨123, true, (17031/125000)⟩, ⟨457, true, (75093/250000)⟩, ⟨134, true, (129201/250000)⟩, ⟨345, true, (353199/1000000)⟩, ⟨249, true, (499487/1000000)⟩, ⟨124, true, (28289/62500)⟩, ⟨245, true, (4527/12500)⟩, ⟨59, true, (1961/6250)⟩, ⟨15, true, (364861/1000000)⟩, ⟨14, true, (552757/1000000)⟩, ⟨69, false, (625527/1000000)⟩, ⟨16, false, (590283/1000000)⟩, ⟨36, true, (43257/125000)⟩, ⟨367, false, (321837/1000000)⟩, ⟨157, false, (6901/25000)⟩, ⟨37, true, (116383/500000)⟩, ⟨169, true, (113529/1000000)⟩, ⟨67, true, (8249/50000)⟩, ⟨17, true, (35437/250000)⟩, ⟨247, true, (245893/1000000)⟩, ⟨135, false, (80887/125000)⟩, ⟨145, false, (483553/1000000)⟩, ⟨13, true, (364541/1000000)⟩, ⟨45, true, (526713/1000000)⟩, ⟨47, true, (318009/1000000)⟩, ⟨149, true, (152797/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 29, 30, 38, 44, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [0, 54, 57, 4, 33], ⟨234, true, (20267/200000)⟩⟩, ⟨.polynomial 2, [8, 49, 7, 51, 23], ⟨246, true, (4897/31250)⟩⟩, ⟨.polynomial 3, [6, 50, 5, 52, 24], ⟨346, true, (41831/250000)⟩⟩, ⟨.polynomial 5, [64, 5, 63, 7, 43], ⟨357, true, (139091/500000)⟩⟩, ⟨.polynomial 46, [65, 53, 12, 8, 44], ⟨359, true, (115999/500000)⟩⟩, ⟨.polynomial 7, [57, 7, 1, 55, 39], ⟨567, true, (114399/1000000)⟩⟩, ⟨.polynomial 44, [29, 32, 65, 9, 45], ⟨139, true, (68901/500000)⟩⟩, ⟨.polynomial 42, [35, 48, 54, 51, 22], ⟨149, true, (9589/62500)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (9589/62500)⟩, ⟨139, true, (68901/500000)⟩, ⟨567, true, (114399/1000000)⟩, ⟨359, true, (115999/500000)⟩, ⟨357, true, (139091/500000)⟩, ⟨346, true, (41831/250000)⟩, ⟨246, true, (4897/31250)⟩, ⟨234, true, (20267/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 47, [49, 72, 63, 18, 64, 33, 46], ⟨127, true, (22857/200000)⟩⟩, ⟨.polynomial 48, [51, 4, 50, 61, 26, 5, 30], ⟨679, true, (95513/1000000)⟩⟩, ⟨.polynomial 27, [34, 61, 12, 33, 70, 13, 31], ⟨47, true, (319187/1000000)⟩⟩, ⟨.polynomial 29, [13, 24, 71, 8, 0, 63, 51], ⟨367, true, (108109/500000)⟩⟩, ⟨.polynomial 29, [52, 26, 72, 9, 1, 64, 14], ⟨36, false, (588677/1000000)⟩⟩, ⟨.polynomial 40, [74, 61, 22, 10, 36, 63, 34], ⟨46, true, (222859/1000000)⟩⟩, ⟨.polynomial 43, [76, 44, 24, 66, 37, 64, 41], ⟨56, true, (106027/500000)⟩⟩, ⟨.polynomial 31, [14, 45, 21, 67, 16, 65, 42], ⟨256, true, (28481/250000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (28481/250000)⟩, ⟨56, true, (106027/500000)⟩, ⟨46, true, (222859/1000000)⟩, ⟨36, false, (588677/1000000)⟩, ⟨367, true, (108109/500000)⟩, ⟨47, true, (319187/1000000)⟩, ⟨679, true, (95513/1000000)⟩, ⟨127, true, (22857/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 33, [2, 1, 66], ⟨45, true, (527913/1000000)⟩⟩, ⟨.polynomial 34, [6, 36, 64], ⟨14, true, (110787/200000)⟩⟩, ⟨.polynomial 10, [16, 2, 68], ⟨245, true, (90907/250000)⟩⟩, ⟨.polynomial 49, [39, 10, 66], ⟨124, true, (226589/500000)⟩⟩, ⟨.polynomial 11, [17, 72, 70], ⟨345, true, (88331/250000)⟩⟩, ⟨.polynomial 12, [72, 9, 63], ⟨136, true, (201109/500000)⟩⟩, ⟨.polynomial 14, [72, 68, 16], ⟨457, true, (300399/1000000)⟩⟩, ⟨.polynomial 36, [0, 55], ⟨479, true, (80307/500000)⟩⟩]
def state49 : List Endpoint := [⟨479, true, (80307/500000)⟩, ⟨457, true, (300399/1000000)⟩, ⟨136, true, (201109/500000)⟩, ⟨345, true, (88331/250000)⟩, ⟨124, true, (226589/500000)⟩, ⟨245, true, (90907/250000)⟩, ⟨14, true, (110787/200000)⟩, ⟨45, true, (527913/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 15, [33], ⟨13, true, (364861/1000000)⟩⟩, ⟨.polynomial 16, [28], ⟨145, false, (120799/250000)⟩⟩, ⟨.polynomial 17, [5], ⟨135, false, (161669/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [64, 56, 46, 87, 89, 6, 30], ⟨347, true, (165489/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [40, 70, 46, 47, 36, 72, 71], ⟨579, true, (127781/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [40, 19, 87, 47, 93, 27, 34], ⟨247, true, (247717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 6, 85, 0, 93, 12, 89], ⟨17, true, (141907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [65, 81, 83, 28, 47, 20, 91], ⟨67, true, (165361/1000000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (165361/1000000)⟩, ⟨17, true, (141907/1000000)⟩, ⟨247, true, (247717/1000000)⟩, ⟨579, true, (127781/1000000)⟩, ⟨347, true, (165489/500000)⟩, ⟨135, false, (161669/250000)⟩, ⟨145, false, (120799/250000)⟩, ⟨13, true, (364861/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨67, true, (165361/1000000)⟩, ⟨17, true, (141907/1000000)⟩, ⟨247, true, (247717/1000000)⟩, ⟨579, true, (127781/1000000)⟩, ⟨347, true, (165489/500000)⟩, ⟨135, false, (161669/250000)⟩, ⟨145, false, (120799/250000)⟩, ⟨13, true, (364861/1000000)⟩, ⟨479, true, (80307/500000)⟩, ⟨457, true, (300399/1000000)⟩, ⟨136, true, (201109/500000)⟩, ⟨345, true, (88331/250000)⟩, ⟨124, true, (226589/500000)⟩, ⟨245, true, (90907/250000)⟩, ⟨45, true, (527913/1000000)⟩, ⟨256, true, (28481/250000)⟩, ⟨36, false, (588677/1000000)⟩, ⟨47, true, (319187/1000000)⟩, ⟨127, true, (22857/200000)⟩, ⟨149, true, (9589/62500)⟩, ⟨139, true, (68901/500000)⟩, ⟨357, true, (139091/500000)⟩, ⟨346, true, (41831/250000)⟩, ⟨234, true, (20267/200000)⟩, ⟨235, true, (31857/200000)⟩, ⟨123, true, (17031/125000)⟩, ⟨134, true, (129201/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 23, 24, 25, 28, 29, 31, 32, 33, 35, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [34, 50, 52, 22, 21, 9], ⟨567, true, (22881/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [35, 51, 53, 23, 21, 20, 45], ⟨169, true, (56903/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 31, 53, 23, 63, 9], ⟨37, true, (116563/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [8, 32, 54, 24, 8], ⟨157, false, (137747/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [10, 34, 52, 54, 43, 41], ⟨16, false, (590163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,9, false⟩, [11, 35, 53, 55, 43, 41, 64], ⟨69, false, (625369/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,3, false⟩, [12, 36, 54, 56, 29, 30, 31], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [13, 37, 55, 57, 20, 19], ⟨246, true, (157209/1000000)⟩⟩]
def state51 : List Endpoint := [⟨246, true, (157209/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨69, false, (625369/1000000)⟩, ⟨16, false, (590163/1000000)⟩, ⟨157, false, (137747/500000)⟩, ⟨37, true, (116563/500000)⟩, ⟨169, true, (56903/500000)⟩, ⟨567, true, (22881/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [14, 38, 56, 58, 19, 34], ⟨346, true, (10467/62500)⟩⟩, ⟨.polynomial 41, [26, 10, 56], ⟨14, true, (277047/500000)⟩⟩, ⟨.polynomial 19, [70, 11, 39], ⟨15, true, (18251/50000)⟩⟩, ⟨.polynomial 20, [71, 69, 14], ⟨59, true, (313781/1000000)⟩⟩, ⟨.polynomial 21, [4, 27, 62], ⟨245, true, (364133/1000000)⟩⟩, ⟨.polynomial 50, [15, 31, 60], ⟨124, true, (227501/500000)⟩⟩, ⟨.polynomial 45, [16, 69, 22], ⟨249, true, (501331/1000000)⟩⟩, ⟨.polynomial 0, [6, 67, 65], ⟨345, true, (5523/15625)⟩⟩]
def state52 : List Endpoint := [⟨345, true, (5523/15625)⟩, ⟨249, true, (501331/1000000)⟩, ⟨124, true, (227501/500000)⟩, ⟨245, true, (364133/1000000)⟩, ⟨59, true, (313781/1000000)⟩, ⟨15, true, (18251/50000)⟩, ⟨14, true, (277047/500000)⟩, ⟨346, true, (10467/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 22, [20, 67, 63], ⟨134, true, (258489/500000)⟩⟩, ⟨.polynomial 23, [67, 63, 16], ⟨457, true, (60081/200000)⟩⟩, ⟨.polynomial 51, [83, 28, 25, 11, 34], ⟨123, true, (137427/1000000)⟩⟩, ⟨.polynomial 38, [42, 72, 0, 3, 46], ⟨235, true, (32073/200000)⟩⟩, ⟨.polynomial 39, [0, 74, 77, 4, 53], ⟨234, true, (101603/1000000)⟩⟩, ⟨.polynomial 2, [8, 69, 7, 71, 27], ⟨246, true, (157657/1000000)⟩⟩, ⟨.polynomial 3, [6, 70, 5, 72, 28], ⟨346, true, (83767/500000)⟩⟩, ⟨.polynomial 5, [84, 5, 83, 7, 63], ⟨357, true, (69561/250000)⟩⟩]
def state53 : List Endpoint := [⟨357, true, (69561/250000)⟩, ⟨346, true, (83767/500000)⟩, ⟨246, true, (157657/1000000)⟩, ⟨234, true, (101603/1000000)⟩, ⟨235, true, (32073/200000)⟩, ⟨123, true, (137427/1000000)⟩, ⟨457, true, (60081/200000)⟩, ⟨134, true, (258489/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 46, [85, 73, 12, 8, 64], ⟨359, true, (232133/1000000)⟩⟩, ⟨.polynomial 7, [77, 7, 1, 75, 59], ⟨567, true, (57209/500000)⟩⟩, ⟨.polynomial 44, [33, 45, 85, 9, 65], ⟨139, true, (8637/62500)⟩⟩, ⟨.polynomial 42, [55, 68, 74, 71, 23], ⟨149, true, (2402/15625)⟩⟩, ⟨.polynomial 47, [69, 92, 83, 18, 84, 45, 66], ⟨127, true, (28641/250000)⟩⟩, ⟨.polynomial 48, [71, 4, 70, 81, 27, 5, 34], ⟨679, true, (3829/40000)⟩⟩, ⟨.polynomial 27, [44, 81, 12, 37, 90, 13, 35], ⟨47, true, (319759/1000000)⟩⟩, ⟨.polynomial 40, [92, 79, 20, 8, 38, 81, 36], ⟨46, true, (22321/100000)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (22321/100000)⟩, ⟨47, true, (319759/1000000)⟩, ⟨679, true, (3829/40000)⟩, ⟨127, true, (28641/250000)⟩, ⟨149, true, (2402/15625)⟩, ⟨139, true, (8637/62500)⟩, ⟨567, true, (57209/500000)⟩, ⟨359, true, (232133/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨46, true, (22321/100000)⟩, ⟨47, true, (319759/1000000)⟩, ⟨679, true, (3829/40000)⟩, ⟨127, true, (28641/250000)⟩, ⟨149, true, (2402/15625)⟩, ⟨139, true, (8637/62500)⟩, ⟨567, true, (57209/500000)⟩, ⟨357, true, (69561/250000)⟩, ⟨346, true, (83767/500000)⟩, ⟨246, true, (157657/1000000)⟩, ⟨234, true, (101603/1000000)⟩, ⟨123, true, (137427/1000000)⟩, ⟨134, true, (258489/500000)⟩, ⟨249, true, (501331/1000000)⟩, ⟨124, true, (227501/500000)⟩, ⟨59, true, (313781/1000000)⟩, ⟨15, true, (18251/50000)⟩, ⟨14, true, (277047/500000)⟩, ⟨69, false, (625369/1000000)⟩, ⟨16, false, (590163/1000000)⟩, ⟨37, true, (116563/500000)⟩, ⟨67, true, (165361/1000000)⟩, ⟨17, true, (141907/1000000)⟩, ⟨247, true, (247717/1000000)⟩, ⟨13, true, (364861/1000000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 17, 18, 20, 21, 22, 26, 27, 29, 32, 33, 34, 39, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 43, [57, 28, 17, 49, 24, 47, 25], ⟨56, true, (42459/200000)⟩⟩, ⟨.polynomial 31, [11, 29, 15, 50, 12, 48, 26], ⟨256, true, (114517/1000000)⟩⟩, ⟨.polynomial 33, [2, 1, 49], ⟨45, true, (105701/200000)⟩⟩, ⟨.polynomial 34, [4, 25, 47], ⟨14, true, (277333/500000)⟩⟩, ⟨.polynomial 10, [13, 2, 51], ⟨245, true, (182587/500000)⟩⟩, ⟨.polynomial 49, [28, 8, 49], ⟨124, true, (455281/1000000)⟩⟩, ⟨.polynomial 11, [14, 55, 53], ⟨345, true, (176767/500000)⟩⟩, ⟨.polynomial 14, [54, 50, 13], ⟨457, true, (150209/500000)⟩⟩]
def state55 : List Endpoint := [⟨457, true, (150209/500000)⟩, ⟨345, true, (176767/500000)⟩, ⟨124, true, (455281/1000000)⟩, ⟨245, true, (182587/500000)⟩, ⟨14, true, (277333/500000)⟩, ⟨45, true, (105701/200000)⟩, ⟨256, true, (114517/1000000)⟩, ⟨56, true, (42459/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 36, [0, 38], ⟨479, true, (10039/62500)⟩⟩, ⟨.polynomial 15, [25], ⟨13, true, (18251/50000)⟩⟩, ⟨.polynomial 16, [22], ⟨145, false, (241511/500000)⟩⟩, ⟨.polynomial 17, [4], ⟨135, false, (323233/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 39, 34, 67, 69, 5, 24], ⟨347, true, (66213/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [32, 52, 34, 35, 28, 54, 53], ⟨579, true, (127791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [32, 16, 67, 35, 73, 23, 27], ⟨247, true, (248993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 6, 66, 0, 73, 11, 69], ⟨17, true, (4437/31250)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (4437/31250)⟩, ⟨247, true, (248993/1000000)⟩, ⟨579, true, (127791/1000000)⟩, ⟨347, true, (66213/200000)⟩, ⟨135, false, (323233/500000)⟩, ⟨145, false, (241511/500000)⟩, ⟨13, true, (18251/50000)⟩, ⟨479, true, (10039/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [47, 63, 65, 24, 36, 17, 71], ⟨67, true, (33109/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [48, 64, 66, 25, 24, 9], ⟨567, true, (114421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [49, 65, 67, 26, 23, 22, 59], ⟨169, true, (113943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 46, 67, 26, 75, 9], ⟨37, true, (46661/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [9, 48, 65, 67, 56, 54], ⟨16, false, (73763/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,9, false⟩, [10, 49, 66, 68, 56, 54, 75], ⟨69, false, (156323/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,4, false⟩, [11, 50, 67, 69, 17, 16], ⟨246, true, (9873/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [12, 51, 68, 70, 16, 35], ⟨346, true, (83803/500000)⟩⟩]
def state57 : List Endpoint := [⟨346, true, (83803/500000)⟩, ⟨246, true, (9873/62500)⟩, ⟨69, false, (156323/250000)⟩, ⟨16, false, (73763/125000)⟩, ⟨37, true, (46661/200000)⟩, ⟨169, true, (113943/1000000)⟩, ⟨567, true, (114421/1000000)⟩, ⟨67, true, (33109/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨346, true, (83803/500000)⟩, ⟨246, true, (9873/62500)⟩, ⟨69, false, (156323/250000)⟩, ⟨16, false, (73763/125000)⟩, ⟨37, true, (46661/200000)⟩, ⟨169, true, (113943/1000000)⟩, ⟨567, true, (114421/1000000)⟩, ⟨67, true, (33109/200000)⟩, ⟨17, true, (4437/31250)⟩, ⟨247, true, (248993/1000000)⟩, ⟨579, true, (127791/1000000)⟩, ⟨347, true, (66213/200000)⟩, ⟨135, false, (323233/500000)⟩, ⟨145, false, (241511/500000)⟩, ⟨13, true, (18251/50000)⟩, ⟨479, true, (10039/62500)⟩, ⟨45, true, (105701/200000)⟩, ⟨256, true, (114517/1000000)⟩, ⟨47, true, (319759/1000000)⟩, ⟨127, true, (28641/250000)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨346, false, (284329/1000000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 25, 27, 49, 50, 51, 52, 53, 54, 55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 41, [18, 8, 35], ⟨14, true, (554743/1000000)⟩⟩, ⟨.polynomial 19, [47, 9, 23], ⟨15, true, (365097/1000000)⟩⟩, ⟨.polynomial 20, [48, 46, 12], ⟨59, true, (313791/1000000)⟩⟩, ⟨.polynomial 21, [4, 20, 41], ⟨245, true, (73097/200000)⟩⟩, ⟨.polynomial 50, [13, 23, 39], ⟨124, true, (456557/1000000)⟩⟩, ⟨.polynomial 45, [14, 47, 20], ⟨249, true, (502617/1000000)⟩⟩, ⟨.polynomial 0, [6, 46, 44], ⟨345, true, (176803/500000)⟩⟩, ⟨.polynomial 22, [18, 46, 42], ⟨134, true, (103413/200000)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (103413/200000)⟩, ⟨345, true, (176803/500000)⟩, ⟨249, true, (502617/1000000)⟩, ⟨124, true, (456557/1000000)⟩, ⟨245, true, (73097/200000)⟩, ⟨59, true, (313791/1000000)⟩, ⟨15, true, (365097/1000000)⟩, ⟨14, true, (554743/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 23, [46, 42, 14], ⟨457, true, (300421/1000000)⟩⟩, ⟨.polynomial 2, [5, 45, 4, 47, 22], ⟨246, true, (79137/500000)⟩⟩, ⟨.polynomial 3, [3, 46, 2, 48, 23], ⟨346, true, (167637/1000000)⟩⟩, ⟨.polynomial 52, [3, 44, 52, 47, 35], ⟨148, true, (199543/1000000)⟩⟩, ⟨.polynomial 5, [59, 3, 58, 5, 40], ⟨357, true, (139137/500000)⟩⟩, ⟨.polynomial 46, [60, 50, 10, 6, 41], ⟨359, true, (232199/1000000)⟩⟩, ⟨.polynomial 7, [54, 5, 1, 52, 40], ⟨567, true, (114427/1000000)⟩⟩, ⟨.polynomial 48, [45, 1, 44, 55, 20, 2, 27], ⟨679, true, (9583/100000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (9583/100000)⟩, ⟨567, true, (114427/1000000)⟩, ⟨359, true, (232199/1000000)⟩, ⟨357, true, (139137/500000)⟩, ⟨148, true, (199543/1000000)⟩, ⟨346, true, (167637/1000000)⟩, ⟨246, true, (79137/500000)⟩, ⟨457, true, (300421/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [32, 55, 7, 30, 62, 8, 28], ⟨47, true, (80011/250000)⟩⟩, ⟨.polynomial 40, [64, 53, 15, 6, 31, 55, 29], ⟨46, true, (223383/1000000)⟩⟩, ⟨.polynomial 43, [66, 41, 17, 58, 32, 56, 38], ⟨56, true, (212413/1000000)⟩⟩, ⟨.polynomial 33, [1, 0, 57], ⟨45, true, (132199/250000)⟩⟩, ⟨.polynomial 34, [3, 28, 55], ⟨14, true, (138757/250000)⟩⟩, ⟨.polynomial 53, [4, 65, 36], ⟨49, true, (143417/250000)⟩⟩, ⟨.polynomial 11, [11, 62, 60], ⟨345, true, (353637/1000000)⟩⟩, ⟨.polynomial 14, [61, 57, 8], ⟨457, true, (300427/1000000)⟩⟩]
def state60 : List Endpoint := [⟨457, true, (300427/1000000)⟩, ⟨345, true, (353637/1000000)⟩, ⟨49, true, (143417/250000)⟩, ⟨14, true, (138757/250000)⟩, ⟨45, true, (132199/250000)⟩, ⟨56, true, (212413/1000000)⟩, ⟨46, true, (223383/1000000)⟩, ⟨47, true, (80011/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨457, true, (300427/1000000)⟩, ⟨345, true, (353637/1000000)⟩, ⟨49, true, (143417/250000)⟩, ⟨14, true, (138757/250000)⟩, ⟨45, true, (132199/250000)⟩, ⟨47, true, (80011/250000)⟩, ⟨679, true, (9583/100000)⟩, ⟨357, true, (139137/500000)⟩, ⟨148, true, (199543/1000000)⟩, ⟨346, true, (167637/1000000)⟩, ⟨246, true, (79137/500000)⟩, ⟨134, true, (103413/200000)⟩, ⟨249, true, (502617/1000000)⟩, ⟨59, true, (313791/1000000)⟩, ⟨15, true, (365097/1000000)⟩, ⟨69, false, (156323/250000)⟩, ⟨16, false, (73763/125000)⟩, ⟨37, true, (46661/200000)⟩, ⟨67, true, (33109/200000)⟩, ⟨17, true, (4437/31250)⟩, ⟨134, false, (63761/100000)⟩, ⟨145, true, (36239/100000)⟩, ⟨157, true, (130113/1000000)⟩, ⟨156, true, (17639/100000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 16, 18, 21, 22, 26, 27, 28, 31, 32, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 58, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 36, [0, 24], ⟨479, true, (160629/1000000)⟩⟩, ⟨.polynomial 15, [15], ⟨13, true, (365097/1000000)⟩⟩, ⟨.polynomial 16, [13], ⟨145, false, (96587/200000)⟩⟩, ⟨.polynomial 17, [4], ⟨135, false, (646363/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [20, 31, 22, 23, 17, 33, 32], ⟨579, true, (31949/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [20, 11, 43, 23, 47, 15, 17], ⟨247, true, (49961/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 5, 42, 0, 47, 9, 45], ⟨17, true, (142023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [32, 40, 41, 16, 5, 10, 21], ⟨16, true, (100663/250000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (100663/250000)⟩, ⟨17, true, (142023/1000000)⟩, ⟨247, true, (49961/200000)⟩, ⟨579, true, (31949/250000)⟩, ⟨135, false, (646363/1000000)⟩, ⟨145, false, (96587/200000)⟩, ⟨13, true, (365097/1000000)⟩, ⟨479, true, (160629/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [33, 41, 42, 17, 25, 13, 48], ⟨67, true, (165637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [6, 32, 41, 42, 6], ⟨156, false, (59387/200000)⟩⟩]
def state62 : List Endpoint := [⟨156, false, (59387/200000)⟩, ⟨67, true, (165637/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-365097/1000000),[])]
def factor1 : Polynomial := [((117801/250000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-143417/250000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-138757/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-313791/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((646363/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((63761/100000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((646363/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-199543/1000000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((63761/100000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-100663/250000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((59387/200000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((699573/1000000),[]), (1,[3, 8])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-31949/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-142023/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-130113/1000000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-165637/1000000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-80011/250000),[])]
def factor22 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-139137/500000),[])]
def factor26 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((907/1000),[]), (1,[3, 6])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (365097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((365097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (132199/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((132199/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (143417/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((143417/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (138757/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((138757/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (313791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((313791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (353637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((353637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (63761/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((63761/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (646363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((646363/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (199543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((199543/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (36239/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((36239/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (100663/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((100663/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (59387/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((59387/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (300427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((300427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (31949/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((31949/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (142023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((142023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (130113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((130113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (165637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((165637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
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
  · have he := hb (⟨47, true, (80011/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((80011/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨357, true, (139137/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((139137/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation35.terms (by simpa [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((69551/500000),(11183/40000)), ((134033/1000000),(7849/20000)), ((273777/500000),(200061/250000)), ((429577/1000000),(122459/200000)), ((273777/500000),(345229/500000)), ((347039/500000),(2603/3125)), ((15983/25000),(12704/15625)), ((144653/250000),(404503/500000)), ((113353/500000),(166887/500000)), ((139107/250000),(344967/500000)), ((200153/250000),1), ((69551/500000),(81461/200000)), ((134033/1000000),(330179/1000000)), ((222003/250000),1)]

def box0 : Box := [((31/251),(321467/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(194987/250000)), ((529671/1000000),(220/251)), ((678533/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(64811/125000)), ((367169/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(28747/62500)⟩, ⟨0,5,true,(33753/62500)⟩, ⟨1,3,false,(194987/250000)⟩, ⟨2,0,false,(6702/15625)⟩, ⟨2,13,true,(367169/500000)⟩, ⟨3,0,false,(321467/1000000)⟩, ⟨3,5,true,(678533/1000000)⟩, ⟨4,12,false,(64811/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(321467/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(107291/125000)), ((23343/55000),(620209/1000000)), ((529671/1000000),(43853/62500)), ((678533/1000000),(41957/50000)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((723387/1000000),1), ((31/251),(24963/50000)), ((31/251),(64811/125000)), ((367169/500000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(107291/125000)⟩, ⟨5,10,true,(723387/1000000)⟩, ⟨6,4,false,(804617/1000000)⟩, ⟨7,3,false,(78857/125000)⟩, ⟨8,4,false,(43853/62500)⟩, ⟨9,11,false,(24963/50000)⟩, ⟨10,3,false,(620209/1000000)⟩, ⟨11,5,false,(41957/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(321467/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(107291/125000)), ((23343/55000),(620209/1000000)), ((529671/1000000),(43853/62500)), ((678533/1000000),(41957/50000)), ((11253/20000),(220/251)), ((112353/250000),(220/251)), ((198457/1000000),(539733/1000000)), ((88279/250000),(777441/1000000)), ((723387/1000000),1), ((31/251),(24963/50000)), ((31/251),(8247/20000)), ((867663/1000000),1)]
def cutGroup2 : List Cut := [⟨11,12,false,(8247/20000)⟩, ⟨11,13,true,(867663/1000000)⟩, ⟨12,6,true,(11253/20000)⟩, ⟨13,7,true,(112353/250000)⟩, ⟨14,8,false,(539733/1000000)⟩, ⟨15,9,false,(389477/500000)⟩, ⟨16,8,true,(198457/1000000)⟩, ⟨17,9,false,(777441/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(321467/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(107291/125000)), ((23343/55000),(620209/1000000)), ((529671/1000000),(43853/62500)), ((678533/1000000),(41957/50000)), ((622671/1000000),(220/251)), ((274401/500000),(220/251)), ((43301/200000),(250601/500000)), ((125817/250000),(378019/500000)), ((723387/1000000),1), ((31/251),(24963/50000)), ((31/251),(8247/20000)), ((867663/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(193137/500000)⟩, ⟨19,7,true,(519631/1000000)⟩, ⟨20,9,false,(378019/500000)⟩, ⟨21,9,true,(125817/250000)⟩, ⟨22,7,true,(274401/500000)⟩, ⟨23,8,true,(43301/200000)⟩, ⟨24,6,true,(622671/1000000)⟩, ⟨25,8,false,(250601/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126561/1000000),(321467/1000000)), ((31/251),(56903/100000)), ((529671/1000000),(811607/1000000)), ((23343/55000),(620209/1000000)), ((529671/1000000),(43853/62500)), ((678533/1000000),(41957/50000)), ((622671/1000000),(220/251)), ((274401/500000),(220/251)), ((43301/200000),(354381/1000000)), ((526507/1000000),(698741/1000000)), ((723387/1000000),1), ((126561/1000000),(105619/250000)), ((31/251),(8247/20000)), ((867663/1000000),1)]
def cutGroup4 : List Cut := [⟨26,9,false,(698741/1000000)⟩, ⟨27,8,false,(354381/1000000)⟩, ⟨27,9,true,(526507/1000000)⟩, ⟨28,0,true,(126561/1000000)⟩, ⟨28,1,false,(56903/100000)⟩, ⟨29,11,true,(126561/1000000)⟩, ⟨30,2,false,(811607/1000000)⟩, ⟨30,11,false,(105619/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((4267/31250),(321467/1000000)), ((66183/500000),(400203/1000000)), ((107619/200000),(811607/1000000)), ((427837/1000000),(620209/1000000)), ((107619/200000),(43853/62500)), ((678533/1000000),(41957/50000)), ((622671/1000000),(220/251)), ((274401/500000),(220/251)), ((43301/200000),(354381/1000000)), ((526507/1000000),(698741/1000000)), ((723387/1000000),1), ((126561/1000000),(105619/250000)), ((130511/1000000),(8247/20000)), ((867663/1000000),1)]
def cutGroup5 : List Cut := [⟨31,12,true,(130511/1000000)⟩, ⟨32,1,true,(130511/1000000)⟩, ⟨33,1,false,(400203/1000000)⟩, ⟨33,3,true,(427837/1000000)⟩, ⟨34,4,true,(107619/200000)⟩, ⟨35,2,true,(107619/200000)⟩, ⟨36,0,true,(4267/31250)⟩, ⟨37,1,true,(66183/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4267/31250),(17757/62500)), ((66183/500000),(400203/1000000)), ((107619/200000),(80757/100000)), ((427837/1000000),(620209/1000000)), ((107619/200000),(43853/62500)), ((172893/250000),(41957/50000)), ((622671/1000000),(220/251)), ((274401/500000),(220/251)), ((43301/200000),(354381/1000000)), ((526507/1000000),(698741/1000000)), ((395007/500000),1), ((136917/1000000),(418869/1000000)), ((66183/500000),(84559/250000)), ((867663/1000000),1)]
def cutGroup6 : List Cut := [⟨3,0,false,(17757/62500)⟩, ⟨3,5,true,(172893/250000)⟩, ⟨4,12,false,(84559/250000)⟩, ⟨38,12,true,(66183/500000)⟩, ⟨39,11,true,(136917/1000000)⟩, ⟨5,2,false,(80757/100000)⟩, ⟨5,10,true,(395007/500000)⟩, ⟨5,11,false,(418869/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4267/31250),(17757/62500)), ((66183/500000),(400203/1000000)), ((107619/200000),(80757/100000)), ((427837/1000000),(61389/100000)), ((107619/200000),(694649/1000000)), ((172893/250000),(834603/1000000)), ((622671/1000000),(418501/500000)), ((567063/1000000),(25947/31250)), ((112683/500000),(354381/1000000)), ((526507/1000000),(698741/1000000)), ((395007/500000),1), ((136917/1000000),(418869/1000000)), ((66183/500000),(84559/250000)), ((884223/1000000),1)]
def cutGroup7 : List Cut := [⟨8,4,false,(694649/1000000)⟩, ⟨10,3,false,(61389/100000)⟩, ⟨11,5,false,(834603/1000000)⟩, ⟨11,13,true,(884223/1000000)⟩, ⟨40,6,false,(418501/500000)⟩, ⟨40,7,false,(25947/31250)⟩, ⟨19,7,true,(567063/1000000)⟩, ⟨23,8,true,(112683/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((17217/125000),(17757/62500)), ((66183/500000),(400203/1000000)), ((107619/200000),(402343/500000)), ((427837/1000000),(61389/100000)), ((107619/200000),(694649/1000000)), ((172893/250000),(834603/1000000)), ((126219/200000),(418501/500000)), ((567063/1000000),(25947/31250)), ((112683/500000),(169523/500000)), ((137639/250000),(345931/500000)), ((395007/500000),1), ((17217/125000),(8251/20000)), ((66183/500000),(84559/250000)), ((884223/1000000),1)]
def cutGroup8 : List Cut := [⟨24,6,true,(126219/200000)⟩, ⟨26,9,false,(345931/500000)⟩, ⟨27,8,false,(169523/500000)⟩, ⟨27,9,true,(137639/250000)⟩, ⟨28,0,true,(17217/125000)⟩, ⟨29,11,true,(17217/125000)⟩, ⟨30,2,false,(402343/500000)⟩, ⟨30,11,false,(8251/20000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2781/20000),(17757/62500)), ((66727/500000),(394029/1000000)), ((6829/12500),(200569/250000)), ((42929/100000),(61389/100000)), ((6829/12500),(694649/1000000)), ((172893/250000),(834603/1000000)), ((126219/200000),(418501/500000)), ((567063/1000000),(25947/31250)), ((112683/500000),(169523/500000)), ((137639/250000),(345931/500000)), ((395007/500000),1), ((17217/125000),(8251/20000)), ((66727/500000),(84559/250000)), ((884223/1000000),1)]
def cutGroup9 : List Cut := [⟨31,12,true,(66727/500000)⟩, ⟨32,1,true,(66727/500000)⟩, ⟨33,1,false,(394029/1000000)⟩, ⟨33,3,true,(42929/100000)⟩, ⟨34,4,true,(6829/12500)⟩, ⟨41,2,false,(200569/250000)⟩, ⟨35,2,true,(6829/12500)⟩, ⟨36,0,true,(2781/20000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((2781/20000),(11183/40000)), ((66853/500000),(394029/1000000)), ((6829/12500),(200569/250000)), ((42929/100000),(61389/100000)), ((6829/12500),(694649/1000000)), ((347039/500000),(834603/1000000)), ((126219/200000),(418501/500000)), ((567063/1000000),(25947/31250)), ((112683/500000),(169523/500000)), ((137639/250000),(345931/500000)), ((200153/250000),1), ((69551/500000),(4089/10000)), ((66853/500000),(330179/1000000)), ((884223/1000000),1)]
def cutGroup10 : List Cut := [⟨37,1,true,(66853/500000)⟩, ⟨3,0,false,(11183/40000)⟩, ⟨3,5,true,(347039/500000)⟩, ⟨4,12,false,(330179/1000000)⟩, ⟨38,12,true,(66853/500000)⟩, ⟨39,11,true,(69551/500000)⟩, ⟨5,10,true,(200153/250000)⟩, ⟨5,11,false,(4089/10000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((2781/20000),(11183/40000)), ((66853/500000),(394029/1000000)), ((6829/12500),(200569/250000)), ((42929/100000),(122459/200000)), ((6829/12500),(345229/500000)), ((347039/500000),(2603/3125)), ((126219/200000),(12704/15625)), ((144653/250000),(404503/500000)), ((113353/500000),(169523/500000)), ((137639/250000),(345931/500000)), ((200153/250000),1), ((69551/500000),(4089/10000)), ((66853/500000),(330179/1000000)), ((222003/250000),1)]
def cutGroup11 : List Cut := [⟨8,4,false,(345229/500000)⟩, ⟨10,3,false,(122459/200000)⟩, ⟨11,5,false,(2603/3125)⟩, ⟨11,13,true,(222003/250000)⟩, ⟨40,6,false,(12704/15625)⟩, ⟨40,7,false,(404503/500000)⟩, ⟨19,7,true,(144653/250000)⟩, ⟨23,8,true,(113353/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((69551/500000),(11183/40000)), ((134033/1000000),(394029/1000000)), ((6829/12500),(200569/250000)), ((42929/100000),(122459/200000)), ((6829/12500),(345229/500000)), ((347039/500000),(2603/3125)), ((15983/25000),(12704/15625)), ((144653/250000),(404503/500000)), ((113353/500000),(166887/500000)), ((139107/250000),(344967/500000)), ((200153/250000),1), ((69551/500000),(81461/200000)), ((134033/1000000),(330179/1000000)), ((222003/250000),1)]
def cutGroup12 : List Cut := [⟨24,6,true,(15983/25000)⟩, ⟨26,9,false,(344967/500000)⟩, ⟨27,8,false,(166887/500000)⟩, ⟨27,9,true,(139107/250000)⟩, ⟨28,0,true,(69551/500000)⟩, ⟨30,11,false,(81461/200000)⟩, ⟨31,12,true,(134033/1000000)⟩, ⟨32,1,true,(134033/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨33,1,false,(7849/20000)⟩, ⟨33,3,true,(429577/1000000)⟩, ⟨34,4,true,(273777/500000)⟩, ⟨41,2,false,(200061/250000)⟩, ⟨35,2,true,(273777/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-16479307459/50000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-26871662189/125000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-5490545833/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    apply Bracket.fact_intro (0,5,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
            [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((22216791597/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-16726615219/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-214178944691/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-22377360127/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-85296510019/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-359547870281/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,4,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-7588415747/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-19921165763/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,6) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2007801159/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,1,7) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-32426252157/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-63813567573/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14704669643/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (2,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-10689/50000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-5553062489/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,6,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((42069778387/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,1,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-79960746091/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (4,7,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-12823188683/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((-88908773/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((4388349287/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨157, false, (30835917577/125000000000)⟩, ⟨479, false, (356137219691/1000000000000)⟩, ⟨459, false, (352062607271/1000000000000)⟩, ⟨145, false, (244274415729/500000000000)⟩, ⟨138, false, (59989090213/100000000000)⟩, ⟨358, false, (226223/500000)⟩, ⟨134, false, (71213399659/100000000000)⟩, ⟨345, false, (226223/500000)⟩, ⟨259, false, (22257/40000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨249, false, (865967/1000000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (852862787/1562500000)⟩, ⟨12, false, (2723045721/10000000000)⟩, ⟨24, false, (102537741/250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (7264318501/62500000000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (9929887539/62500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (155767307379/500000000000)⟩, ⟨346, true, (49612568931/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨126, true, (19921165763/50000000000)⟩, ⟨249, true, (566261879967/1000000000000)⟩, ⟨247, true, (359547870281/1000000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (414503/1000000)⟩, ⟨45, true, (3066848839/6250000000)⟩, ⟨37, true, (26871662189/125000000000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨29, true, (29755728099/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (14783953447/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,7) true (30835917577/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((30835917577/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,9) false (356137219691/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 false
              [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12])] ((356137219691/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (352062607271/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((352062607271/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (244274415729/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((244274415729/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (59989090213/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((59989090213/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (226223/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((226223/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (71213399659/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((71213399659/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (226223/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((226223/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (22257/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((22257/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1001060537/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1001060537/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (865967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((865967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (160676721611/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((160676721611/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (346929/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((346929/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (57897940023/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((57897940023/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (9580503393/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((9580503393/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (119769951741/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((119769951741/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (32878590573/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((32878590573/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (346929/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((346929/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,4) true (852862787/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((852862787/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (2723045721/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((2723045721/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (102537741/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((102537741/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (7264318501/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-7264318501/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,7) true (9929887539/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 7 false
              [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((-9929887539/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (273777/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-273777/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (155767307379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-155767307379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (49612568931/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-49612568931/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (29755728099/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-29755728099/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (19921165763/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-19921165763/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (566261879967/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-566261879967/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (359547870281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-359547870281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (11805491651/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11805491651/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (414503/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-414503/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (3066848839/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-3066848839/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (26871662189/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-26871662189/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (273777/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-273777/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (5963054963/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5963054963/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (29755728099/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-29755728099/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (14783953447/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-14783953447/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (95777299071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-95777299071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (7121409427/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-7121409427/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(-1,[45, 146]), (-1,[14, 456]), (1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (-1,[134, 456]), (1,[346, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,6⟩
def clause : Clause := [[(1,[345, 156]), (-1,[135, 456]), (-1,[356, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(1,[345, 567]), (-1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,4,5,7,9⟩
def clause : Clause := [[(-1,[145, 179]), (-1,[147, 159]), (1,[149, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 5 2 1 7 9
def clause : Clause := [[(1,[127, 59]), (-1,[179, 25]), (-1,[279, 15]), (-1,[129, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [[(-1,[35, 467]), (1,[357, 46]), (-1,[57, 346]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(-1,[35, 146]), (1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 6 0 3 4 1
def clause : Clause := [[(-1,[34, 156]), (1,[134, 56]), (-1,[14, 356]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (1,[679, 15]), (-1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(1,[45, 367]), (-1,[457, 36]), (-1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(-1,[134, 468]), (1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(-1,[45]), (-1,[59]), (1,[49]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.2
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [39, 35, 32], ⟨345, true, (11409/40000)⟩⟩, ⟨.polynomial 0, [8, 36, 33], ⟨346, false, (133223/500000)⟩⟩, ⟨.polynomial 1, [40, 36, 31], ⟨134, true, (248767/500000)⟩⟩, ⟨.polynomial 2, [37, 36, 26], ⟨136, true, (172439/500000)⟩⟩, ⟨.polynomial 3, [36, 34, 30], ⟨145, true, (302229/1000000)⟩⟩, ⟨.polynomial 4, [68, 50, 65, 52, 26], ⟨123, true, (154929/1000000)⟩⟩, ⟨.polynomial 5, [0, 43, 52, 3, 10], ⟨234, true, (2023/20000)⟩⟩, ⟨.polynomial 6, [60, 37, 59, 39, 10], ⟨46, true, (172313/1000000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (172313/1000000)⟩, ⟨234, true, (2023/20000)⟩, ⟨123, true, (154929/1000000)⟩, ⟨145, true, (302229/1000000)⟩, ⟨136, true, (172439/500000)⟩, ⟨134, true, (248767/500000)⟩, ⟨346, false, (133223/500000)⟩, ⟨345, true, (11409/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [7, 38, 5, 40, 11], ⟨346, true, (29801/200000)⟩⟩, ⟨.polynomial 8, [64, 41, 62, 44, 16], ⟨56, true, (213411/1000000)⟩⟩, ⟨.polynomial 9, [65, 41, 61, 9, 28], ⟨357, true, (51969/200000)⟩⟩, ⟨.polynomial 10, [47, 43, 46, 6, 18], ⟨156, true, (10917/62500)⟩⟩, ⟨.polynomial 11, [47, 43, 1, 44, 19], ⟨567, true, (110759/1000000)⟩⟩, ⟨.polynomial 12, [49, 42, 47, 8, 19], ⟨157, true, (1734/15625)⟩⟩, ⟨.polynomial 13, [9, 36, 43, 39, 14], ⟨149, true, (148999/1000000)⟩⟩, ⟨.polynomial 14, [59, 37, 55, 44, 16], ⟨127, true, (3693/31250)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (3693/31250)⟩, ⟨149, true, (148999/1000000)⟩, ⟨157, true, (1734/15625)⟩, ⟨567, true, (110759/1000000)⟩, ⟨156, true, (10917/62500)⟩, ⟨357, true, (51969/200000)⟩, ⟨56, true, (213411/1000000)⟩, ⟨346, true, (29801/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [12, 67, 39, 71, 50, 6, 31], ⟨367, true, (53667/250000)⟩⟩, ⟨.polynomial 16, [46, 67, 39, 70, 2, 68, 32], ⟨479, true, (178339/1000000)⟩⟩, ⟨.polynomial 17, [62, 67, 0, 78, 58, 70, 28], ⟨17, true, (102281/1000000)⟩⟩, ⟨.polynomial 18, [72, 59, 50, 76, 70, 62, 27], ⟨47, true, (118169/500000)⟩⟩, ⟨.polynomial 19, [81, 49, 71, 65, 78, 15, 37], ⟨257, true, (145299/1000000)⟩⟩, ⟨.polynomial 20, [72, 6, 69, 16, 71, 50, 38], ⟨579, true, (48937/500000)⟩⟩, ⟨.polynomial 21, [15, 10, 67, 57, 16, 54, 28], ⟨256, true, (7633/62500)⟩⟩, ⟨.polynomial 22, [3, 4, 52], ⟨14, true, (431619/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (431619/1000000)⟩, ⟨256, true, (7633/62500)⟩, ⟨579, true, (48937/500000)⟩, ⟨257, true, (145299/1000000)⟩, ⟨47, true, (118169/500000)⟩, ⟨17, true, (102281/1000000)⟩, ⟨479, true, (178339/1000000)⟩, ⟨367, true, (53667/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 5, 10], ⟨15, true, (306257/1000000)⟩⟩, ⟨.polynomial 24, [4, 65, 3], ⟨259, true, (336173/1000000)⟩⟩, ⟨.polynomial 25, [17, 61, 58], ⟨345, true, (67001/200000)⟩⟩, ⟨.polynomial 26, [61, 10, 50], ⟨136, true, (100167/250000)⟩⟩, ⟨.polynomial 27, [60, 58, 16], ⟨145, true, (11271/31250)⟩⟩, ⟨.polynomial 28, [61, 57, 16], ⟨457, true, (296759/1000000)⟩⟩, ⟨.polynomial 29, [0, 32], ⟨479, true, (19463/100000)⟩⟩, ⟨.polynomial 30, [6], ⟨13, true, (306257/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (306257/1000000)⟩, ⟨479, true, (19463/100000)⟩, ⟨457, true, (296759/1000000)⟩, ⟨145, true, (11271/31250)⟩, ⟨136, true, (100167/250000)⟩, ⟨345, true, (67001/200000)⟩, ⟨259, true, (336173/1000000)⟩, ⟨15, true, (306257/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [3], ⟨134, false, (19979/31250)⟩⟩, ⟨.polynomial 32, [6], ⟨135, false, (132999/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,1, false⟩, [52, 66, 24, 26, 94, 45, 43], ⟨126, false, (128387/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 21, 16, 86, 94, 12, 77], ⟨267, true, (90859/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [51, 22, 17, 87, 92, 9, 33], ⟨347, true, (86181/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 6, 77, 81, 97, 13, 86], ⟨17, true, (25873/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [3, 61, 2, 22, 12, 63, 62], ⟨579, true, (128229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,4, true⟩, [46, 71, 74, 30, 95, 57], ⟨46, false, (345057/1000000)⟩⟩]
def state4 : List Endpoint := [⟨46, false, (345057/1000000)⟩, ⟨579, true, (128229/1000000)⟩, ⟨17, true, (25873/200000)⟩, ⟨347, true, (86181/250000)⟩, ⟨267, true, (90859/500000)⟩, ⟨126, false, (128387/200000)⟩, ⟨135, false, (132999/200000)⟩, ⟨134, false, (19979/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨46, false, (345057/1000000)⟩, ⟨579, true, (128229/1000000)⟩, ⟨17, true, (25873/200000)⟩, ⟨347, true, (86181/250000)⟩, ⟨267, true, (90859/500000)⟩, ⟨135, false, (132999/200000)⟩, ⟨134, false, (19979/31250)⟩, ⟨13, true, (306257/1000000)⟩, ⟨457, true, (296759/1000000)⟩, ⟨145, true, (11271/31250)⟩, ⟨136, true, (100167/250000)⟩, ⟨345, true, (67001/200000)⟩, ⟨367, true, (53667/250000)⟩, ⟨357, true, (51969/200000)⟩, ⟨56, true, (213411/1000000)⟩, ⟨346, true, (29801/200000)⟩, ⟨234, true, (2023/20000)⟩, ⟨134, true, (248767/500000)⟩, ⟨346, false, (133223/500000)⟩, ⟨459, false, (352062607271/1000000000000)⟩, ⟨145, false, (244274415729/500000000000)⟩, ⟨138, false, (59989090213/100000000000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨249, false, (865967/1000000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (852862787/1562500000)⟩, ⟨12, false, (2723045721/10000000000)⟩, ⟨24, false, (102537741/250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨247, true, (359547870281/1000000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (3066848839/6250000000)⟩, ⟨37, true, (26871662189/125000000000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨26, true, (14783953447/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 23, 29, 30, 31, 33, 37, 38, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77, 80, 81, 84, 85, 86, 89, 91, 93, 94, 95, 96, 99, 100, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 3,1, false⟩, [23, 45, 47, 15, 6, 5], ⟨136, false, (52303/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [24, 46, 48, 16, 49, 10], ⟨156, true, (37337/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [25, 47, 49, 17, 15, 10], ⟨567, true, (114409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 46, 49, 6, 51, 12], ⟨157, true, (26423/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [9, 0, 50, 17, 69, 67, 66], ⟨27, true, (53391/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [4, 43, 17, 51, 10, 52], ⟨357, false, (205987/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [26, 4, 50, 51, 66, 65, 13], ⟨36, true, (347171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,1, false⟩, [27, 5, 51, 52, 33, 31], ⟨126, false, (15487/25000)⟩⟩]
def state5 : List Endpoint := [⟨126, false, (15487/25000)⟩, ⟨36, true, (347171/1000000)⟩, ⟨357, false, (205987/500000)⟩, ⟨27, true, (53391/500000)⟩, ⟨157, true, (26423/200000)⟩, ⟨567, true, (114409/1000000)⟩, ⟨156, true, (37337/200000)⟩, ⟨136, false, (52303/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [28, 6, 52, 53, 19, 25], ⟨346, true, (158481/1000000)⟩⟩, ⟨.polynomial 33, [65, 11, 5], ⟨15, true, (4431/12500)⟩⟩, ⟨.polynomial 0, [1, 57, 55], ⟨345, true, (344481/1000000)⟩⟩, ⟨.polynomial 1, [14, 57, 54], ⟨134, true, (132681/250000)⟩⟩, ⟨.polynomial 3, [57, 56, 10], ⟨145, true, (74537/200000)⟩⟩, ⟨.polynomial 34, [58, 55, 10], ⟨457, true, (300409/1000000)⟩⟩, ⟨.polynomial 4, [79, 67, 76, 30, 50], ⟨123, true, (156777/1000000)⟩⟩, ⟨.polynomial 5, [0, 64, 69, 3, 36], ⟨234, true, (53291/500000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (53291/500000)⟩, ⟨123, true, (156777/1000000)⟩, ⟨457, true, (300409/1000000)⟩, ⟨145, true, (74537/200000)⟩, ⟨134, true, (132681/250000)⟩, ⟨345, true, (344481/1000000)⟩, ⟨15, true, (4431/12500)⟩, ⟨346, true, (158481/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 7, [5, 60, 4, 61, 36], ⟨346, true, (166603/1000000)⟩⟩, ⟨.polynomial 9, [76, 3, 73, 6, 50], ⟨357, true, (284821/1000000)⟩⟩, ⟨.polynomial 10, [66, 63, 65, 5, 41], ⟨156, true, (94577/500000)⟩⟩, ⟨.polynomial 11, [66, 5, 1, 64, 42], ⟨567, true, (120293/1000000)⟩⟩, ⟨.polynomial 12, [68, 63, 66, 7, 26], ⟨157, true, (66931/500000)⟩⟩, ⟨.polynomial 35, [58, 84, 71, 11, 72, 77, 50], ⟨127, true, (129117/1000000)⟩⟩, ⟨.polynomial 15, [32, 78, 60, 81, 68, 36, 52], ⟨367, true, (112749/500000)⟩⟩, ⟨.polynomial 36, [80, 69, 9, 30, 79, 11, 28], ⟨47, true, (70299/250000)⟩⟩]
def state7 : List Endpoint := [⟨47, true, (70299/250000)⟩, ⟨367, true, (112749/500000)⟩, ⟨127, true, (129117/1000000)⟩, ⟨157, true, (66931/500000)⟩, ⟨567, true, (120293/1000000)⟩, ⟨156, true, (94577/500000)⟩, ⟨357, true, (284821/1000000)⟩, ⟨346, true, (166603/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [87, 67, 80, 77, 19, 11, 56], ⟨257, true, (32429/200000)⟩⟩, ⟨.polynomial 37, [84, 67, 81, 8, 83, 70, 19], ⟨46, true, (13109/62500)⟩⟩, ⟨.polynomial 21, [10, 7, 79, 73, 11, 71, 32], ⟨256, true, (140203/1000000)⟩⟩, ⟨.polynomial 38, [86, 83, 21], ⟨37, true, (11429/50000)⟩⟩, ⟨.polynomial 22, [4, 30, 71], ⟨14, true, (503561/1000000)⟩⟩, ⟨.polynomial 23, [85, 31, 8], ⟨15, true, (356227/1000000)⟩⟩, ⟨.polynomial 24, [5, 80, 31], ⟨259, true, (191687/500000)⟩⟩, ⟨.polynomial 39, [9, 35, 69], ⟨126, true, (80767/200000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (80767/200000)⟩, ⟨259, true, (191687/500000)⟩, ⟨15, true, (356227/1000000)⟩, ⟨14, true, (503561/1000000)⟩, ⟨37, true, (11429/50000)⟩, ⟨256, true, (140203/1000000)⟩, ⟨46, true, (13109/62500)⟩, ⟨257, true, (32429/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (80767/200000)⟩, ⟨259, true, (191687/500000)⟩, ⟨15, true, (356227/1000000)⟩, ⟨14, true, (503561/1000000)⟩, ⟨37, true, (11429/50000)⟩, ⟨256, true, (140203/1000000)⟩, ⟨46, true, (13109/62500)⟩, ⟨47, true, (70299/250000)⟩, ⟨367, true, (112749/500000)⟩, ⟨127, true, (129117/1000000)⟩, ⟨157, true, (66931/500000)⟩, ⟨567, true, (120293/1000000)⟩, ⟨156, true, (94577/500000)⟩, ⟨357, true, (284821/1000000)⟩, ⟨346, true, (166603/1000000)⟩, ⟨234, true, (53291/500000)⟩, ⟨134, true, (132681/250000)⟩, ⟨126, false, (15487/25000)⟩, ⟨36, true, (347171/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨17, true, (25873/200000)⟩, ⟨56, true, (213411/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨459, false, (352062607271/1000000000000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨249, false, (865967/1000000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (852862787/1562500000)⟩, ⟨12, false, (2723045721/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨247, true, (359547870281/1000000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨26, true, (14783953447/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 25, 32, 34, 46, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [14, 48, 46], ⟨345, true, (352603/1000000)⟩⟩, ⟨.polynomial 26, [48, 9, 40], ⟨136, true, (205749/500000)⟩⟩, ⟨.polynomial 27, [48, 47, 14], ⟨145, true, (187577/500000)⟩⟩, ⟨.polynomial 28, [49, 46, 14], ⟨457, true, (306293/1000000)⟩⟩, ⟨.polynomial 29, [0, 27], ⟨479, true, (200883/1000000)⟩⟩, ⟨.polynomial 30, [7], ⟨13, true, (356227/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨134, false, (312423/500000)⟩⟩, ⟨.polynomial 31, [23], ⟨145, false, (117319/250000)⟩⟩]
def state9 : List Endpoint := [⟨145, false, (117319/250000)⟩, ⟨134, false, (312423/500000)⟩, ⟨13, true, (356227/1000000)⟩, ⟨479, true, (200883/1000000)⟩, ⟨457, true, (306293/1000000)⟩, ⟨145, true, (187577/500000)⟩, ⟨136, true, (205749/500000)⟩, ⟨345, true, (352603/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 32, [7], ⟨135, false, (647397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [44, 55, 30, 15, 3, 2, 0], ⟨136, false, (7893/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 20, 30, 67, 70, 15, 10], ⟨267, true, (193513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 21, 31, 68, 70, 10, 27], ⟨347, true, (358003/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [44, 22, 32, 69, 30, 60, 10], ⟨367, true, (112923/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 8, 64, 66, 74, 16, 69], ⟨17, true, (137091/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [31, 53, 3, 23, 15, 55, 54], ⟨579, true, (8537/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [40, 61, 63, 29, 19, 22, 72], ⟨67, true, (159551/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (159551/1000000)⟩, ⟨579, true, (8537/62500)⟩, ⟨17, true, (137091/1000000)⟩, ⟨367, true, (112923/500000)⟩, ⟨347, true, (358003/1000000)⟩, ⟨267, true, (193513/1000000)⟩, ⟨136, false, (7893/15625)⟩, ⟨135, false, (647397/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [41, 62, 64, 30, 65, 13], ⟨156, true, (94831/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [42, 63, 65, 31, 30, 13], ⟨567, true, (121503/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 62, 65, 6, 43, 10], ⟨457, false, (198463/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 63, 66, 7, 68, 16], ⟨157, true, (34333/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 0, 67, 33, 84, 82, 81], ⟨27, true, (107157/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [11, 60, 8, 68, 12, 69], ⟨357, false, (3919/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [14, 5, 67, 68, 81, 80, 16], ⟨36, true, (359087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,1, false⟩, [15, 6, 68, 69, 51, 49], ⟨126, false, (611927/1000000)⟩⟩]
def state11 : List Endpoint := [⟨126, false, (611927/1000000)⟩, ⟨36, true, (359087/1000000)⟩, ⟨357, false, (3919/10000)⟩, ⟨27, true, (107157/1000000)⟩, ⟨157, true, (34333/250000)⟩, ⟨457, false, (198463/500000)⟩, ⟨567, true, (121503/1000000)⟩, ⟨156, true, (94831/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [16, 7, 69, 70, 23, 40], ⟨346, true, (35011/200000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 7, 68, 71, 88, 87, 4], ⟨26, true, (148627/1000000)⟩⟩, ⟨.polynomial 33, [83, 12, 6], ⟨15, true, (367423/1000000)⟩⟩, ⟨.polynomial 40, [13, 11, 66], ⟨16, true, (194821/500000)⟩⟩, ⟨.polynomial 0, [3, 76, 74], ⟨345, true, (72211/200000)⟩⟩, ⟨.polynomial 1, [17, 76, 73], ⟨134, true, (544003/1000000)⟩⟩, ⟨.polynomial 2, [77, 17, 69], ⟨136, true, (205923/500000)⟩⟩, ⟨.polynomial 3, [77, 76, 14], ⟨145, true, (187831/500000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (187831/500000)⟩, ⟨136, true, (205923/500000)⟩, ⟨134, true, (544003/1000000)⟩, ⟨345, true, (72211/200000)⟩, ⟨16, true, (194821/500000)⟩, ⟨15, true, (367423/1000000)⟩, ⟨26, true, (148627/1000000)⟩, ⟨346, true, (35011/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨145, true, (187831/500000)⟩, ⟨136, true, (205923/500000)⟩, ⟨134, true, (544003/1000000)⟩, ⟨345, true, (72211/200000)⟩, ⟨16, true, (194821/500000)⟩, ⟨15, true, (367423/1000000)⟩, ⟨26, true, (148627/1000000)⟩, ⟨126, false, (611927/1000000)⟩, ⟨36, true, (359087/1000000)⟩, ⟨357, false, (3919/10000)⟩, ⟨27, true, (107157/1000000)⟩, ⟨567, true, (121503/1000000)⟩, ⟨579, true, (8537/62500)⟩, ⟨267, true, (193513/1000000)⟩, ⟨136, false, (7893/15625)⟩, ⟨135, false, (647397/1000000)⟩, ⟨145, false, (117319/250000)⟩, ⟨134, false, (312423/500000)⟩, ⟨13, true, (356227/1000000)⟩, ⟨479, true, (200883/1000000)⟩, ⟨234, true, (53291/500000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (852862787/1562500000)⟩, ⟨12, false, (2723045721/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 17, 21, 22, 23, 24, 25, 26, 27, 47, 51, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [44, 41, 11], ⟨457, true, (307503/1000000)⟩⟩, ⟨.polynomial 41, [61, 3, 19, 21, 35], ⟨123, true, (162247/1000000)⟩⟩, ⟨.polynomial 42, [22, 49, 0, 5, 19], ⟨235, true, (187149/1000000)⟩⟩, ⟨.polynomial 43, [0, 51, 55, 6, 26], ⟨234, true, (56341/500000)⟩⟩, ⟨.polynomial 7, [7, 47, 6, 48, 20], ⟨346, true, (89681/500000)⟩⟩, ⟨.polynomial 44, [60, 5, 10, 8, 20], ⟨45, true, (522639/1000000)⟩⟩, ⟨.polynomial 8, [61, 50, 0, 52, 30], ⟨56, true, (219977/1000000)⟩⟩, ⟨.polynomial 9, [62, 6, 61, 10, 40], ⟨357, true, (73171/250000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (73171/250000)⟩, ⟨56, true, (219977/1000000)⟩, ⟨45, true, (522639/1000000)⟩, ⟨346, true, (89681/500000)⟩, ⟨234, true, (56341/500000)⟩, ⟨235, true, (187149/1000000)⟩, ⟨123, true, (162247/1000000)⟩, ⟨457, true, (307503/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [55, 52, 54, 8, 32], ⟨156, true, (94883/500000)⟩⟩, ⟨.polynomial 11, [55, 8, 1, 53, 33], ⟨567, true, (15421/125000)⟩⟩, ⟨.polynomial 45, [28, 10, 15, 12, 25], ⟨14, true, (515449/1000000)⟩⟩, ⟨.polynomial 46, [29, 48, 15, 56, 25], ⟨17, true, (34329/250000)⟩⟩, ⟨.polynomial 47, [30, 48, 65, 57, 40], ⟨139, true, (36079/200000)⟩⟩, ⟨.polynomial 12, [60, 55, 58, 13, 30], ⟨157, true, (2147/15625)⟩⟩, ⟨.polynomial 48, [16, 53, 1, 14, 29], ⟨149, true, (22853/125000)⟩⟩, ⟨.polynomial 35, [51, 73, 64, 20, 65, 69, 44], ⟨127, true, (131629/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (131629/1000000)⟩, ⟨149, true, (22853/125000)⟩, ⟨157, true, (2147/15625)⟩, ⟨139, true, (36079/200000)⟩, ⟨17, true, (34329/250000)⟩, ⟨14, true, (515449/1000000)⟩, ⟨567, true, (15421/125000)⟩, ⟨156, true, (94883/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [17, 70, 53, 71, 61, 9, 46], ⟨367, true, (228943/1000000)⟩⟩, ⟨.polynomial 36, [11, 62, 16, 35, 71, 19, 32], ⟨47, true, (322427/1000000)⟩⟩, ⟨.polynomial 19, [76, 60, 72, 69, 28, 18, 50], ⟨257, true, (81403/500000)⟩⟩, ⟨.polynomial 49, [74, 62, 24, 14, 37, 63, 34], ⟨46, true, (1853/8000)⟩⟩, ⟨.polynomial 50, [76, 11, 9, 66, 38, 64, 37], ⟨56, true, (110143/500000)⟩⟩, ⟨.polynomial 21, [17, 12, 72, 67, 19, 65, 38], ⟨256, true, (9139/62500)⟩⟩, ⟨.polynomial 51, [81, 58, 11, 71, 79, 41, 48], ⟨79, true, (25883/250000)⟩⟩, ⟨.polynomial 52, [83, 58, 41], ⟨123, true, (88461/500000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (88461/500000)⟩, ⟨79, true, (25883/250000)⟩, ⟨256, true, (9139/62500)⟩, ⟨56, true, (110143/500000)⟩, ⟨46, true, (1853/8000)⟩, ⟨257, true, (81403/500000)⟩, ⟨47, true, (322427/1000000)⟩, ⟨367, true, (228943/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [79, 78, 33], ⟨37, true, (124327/500000)⟩⟩, ⟨.polynomial 53, [5, 4, 69], ⟨45, true, (544911/1000000)⟩⟩, ⟨.polynomial 22, [8, 14, 68], ⟨14, true, (552743/1000000)⟩⟩, ⟨.polynomial 23, [81, 15, 13], ⟨15, true, (91931/250000)⟩⟩, ⟨.polynomial 24, [9, 77, 40], ⟨259, true, (196199/500000)⟩⟩, ⟨.polynomial 39, [13, 42, 66], ⟨126, true, (209071/500000)⟩⟩, ⟨.polynomial 25, [25, 76, 74], ⟨345, true, (182681/500000)⟩⟩, ⟨.polynomial 26, [76, 14, 68], ⟨136, true, (414943/1000000)⟩⟩]
def state16 : List Endpoint := [⟨136, true, (414943/1000000)⟩, ⟨345, true, (182681/500000)⟩, ⟨126, true, (209071/500000)⟩, ⟨259, true, (196199/500000)⟩, ⟨15, true, (91931/250000)⟩, ⟨14, true, (552743/1000000)⟩, ⟨45, true, (544911/1000000)⟩, ⟨37, true, (124327/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [76, 75, 23], ⟨145, true, (187883/500000)⟩⟩, ⟨.polynomial 28, [77, 74, 23], ⟨457, true, (38671/125000)⟩⟩, ⟨.polynomial 30, [6], ⟨13, true, (91931/250000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (312117/500000)⟩⟩, ⟨.polynomial 31, [38], ⟨145, false, (455997/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨135, false, (317319/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [71, 82, 17, 18, 3, 2, 0], ⟨136, false, (62027/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 25, 27, 93, 45, 17, 9], ⟨267, true, (99849/500000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (99849/500000)⟩, ⟨136, false, (62027/125000)⟩, ⟨135, false, (317319/500000)⟩, ⟨145, false, (455997/1000000)⟩, ⟨134, false, (312117/500000)⟩, ⟨13, true, (91931/250000)⟩, ⟨457, true, (38671/125000)⟩, ⟨145, true, (187883/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨267, true, (99849/500000)⟩, ⟨136, false, (62027/125000)⟩, ⟨135, false, (317319/500000)⟩, ⟨145, false, (455997/1000000)⟩, ⟨134, false, (312117/500000)⟩, ⟨13, true, (91931/250000)⟩, ⟨457, true, (38671/125000)⟩, ⟨145, true, (187883/500000)⟩, ⟨136, true, (414943/1000000)⟩, ⟨345, true, (182681/500000)⟩, ⟨259, true, (196199/500000)⟩, ⟨15, true, (91931/250000)⟩, ⟨14, true, (552743/1000000)⟩, ⟨45, true, (544911/1000000)⟩, ⟨37, true, (124327/500000)⟩, ⟨123, true, (88461/500000)⟩, ⟨79, true, (25883/250000)⟩, ⟨46, true, (1853/8000)⟩, ⟨47, true, (322427/1000000)⟩, ⟨127, true, (131629/1000000)⟩, ⟨149, true, (22853/125000)⟩, ⟨157, true, (2147/15625)⟩, ⟨139, true, (36079/200000)⟩, ⟨17, true, (34329/250000)⟩, ⟨357, true, (73171/250000)⟩, ⟨346, true, (89681/500000)⟩, ⟨234, true, (56341/500000)⟩, ⟨134, true, (544003/1000000)⟩, ⟨126, false, (611927/1000000)⟩, ⟨36, true, (359087/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (2723045721/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 25, 26, 27, 28, 32, 35, 36, 42, 47, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [39, 21, 23, 62, 64, 9, 27], ⟨347, true, (365141/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [40, 22, 24, 63, 30, 55, 9], ⟨367, true, (115907/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [30, 47, 2, 21, 12, 49, 48], ⟨579, true, (69251/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [36, 55, 57, 28, 66, 16], ⟨56, true, (44911/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [37, 56, 58, 29, 9, 16, 15], ⟨16, true, (202877/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [38, 57, 59, 30, 19, 23, 67], ⟨67, true, (172153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [39, 58, 60, 31, 61, 13], ⟨156, true, (189787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [40, 59, 61, 32, 31, 13], ⟨567, true, (123751/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (123751/1000000)⟩, ⟨156, true, (189787/1000000)⟩, ⟨67, true, (172153/1000000)⟩, ⟨16, true, (202877/500000)⟩, ⟨56, true, (44911/200000)⟩, ⟨579, true, (69251/500000)⟩, ⟨367, true, (115907/500000)⟩, ⟨347, true, (365141/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [41, 60, 62, 33, 30, 28, 55], ⟨169, true, (129427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 59, 62, 8, 42, 12], ⟨457, false, (387533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 60, 63, 9, 65, 17], ⟨157, true, (68779/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 0, 64, 35, 79, 77, 76], ⟨27, true, (53721/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 57, 10, 65, 17, 7], ⟨17, true, (144963/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 58, 11, 66, 15, 67], ⟨357, false, (379323/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 59, 12, 67, 69, 7], ⟨157, true, (138191/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [18, 8, 66, 67, 79, 78, 20], ⟨36, true, (181603/500000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (181603/500000)⟩, ⟨157, true, (138191/1000000)⟩, ⟨357, false, (379323/1000000)⟩, ⟨17, true, (144963/1000000)⟩, ⟨27, true, (53721/500000)⟩, ⟨157, true, (68779/500000)⟩, ⟨457, false, (387533/1000000)⟩, ⟨169, true, (129427/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 2,1, false⟩, [19, 9, 67, 68, 51, 50], ⟨126, false, (37897/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [20, 10, 68, 69, 26, 44], ⟨346, true, (185463/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [8, 10, 67, 70, 85, 84, 6], ⟨26, true, (150169/1000000)⟩⟩, ⟨.polynomial 54, [36, 15, 71], ⟨45, true, (27459/50000)⟩⟩, ⟨.polynomial 55, [38, 7, 70], ⟨14, true, (56039/100000)⟩⟩, ⟨.polynomial 33, [83, 8, 6], ⟨15, true, (188077/500000)⟩⟩, ⟨.polynomial 56, [84, 38, 19], ⟨59, true, (167517/500000)⟩⟩, ⟨.polynomial 40, [10, 17, 68], ⟨16, true, (102529/250000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (102529/250000)⟩, ⟨59, true, (167517/500000)⟩, ⟨15, true, (188077/500000)⟩, ⟨14, true, (56039/100000)⟩, ⟨45, true, (27459/50000)⟩, ⟨26, true, (150169/1000000)⟩, ⟨346, true, (185463/1000000)⟩, ⟨126, false, (37897/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 0, [6, 78, 76], ⟨345, true, (371463/1000000)⟩⟩, ⟨.polynomial 1, [24, 78, 75], ⟨134, true, (551141/1000000)⟩⟩, ⟨.polynomial 3, [78, 77, 19], ⟨145, true, (375787/1000000)⟩⟩, ⟨.polynomial 34, [79, 76, 19], ⟨457, true, (309751/1000000)⟩⟩, ⟨.polynomial 42, [54, 83, 43, 3, 32], ⟨235, true, (204121/1000000)⟩⟩, ⟨.polynomial 43, [0, 85, 89, 4, 61], ⟨234, true, (11831/100000)⟩⟩, ⟨.polynomial 7, [5, 81, 4, 82, 33], ⟨346, true, (188163/1000000)⟩⟩, ⟨.polynomial 8, [94, 83, 11, 85, 64], ⟨56, true, (225433/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (225433/1000000)⟩, ⟨346, true, (188163/1000000)⟩, ⟨234, true, (11831/100000)⟩, ⟨235, true, (204121/1000000)⟩, ⟨457, true, (309751/1000000)⟩, ⟨145, true, (375787/1000000)⟩, ⟨134, true, (551141/1000000)⟩, ⟨345, true, (371463/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨56, true, (225433/1000000)⟩, ⟨346, true, (188163/1000000)⟩, ⟨234, true, (11831/100000)⟩, ⟨457, true, (309751/1000000)⟩, ⟨145, true, (375787/1000000)⟩, ⟨134, true, (551141/1000000)⟩, ⟨345, true, (371463/1000000)⟩, ⟨16, true, (102529/250000)⟩, ⟨59, true, (167517/500000)⟩, ⟨15, true, (188077/500000)⟩, ⟨14, true, (56039/100000)⟩, ⟨45, true, (27459/50000)⟩, ⟨26, true, (150169/1000000)⟩, ⟨126, false, (37897/62500)⟩, ⟨36, true, (181603/500000)⟩, ⟨357, false, (379323/1000000)⟩, ⟨27, true, (53721/500000)⟩, ⟨169, true, (129427/1000000)⟩, ⟨579, true, (69251/500000)⟩, ⟨267, true, (99849/500000)⟩, ⟨136, false, (62027/125000)⟩, ⟨135, false, (317319/500000)⟩, ⟨134, false, (312117/500000)⟩, ⟨13, true, (91931/250000)⟩, ⟨123, true, (88461/500000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (2723045721/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 23, 29, 32, 33, 34, 36, 37, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [58, 3, 57, 6, 37], ⟨357, true, (295871/1000000)⟩⟩, ⟨.polynomial 10, [51, 48, 50, 5, 29], ⟨156, true, (5931/31250)⟩⟩, ⟨.polynomial 11, [51, 5, 1, 49, 30], ⟨567, true, (24897/200000)⟩⟩, ⟨.polynomial 46, [26, 43, 10, 51, 23], ⟨17, true, (145781/1000000)⟩⟩, ⟨.polynomial 47, [27, 43, 60, 52, 36], ⟨139, true, (46253/250000)⟩⟩, ⟨.polynomial 48, [10, 47, 0, 9, 26], ⟨149, true, (38063/200000)⟩⟩, ⟨.polynomial 57, [56, 46, 54, 4, 26], ⟨157, true, (8637/62500)⟩⟩, ⟨.polynomial 35, [46, 68, 59, 16, 60, 64, 40], ⟨127, true, (33331/250000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (33331/250000)⟩, ⟨157, true, (8637/62500)⟩, ⟨149, true, (38063/200000)⟩, ⟨139, true, (46253/250000)⟩, ⟨17, true, (145781/1000000)⟩, ⟨567, true, (24897/200000)⟩, ⟨156, true, (5931/31250)⟩, ⟨357, true, (295871/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 16, [53, 16, 47, 19, 2, 65, 42], ⟨479, true, (208589/1000000)⟩⟩, ⟨.polynomial 58, [49, 17, 48, 9, 26, 66, 43], ⟨679, true, (133923/1000000)⟩⟩, ⟨.polynomial 36, [21, 58, 13, 33, 67, 15, 31], ⟨47, true, (170359/500000)⟩⟩, ⟨.polynomial 59, [14, 25, 68, 12, 0, 60, 48], ⟨367, true, (58583/250000)⟩⟩, ⟨.polynomial 19, [73, 57, 69, 66, 28, 16, 48], ⟨257, true, (8149/50000)⟩⟩, ⟨.polynomial 49, [71, 59, 22, 14, 36, 60, 34], ⟨46, true, (4913/20000)⟩⟩, ⟨.polynomial 50, [73, 12, 24, 63, 37, 61, 36], ⟨56, true, (228923/1000000)⟩⟩, ⟨.polynomial 21, [17, 13, 69, 64, 39, 62, 37], ⟨256, true, (150269/1000000)⟩⟩]
def state23 : List Endpoint := [⟨256, true, (150269/1000000)⟩, ⟨56, true, (228923/1000000)⟩, ⟨46, true, (4913/20000)⟩, ⟨257, true, (8149/50000)⟩, ⟨367, true, (58583/250000)⟩, ⟨47, true, (170359/500000)⟩, ⟨679, true, (133923/1000000)⟩, ⟨479, true, (208589/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 60, [75, 9, 21, 73, 39, 19, 52], ⟨357, true, (297411/1000000)⟩⟩, ⟨.polynomial 51, [79, 56, 27, 69, 77, 8, 47], ⟨79, true, (54813/500000)⟩⟩, ⟨.polynomial 52, [81, 56, 41], ⟨123, true, (188419/1000000)⟩⟩, ⟨.polynomial 38, [77, 76, 34], ⟨37, true, (261231/1000000)⟩⟩, ⟨.polynomial 53, [6, 5, 67], ⟨45, true, (567573/1000000)⟩⟩, ⟨.polynomial 22, [10, 17, 66], ⟨14, true, (579499/1000000)⟩⟩, ⟨.polynomial 23, [79, 18, 15], ⟨15, true, (376973/1000000)⟩⟩, ⟨.polynomial 24, [10, 75, 41], ⟨259, true, (197241/500000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (197241/500000)⟩, ⟨15, true, (376973/1000000)⟩, ⟨14, true, (579499/1000000)⟩, ⟨45, true, (567573/1000000)⟩, ⟨37, true, (261231/1000000)⟩, ⟨123, true, (188419/1000000)⟩, ⟨79, true, (54813/500000)⟩, ⟨357, true, (297411/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 61, [43, 76, 14], ⟨269, true, (426621/1000000)⟩⟩, ⟨.polynomial 25, [26, 74, 72], ⟨345, true, (374163/1000000)⟩⟩, ⟨.polynomial 26, [74, 14, 66], ⟨136, true, (105083/250000)⟩⟩, ⟨.polynomial 27, [74, 73, 25], ⟨145, true, (23487/62500)⟩⟩, ⟨.polynomial 28, [75, 72, 25], ⟨457, true, (62097/200000)⟩⟩, ⟨.polynomial 30, [6], ⟨13, true, (376973/1000000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (39013/62500)⟩⟩, ⟨.polynomial 31, [36], ⟨145, false, (448859/1000000)⟩⟩]
def state25 : List Endpoint := [⟨145, false, (448859/1000000)⟩, ⟨134, false, (39013/62500)⟩, ⟨13, true, (376973/1000000)⟩, ⟨457, true, (62097/200000)⟩, ⟨145, true, (23487/62500)⟩, ⟨136, true, (105083/250000)⟩, ⟨345, true, (374163/1000000)⟩, ⟨269, true, (426621/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [6], ⟨135, false, (625837/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [70, 80, 18, 19, 3, 2, 0], ⟨136, false, (61267/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [68, 27, 30, 91, 93, 8, 39], ⟨347, true, (46299/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [69, 28, 31, 92, 49, 84, 8], ⟨367, true, (58621/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 54, 18, 93, 48, 20, 11], ⟨267, true, (203863/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [50, 77, 0, 29, 13, 79, 78], ⟨579, true, (3481/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [66, 85, 87, 39, 101, 100, 99], ⟨26, true, (30293/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [67, 86, 88, 40, 97, 18], ⟨56, true, (229213/1000000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (229213/1000000)⟩, ⟨26, true, (30293/200000)⟩, ⟨579, true, (3481/25000)⟩, ⟨267, true, (203863/1000000)⟩, ⟨367, true, (58621/250000)⟩, ⟨347, true, (46299/125000)⟩, ⟨136, false, (61267/125000)⟩, ⟨135, false, (625837/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨56, true, (229213/1000000)⟩, ⟨26, true, (30293/200000)⟩, ⟨579, true, (3481/25000)⟩, ⟨267, true, (203863/1000000)⟩, ⟨367, true, (58621/250000)⟩, ⟨347, true, (46299/125000)⟩, ⟨136, false, (61267/125000)⟩, ⟨135, false, (625837/1000000)⟩, ⟨145, false, (448859/1000000)⟩, ⟨134, false, (39013/62500)⟩, ⟨13, true, (376973/1000000)⟩, ⟨457, true, (62097/200000)⟩, ⟨145, true, (23487/62500)⟩, ⟨345, true, (374163/1000000)⟩, ⟨15, true, (376973/1000000)⟩, ⟨14, true, (579499/1000000)⟩, ⟨37, true, (261231/1000000)⟩, ⟨123, true, (188419/1000000)⟩, ⟨79, true, (54813/500000)⟩, ⟨357, true, (297411/1000000)⟩, ⟨46, true, (4913/20000)⟩, ⟨47, true, (170359/500000)⟩, ⟨157, true, (8637/62500)⟩, ⟨149, true, (38063/200000)⟩, ⟨139, true, (46253/250000)⟩, ⟨346, true, (188163/1000000)⟩, ⟨234, true, (11831/100000)⟩, ⟨134, true, (551141/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨125, false, (1001060537/1562500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨17, false, (57897940023/250000000000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23, 26, 29, 33, 34, 35, 41, 42, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [31, 49, 51, 25, 10, 15, 14], ⟨16, true, (209301/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [32, 50, 52, 26, 17, 22, 60], ⟨67, true, (89249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [33, 51, 53, 27, 54, 14], ⟨156, true, (189793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [34, 52, 54, 28, 22, 14], ⟨567, true, (15619/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [35, 53, 55, 29, 28, 27, 48], ⟨169, true, (32979/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 27, 55, 24, 70, 68, 67], ⟨27, true, (21529/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 48, 10, 56, 16, 5], ⟨17, true, (75477/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [13, 49, 11, 57, 16, 36], ⟨347, false, (218943/500000)⟩⟩]
def state27 : List Endpoint := [⟨347, false, (218943/500000)⟩, ⟨17, true, (75477/500000)⟩, ⟨27, true, (21529/200000)⟩, ⟨169, true, (32979/250000)⟩, ⟨567, true, (15619/125000)⟩, ⟨156, true, (189793/1000000)⟩, ⟨67, true, (89249/500000)⟩, ⟨16, true, (209301/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 50, 12, 58, 15, 59], ⟨357, false, (74139/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 51, 13, 59, 61, 6], ⟨157, true, (69953/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [18, 7, 58, 59, 71, 70, 20], ⟨36, true, (366157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 2,1, false⟩, [19, 8, 59, 60, 44, 43], ⟨126, false, (301609/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [20, 9, 60, 61, 25, 39], ⟨346, true, (38343/200000)⟩⟩, ⟨.polynomial 54, [33, 13, 62], ⟨45, true, (567863/1000000)⟩⟩, ⟨.polynomial 55, [35, 7, 61], ⟨14, true, (18271/31250)⟩⟩, ⟨.polynomial 33, [74, 8, 5], ⟨15, true, (19193/50000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (19193/50000)⟩, ⟨14, true, (18271/31250)⟩, ⟨45, true, (567863/1000000)⟩, ⟨346, true, (38343/200000)⟩, ⟨126, false, (301609/500000)⟩, ⟨36, true, (366157/1000000)⟩, ⟨157, true, (69953/500000)⟩, ⟨357, false, (74139/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 56, [75, 34, 18], ⟨59, true, (170933/500000)⟩⟩, ⟨.polynomial 40, [10, 15, 59], ⟨16, true, (105613/250000)⟩⟩, ⟨.polynomial 0, [5, 69, 67], ⟨345, true, (75543/200000)⟩⟩, ⟨.polynomial 1, [24, 69, 66], ⟨134, true, (69549/125000)⟩⟩, ⟨.polynomial 3, [69, 68, 17], ⟨145, true, (375793/1000000)⟩⟩, ⟨.polynomial 34, [70, 67, 17], ⟨457, true, (38869/125000)⟩⟩, ⟨.polynomial 42, [48, 74, 39, 3, 31], ⟨235, true, (43559/200000)⟩⟩, ⟨.polynomial 43, [0, 76, 80, 4, 53], ⟨234, true, (61203/500000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (61203/500000)⟩, ⟨235, true, (43559/200000)⟩, ⟨457, true, (38869/125000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨134, true, (69549/125000)⟩, ⟨345, true, (75543/200000)⟩, ⟨16, true, (105613/250000)⟩, ⟨59, true, (170933/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 7, [5, 72, 4, 73, 32], ⟨346, true, (193539/1000000)⟩⟩, ⟨.polynomial 8, [85, 74, 11, 76, 56], ⟨56, true, (229273/1000000)⟩⟩, ⟨.polynomial 9, [86, 4, 85, 7, 66], ⟨357, true, (297667/1000000)⟩⟩, ⟨.polynomial 11, [78, 5, 0, 76, 58], ⟨567, true, (125101/1000000)⟩⟩, ⟨.polynomial 46, [38, 70, 10, 78, 34], ⟨17, true, (30337/200000)⟩⟩, ⟨.polynomial 47, [39, 70, 87, 79, 64], ⟨139, true, (94363/500000)⟩⟩, ⟨.polynomial 48, [10, 74, 0, 9, 37], ⟨149, true, (196003/1000000)⟩⟩, ⟨.polynomial 62, [72, 95, 85, 16, 86, 52, 69], ⟨127, true, (8477/62500)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (8477/62500)⟩, ⟨149, true, (196003/1000000)⟩, ⟨139, true, (94363/500000)⟩, ⟨17, true, (30337/200000)⟩, ⟨567, true, (125101/1000000)⟩, ⟨357, true, (297667/1000000)⟩, ⟨56, true, (229273/1000000)⟩, ⟨346, true, (193539/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨127, true, (8477/62500)⟩, ⟨149, true, (196003/1000000)⟩, ⟨17, true, (30337/200000)⟩, ⟨567, true, (125101/1000000)⟩, ⟨56, true, (229273/1000000)⟩, ⟨346, true, (193539/1000000)⟩, ⟨234, true, (61203/500000)⟩, ⟨457, true, (38869/125000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨134, true, (69549/125000)⟩, ⟨59, true, (170933/500000)⟩, ⟨15, true, (19193/50000)⟩, ⟨14, true, (18271/31250)⟩, ⟨45, true, (567863/1000000)⟩, ⟨126, false, (301609/500000)⟩, ⟨36, true, (366157/1000000)⟩, ⟨157, true, (69953/500000)⟩, ⟨357, false, (74139/200000)⟩, ⟨347, false, (218943/500000)⟩, ⟨27, true, (21529/200000)⟩, ⟨169, true, (32979/250000)⟩, ⟨156, true, (189793/1000000)⟩, ⟨26, true, (30293/200000)⟩, ⟨579, true, (3481/25000)⟩, ⟨267, true, (203863/1000000)⟩, ⟨135, false, (625837/1000000)⟩, ⟨134, false, (39013/62500)⟩, ⟨13, true, (376973/1000000)⟩, ⟨123, true, (188419/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨59, false, (9580503393/20000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨124, true, (11805491651/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95777299071/500000000000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 33, 34, 35, 39, 41, 42, 49, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [46, 10, 40, 13, 1, 58, 36], ⟨479, true, (214647/1000000)⟩⟩, ⟨.polynomial 58, [42, 11, 41, 5, 21, 59, 37], ⟨679, true, (68239/500000)⟩⟩, ⟨.polynomial 36, [15, 51, 9, 29, 60, 11, 27], ⟨47, true, (354367/1000000)⟩⟩, ⟨.polynomial 59, [10, 18, 61, 8, 0, 53, 42], ⟨367, true, (119429/500000)⟩⟩, ⟨.polynomial 19, [66, 50, 62, 59, 23, 12, 42], ⟨257, true, (163091/1000000)⟩⟩, ⟨.polynomial 63, [22, 43, 64, 51, 63, 14, 13], ⟨37, false, (82249/200000)⟩⟩, ⟨.polynomial 49, [65, 53, 17, 11, 33, 54, 31], ⟨46, true, (256093/1000000)⟩⟩, ⟨.polynomial 50, [67, 28, 19, 57, 34, 55, 33], ⟨56, true, (29241/125000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (29241/125000)⟩, ⟨46, true, (256093/1000000)⟩, ⟨37, false, (82249/200000)⟩, ⟨257, true, (163091/1000000)⟩, ⟨367, true, (119429/500000)⟩, ⟨47, true, (354367/1000000)⟩, ⟨679, true, (68239/500000)⟩, ⟨479, true, (214647/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [14, 29, 63, 58, 36, 56, 34], ⟨256, true, (76617/500000)⟩⟩, ⟨.polynomial 60, [69, 25, 18, 67, 36, 16, 47], ⟨357, true, (303633/1000000)⟩⟩, ⟨.polynomial 51, [73, 50, 22, 63, 71, 9, 43], ⟨79, true, (56569/500000)⟩⟩, ⟨.polynomial 64, [5, 8, 29], ⟨34, false, (123691/250000)⟩⟩, ⟨.polynomial 38, [71, 70, 29], ⟨37, true, (269859/1000000)⟩⟩, ⟨.polynomial 53, [6, 5, 61], ⟨45, true, (583021/1000000)⟩⟩, ⟨.polynomial 22, [11, 16, 60], ⟨14, true, (149763/250000)⟩⟩, ⟨.polynomial 23, [73, 17, 31], ⟨15, true, (384591/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (384591/1000000)⟩, ⟨14, true, (149763/250000)⟩, ⟨45, true, (583021/1000000)⟩, ⟨37, true, (269859/1000000)⟩, ⟨34, false, (123691/250000)⟩, ⟨79, true, (56569/500000)⟩, ⟨357, true, (303633/1000000)⟩, ⟨256, true, (76617/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [11, 69, 39], ⟨259, true, (395331/1000000)⟩⟩, ⟨.polynomial 61, [41, 70, 15], ⟨269, true, (433341/1000000)⟩⟩, ⟨.polynomial 25, [23, 68, 66], ⟨345, true, (379539/1000000)⟩⟩, ⟨.polynomial 28, [67, 64, 22], ⟨457, true, (311101/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (384591/1000000)⟩⟩, ⟨.polynomial 31, [29], ⟨134, false, (624207/1000000)⟩⟩, ⟨.polynomial 31, [31], ⟨145, false, (55451/125000)⟩⟩, ⟨.polynomial 32, [4], ⟨135, false, (620461/1000000)⟩⟩]
def state33 : List Endpoint := [⟨135, false, (620461/1000000)⟩, ⟨145, false, (55451/125000)⟩, ⟨134, false, (624207/1000000)⟩, ⟨13, true, (384591/1000000)⟩, ⟨457, true, (311101/1000000)⟩, ⟨345, true, (379539/1000000)⟩, ⟨269, true, (433341/1000000)⟩, ⟨259, true, (395331/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [63, 72, 16, 17, 3, 2, 0], ⟨136, false, (486849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 41, 27, 83, 85, 6, 34], ⟨347, true, (374051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 49, 15, 84, 48, 17, 8], ⟨267, true, (206607/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [41, 68, 0, 27, 10, 70, 69], ⟨579, true, (139611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 76, 78, 33, 7, 13, 12], ⟨16, true, (428673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [61, 77, 79, 34, 16, 26, 87], ⟨67, true, (183077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [62, 78, 80, 35, 20, 10], ⟨567, true, (63179/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 72, 27, 80, 10, 2], ⟨17, true, (155353/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (155353/1000000)⟩, ⟨567, true, (63179/500000)⟩, ⟨67, true, (183077/1000000)⟩, ⟨16, true, (428673/1000000)⟩, ⟨579, true, (139611/1000000)⟩, ⟨267, true, (206607/1000000)⟩, ⟨347, true, (374051/1000000)⟩, ⟨136, false, (486849/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨17, true, (155353/1000000)⟩, ⟨567, true, (63179/500000)⟩, ⟨67, true, (183077/1000000)⟩, ⟨579, true, (139611/1000000)⟩, ⟨347, true, (374051/1000000)⟩, ⟨136, false, (486849/1000000)⟩, ⟨135, false, (620461/1000000)⟩, ⟨145, false, (55451/125000)⟩, ⟨134, false, (624207/1000000)⟩, ⟨13, true, (384591/1000000)⟩, ⟨345, true, (379539/1000000)⟩, ⟨45, true, (583021/1000000)⟩, ⟨34, false, (123691/250000)⟩, ⟨79, true, (56569/500000)⟩, ⟨357, true, (303633/1000000)⟩, ⟨367, true, (119429/500000)⟩, ⟨47, true, (354367/1000000)⟩, ⟨234, true, (61203/500000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨134, true, (69549/125000)⟩, ⟨156, true, (189793/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 18, 20, 21, 22, 28, 29, 38, 40, 41, 53, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [5, 32, 15, 40, 8, 22], ⟨347, false, (109157/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [6, 33, 16, 41, 7, 42], ⟨357, false, (7313/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 34, 17, 42, 44, 22], ⟨157, true, (140851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [10, 23, 41, 42, 53, 52, 12], ⟨36, true, (368559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [11, 24, 42, 43, 33, 31], ⟨16, false, (62921/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [12, 25, 43, 44, 15, 24], ⟨346, true, (49053/250000)⟩⟩, ⟨.polynomial 55, [22, 6, 43], ⟨14, true, (3767/6250)⟩⟩, ⟨.polynomial 33, [55, 7, 4], ⟨15, true, (97301/250000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (97301/250000)⟩, ⟨14, true, (3767/6250)⟩, ⟨346, true, (49053/250000)⟩, ⟨16, false, (62921/125000)⟩, ⟨36, true, (368559/1000000)⟩, ⟨157, true, (140851/1000000)⟩, ⟨357, false, (7313/20000)⟩, ⟨347, false, (109157/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [56, 21, 11], ⟨59, true, (345749/1000000)⟩⟩, ⟨.polynomial 40, [9, 11, 41], ⟨16, true, (43143/100000)⟩⟩, ⟨.polynomial 40, [5, 12, 42], ⟨17, false, (227291/1000000)⟩⟩, ⟨.polynomial 0, [5, 52, 50], ⟨345, true, (95553/250000)⟩⟩, ⟨.polynomial 1, [16, 52, 49], ⟨134, true, (560051/1000000)⟩⟩, ⟨.polynomial 34, [52, 49, 14], ⟨457, true, (156179/500000)⟩⟩, ⟨.polynomial 41, [67, 1, 23, 31, 26], ⟨123, true, (10021/50000)⟩⟩, ⟨.polynomial 42, [32, 57, 0, 3, 23], ⟨235, true, (115047/500000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (115047/500000)⟩, ⟨123, true, (10021/50000)⟩, ⟨457, true, (156179/500000)⟩, ⟨134, true, (560051/1000000)⟩, ⟨345, true, (95553/250000)⟩, ⟨17, false, (227291/1000000)⟩, ⟨16, true, (43143/100000)⟩, ⟨59, true, (345749/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [0, 59, 62, 4, 39], ⟨234, true, (125859/1000000)⟩⟩, ⟨.polynomial 7, [5, 55, 4, 56, 24], ⟨346, true, (9877/50000)⟩⟩, ⟨.polynomial 11, [59, 4, 32, 57, 42], ⟨567, true, (15827/125000)⟩⟩, ⟨.polynomial 46, [28, 51, 9, 59, 24], ⟨17, true, (155879/1000000)⟩⟩, ⟨.polynomial 47, [29, 51, 67, 60, 9], ⟨139, true, (97707/500000)⟩⟩, ⟨.polynomial 48, [8, 55, 0, 39, 27], ⟨149, true, (202301/1000000)⟩⟩, ⟨.polynomial 16, [59, 13, 53, 33, 0, 70, 49], ⟨479, true, (43913/200000)⟩⟩, ⟨.polynomial 36, [34, 63, 9, 32, 71, 10, 29], ⟨47, true, (364947/1000000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (364947/1000000)⟩, ⟨479, true, (43913/200000)⟩, ⟨149, true, (202301/1000000)⟩, ⟨139, true, (97707/500000)⟩, ⟨17, true, (155879/1000000)⟩, ⟨567, true, (15827/125000)⟩, ⟨346, true, (9877/50000)⟩, ⟨234, true, (125859/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [10, 20, 72, 6, 0, 65, 54], ⟨367, true, (242657/1000000)⟩⟩, ⟨.polynomial 63, [23, 54, 74, 62, 73, 12, 43], ⟨37, false, (6266/15625)⟩⟩, ⟨.polynomial 49, [75, 64, 18, 8, 35, 65, 32], ⟨46, true, (263631/1000000)⟩⟩, ⟨.polynomial 50, [77, 47, 20, 68, 36, 66, 35], ⟨56, true, (237753/1000000)⟩⟩, ⟨.polynomial 60, [78, 25, 15, 76, 37, 14, 57], ⟨357, true, (308723/1000000)⟩⟩, ⟨.polynomial 51, [81, 60, 22, 73, 80, 6, 54], ⟨79, true, (115797/1000000)⟩⟩, ⟨.polynomial 64, [4, 6, 29], ⟨34, false, (94541/200000)⟩⟩, ⟨.polynomial 38, [80, 79, 29], ⟨37, true, (34363/125000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (34363/125000)⟩, ⟨34, false, (94541/200000)⟩, ⟨79, true, (115797/1000000)⟩, ⟨357, true, (308723/1000000)⟩, ⟨56, true, (237753/1000000)⟩, ⟨46, true, (263631/1000000)⟩, ⟨37, false, (6266/15625)⟩, ⟨367, true, (242657/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨37, true, (34363/125000)⟩, ⟨34, false, (94541/200000)⟩, ⟨79, true, (115797/1000000)⟩, ⟨357, true, (308723/1000000)⟩, ⟨56, true, (237753/1000000)⟩, ⟨46, true, (263631/1000000)⟩, ⟨367, true, (242657/1000000)⟩, ⟨47, true, (364947/1000000)⟩, ⟨17, true, (155879/1000000)⟩, ⟨567, true, (15827/125000)⟩, ⟨346, true, (9877/50000)⟩, ⟨234, true, (125859/1000000)⟩, ⟨134, true, (560051/1000000)⟩, ⟨16, false, (62921/125000)⟩, ⟨157, true, (140851/1000000)⟩, ⟨67, true, (183077/1000000)⟩, ⟨579, true, (139611/1000000)⟩, ⟨134, false, (624207/1000000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨156, true, (189793/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 15, 19, 27, 29, 34, 35, 40, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [5, 4, 38], ⟨45, true, (37149/62500)⟩⟩, ⟨.polynomial 22, [8, 9, 37], ⟨14, true, (306913/500000)⟩⟩, ⟨.polynomial 23, [49, 10, 16], ⟨15, true, (38973/100000)⟩⟩, ⟨.polynomial 65, [50, 5, 19], ⟨59, true, (43551/125000)⟩⟩, ⟨.polynomial 25, [14, 44, 42], ⟨345, true, (19177/50000)⟩⟩, ⟨.polynomial 28, [43, 40, 14], ⟨457, true, (39077/125000)⟩⟩, ⟨.polynomial 30, [3], ⟨13, true, (38973/100000)⟩⟩, ⟨.polynomial 31, [19], ⟨145, false, (439949/1000000)⟩⟩]
def state39 : List Endpoint := [⟨145, false, (439949/1000000)⟩, ⟨13, true, (38973/100000)⟩, ⟨457, true, (39077/125000)⟩, ⟨345, true, (19177/50000)⟩, ⟨59, true, (43551/125000)⟩, ⟨15, true, (38973/100000)⟩, ⟨14, true, (306913/500000)⟩, ⟨45, true, (37149/62500)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [3], ⟨135, false, (30823/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [38, 47, 13, 14, 2, 26, 0], ⟨136, false, (242293/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 24, 18, 57, 59, 5, 22], ⟨347, true, (15071/40000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [24, 42, 26, 19, 7, 44, 43], ⟨579, true, (35047/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [35, 50, 52, 22, 5, 10, 9], ⟨16, true, (27237/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [36, 51, 53, 23, 13, 20, 60], ⟨67, true, (11643/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [37, 52, 54, 24, 17, 8], ⟨567, true, (25543/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,3, false⟩, [32, 51, 54, 4, 64, 8], ⟨37, true, (17479/62500)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (17479/62500)⟩, ⟨567, true, (25543/200000)⟩, ⟨67, true, (11643/62500)⟩, ⟨16, true, (27237/62500)⟩, ⟨579, true, (35047/250000)⟩, ⟨347, true, (15071/40000)⟩, ⟨136, false, (242293/500000)⟩, ⟨135, false, (30823/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [6, 47, 22, 55, 65, 44, 36], ⟨47, false, (87307/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 48, 23, 56, 10, 4], ⟨17, true, (158431/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [8, 49, 24, 57, 35, 39], ⟨347, false, (54469/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [9, 50, 25, 58, 10, 59], ⟨357, false, (72399/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 51, 26, 59, 61, 39], ⟨157, true, (35377/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [13, 40, 58, 59, 70, 69, 14], ⟨36, true, (370231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [14, 41, 59, 60, 50, 48], ⟨16, false, (62723/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [15, 42, 60, 61, 18, 35], ⟨346, true, (199463/1000000)⟩⟩]
def state41 : List Endpoint := [⟨346, true, (199463/1000000)⟩, ⟨16, false, (62723/125000)⟩, ⟨36, true, (370231/1000000)⟩, ⟨157, true, (35377/250000)⟩, ⟨357, false, (72399/200000)⟩, ⟨347, false, (54469/125000)⟩, ⟨17, true, (158431/1000000)⟩, ⟨47, false, (87307/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [31, 6, 60], ⟨14, true, (308189/500000)⟩⟩, ⟨.polynomial 33, [72, 7, 4], ⟨15, true, (392939/1000000)⟩⟩, ⟨.polynomial 56, [73, 28, 14], ⟨59, true, (69797/200000)⟩⟩, ⟨.polynomial 40, [9, 13, 58], ⟨16, true, (437719/1000000)⟩⟩, ⟨.polynomial 40, [5, 14, 59], ⟨17, false, (6953/31250)⟩⟩, ⟨.polynomial 0, [5, 69, 67], ⟨345, true, (385463/1000000)⟩⟩, ⟨.polynomial 1, [19, 69, 66], ⟨134, true, (22511/40000)⟩⟩, ⟨.polynomial 34, [69, 66, 16], ⟨457, true, (62743/200000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (62743/200000)⟩, ⟨134, true, (22511/40000)⟩, ⟨345, true, (385463/1000000)⟩, ⟨17, false, (6953/31250)⟩, ⟨16, true, (437719/1000000)⟩, ⟨59, true, (69797/200000)⟩, ⟨15, true, (392939/1000000)⟩, ⟨14, true, (308189/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 41, [84, 1, 25, 43, 33], ⟨123, true, (214487/1000000)⟩⟩, ⟨.polynomial 42, [44, 74, 0, 3, 50], ⟨235, true, (121427/500000)⟩⟩, ⟨.polynomial 43, [0, 76, 79, 4, 56], ⟨234, true, (2583/20000)⟩⟩, ⟨.polynomial 7, [5, 72, 4, 73, 27], ⟨346, true, (100223/500000)⟩⟩, ⟨.polynomial 11, [76, 4, 39, 74, 59], ⟨567, true, (127941/1000000)⟩⟩, ⟨.polynomial 46, [30, 68, 9, 76, 27], ⟨17, true, (158801/1000000)⟩⟩, ⟨.polynomial 47, [31, 68, 84, 77, 9], ⟨139, true, (201773/1000000)⟩⟩, ⟨.polynomial 48, [8, 72, 0, 57, 30], ⟨149, true, (207901/1000000)⟩⟩]
def state43 : List Endpoint := [⟨149, true, (207901/1000000)⟩, ⟨139, true, (201773/1000000)⟩, ⟨17, true, (158801/1000000)⟩, ⟨567, true, (127941/1000000)⟩, ⟨346, true, (100223/500000)⟩, ⟨234, true, (2583/20000)⟩, ⟨235, true, (121427/500000)⟩, ⟨123, true, (214487/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨149, true, (207901/1000000)⟩, ⟨17, true, (158801/1000000)⟩, ⟨567, true, (127941/1000000)⟩, ⟨346, true, (100223/500000)⟩, ⟨234, true, (2583/20000)⟩, ⟨457, true, (62743/200000)⟩, ⟨134, true, (22511/40000)⟩, ⟨59, true, (69797/200000)⟩, ⟨15, true, (392939/1000000)⟩, ⟨14, true, (308189/500000)⟩, ⟨16, false, (62723/125000)⟩, ⟨36, true, (370231/1000000)⟩, ⟨157, true, (35377/250000)⟩, ⟨357, false, (72399/200000)⟩, ⟨347, false, (54469/125000)⟩, ⟨47, false, (87307/200000)⟩, ⟨37, true, (17479/62500)⟩, ⟨67, true, (11643/62500)⟩, ⟨579, true, (35047/250000)⟩, ⟨347, true, (15071/40000)⟩, ⟨135, false, (30823/50000)⟩, ⟨13, true, (38973/100000)⟩, ⟨45, true, (37149/62500)⟩, ⟨134, false, (624207/1000000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨156, true, (189793/1000000)⟩, ⟨46, false, (345057/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 2, 3, 4, 5, 8, 9, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 31, 33, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 66, [15, 13, 53, 19, 5], ⟨37, false, (392023/1000000)⟩⟩, ⟨.polynomial 16, [43, 8, 37, 23, 1, 54, 33], ⟨479, true, (223487/1000000)⟩⟩, ⟨.polynomial 36, [24, 47, 7, 23, 55, 8, 22], ⟨47, true, (372903/1000000)⟩⟩, ⟨.polynomial 59, [8, 14, 56, 6, 0, 49, 38], ⟨367, true, (122803/500000)⟩⟩, ⟨.polynomial 49, [58, 47, 12, 7, 25, 48, 24], ⟨46, true, (134583/500000)⟩⟩, ⟨.polynomial 50, [60, 30, 14, 51, 26, 49, 28], ⟨56, true, (240553/1000000)⟩⟩, ⟨.polynomial 60, [61, 18, 12, 59, 27, 11, 40], ⟨357, true, (156223/500000)⟩⟩, ⟨.polynomial 51, [64, 43, 16, 56, 63, 5, 37], ⟨79, true, (14729/125000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (14729/125000)⟩, ⟨357, true, (156223/500000)⟩, ⟨56, true, (240553/1000000)⟩, ⟨46, true, (134583/500000)⟩, ⟨367, true, (122803/500000)⟩, ⟨47, true, (372903/1000000)⟩, ⟨479, true, (223487/1000000)⟩, ⟨37, false, (392023/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [7, 5, 22], ⟨34, false, (56859/125000)⟩⟩, ⟨.polynomial 53, [4, 3, 53], ⟨45, true, (602719/1000000)⟩⟩, ⟨.polynomial 22, [7, 11, 52], ⟨14, true, (9761/15625)⟩⟩, ⟨.polynomial 23, [64, 12, 23], ⟨15, true, (393309/1000000)⟩⟩, ⟨.polynomial 65, [65, 4, 30], ⟨59, true, (17551/50000)⟩⟩, ⟨.polynomial 25, [16, 59, 57], ⟨345, true, (193223/500000)⟩⟩, ⟨.polynomial 28, [58, 55, 16], ⟨457, true, (313941/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨13, true, (393309/1000000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (393309/1000000)⟩, ⟨457, true, (313941/1000000)⟩, ⟨345, true, (193223/500000)⟩, ⟨59, true, (17551/50000)⟩, ⟨15, true, (393309/1000000)⟩, ⟨14, true, (9761/15625)⟩, ⟨45, true, (602719/1000000)⟩, ⟨34, false, (56859/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [22], ⟨145, false, (17489/40000)⟩⟩, ⟨.polynomial 32, [3], ⟨135, false, (306777/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [53, 62, 12, 13, 2, 41, 0], ⟨136, false, (120727/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [51, 31, 20, 72, 74, 5, 25], ⟨347, true, (94697/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [30, 57, 37, 21, 7, 59, 58], ⟨579, true, (140821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [50, 65, 67, 24, 5, 10, 9], ⟨16, true, (55109/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [51, 66, 68, 25, 38, 19, 75], ⟨67, true, (94451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [52, 67, 69, 26, 16, 8], ⟨567, true, (128753/1000000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (128753/1000000)⟩, ⟨67, true, (94451/500000)⟩, ⟨16, true, (55109/125000)⟩, ⟨579, true, (140821/1000000)⟩, ⟨347, true, (94697/250000)⟩, ⟨136, false, (120727/250000)⟩, ⟨135, false, (306777/500000)⟩, ⟨145, false, (17489/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [5, 61, 20, 69, 79, 58, 50], ⟨47, false, (435641/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 62, 21, 70, 9, 3], ⟨17, true, (160649/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [7, 63, 22, 71, 49, 53], ⟨347, false, (435097/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [8, 64, 23, 72, 9, 73], ⟨357, false, (89831/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 65, 24, 73, 75, 53], ⟨157, true, (71/500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [12, 54, 72, 73, 84, 83, 13], ⟨36, true, (371441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [13, 55, 73, 74, 64, 62], ⟨16, false, (500587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [14, 56, 74, 75, 17, 37], ⟨346, true, (12619/62500)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (12619/62500)⟩, ⟨16, false, (500587/1000000)⟩, ⟨36, true, (371441/1000000)⟩, ⟨157, true, (71/500)⟩, ⟨357, false, (89831/250000)⟩, ⟨347, false, (435097/1000000)⟩, ⟨17, true, (160649/1000000)⟩, ⟨47, false, (435641/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨346, true, (12619/62500)⟩, ⟨16, false, (500587/1000000)⟩, ⟨36, true, (371441/1000000)⟩, ⟨157, true, (71/500)⟩, ⟨357, false, (89831/250000)⟩, ⟨347, false, (435097/1000000)⟩, ⟨17, true, (160649/1000000)⟩, ⟨47, false, (435641/1000000)⟩, ⟨567, true, (128753/1000000)⟩, ⟨67, true, (94451/500000)⟩, ⟨579, true, (140821/1000000)⟩, ⟨347, true, (94697/250000)⟩, ⟨136, false, (120727/250000)⟩, ⟨135, false, (306777/500000)⟩, ⟨145, false, (17489/40000)⟩, ⟨13, true, (393309/1000000)⟩, ⟨45, true, (602719/1000000)⟩, ⟨34, false, (56859/125000)⟩, ⟨79, true, (14729/125000)⟩, ⟨357, true, (156223/500000)⟩, ⟨47, true, (372903/1000000)⟩, ⟨234, true, (2583/20000)⟩, ⟨134, false, (624207/1000000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨156, true, (189793/1000000)⟩, ⟨346, false, (133223/500000)⟩, ⟨358, false, (226223/500000)⟩, ⟨345, false, (226223/500000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (273777/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 29, 36, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [20, 6, 39], ⟨14, true, (78319/125000)⟩⟩, ⟨.polynomial 33, [51, 7, 4], ⟨15, true, (395649/1000000)⟩⟩, ⟨.polynomial 56, [52, 20, 12], ⟨59, true, (351653/1000000)⟩⟩, ⟨.polynomial 40, [9, 12, 38], ⟨16, true, (442551/1000000)⟩⟩, ⟨.polynomial 40, [5, 13, 39], ⟨17, false, (43737/200000)⟩⟩, ⟨.polynomial 0, [5, 48, 46], ⟨345, true, (6061/15625)⟩⟩, ⟨.polynomial 1, [17, 48, 45], ⟨134, true, (141197/250000)⟩⟩, ⟨.polynomial 34, [48, 45, 15], ⟨457, true, (314753/1000000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (314753/1000000)⟩, ⟨134, true, (141197/250000)⟩, ⟨345, true, (6061/15625)⟩, ⟨17, false, (43737/200000)⟩, ⟨16, true, (442551/1000000)⟩, ⟨59, true, (351653/1000000)⟩, ⟨15, true, (395649/1000000)⟩, ⟨14, true, (78319/125000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [63, 1, 23, 29, 25], ⟨123, true, (227143/1000000)⟩⟩, ⟨.polynomial 42, [30, 53, 0, 3, 31], ⟨235, true, (63611/250000)⟩⟩, ⟨.polynomial 43, [0, 55, 58, 4, 36], ⟨234, true, (66017/500000)⟩⟩, ⟨.polynomial 7, [5, 51, 4, 52, 25], ⟨346, true, (101321/500000)⟩⟩, ⟨.polynomial 67, [5, 49, 57, 52, 37], ⟨148, true, (229593/1000000)⟩⟩, ⟨.polynomial 11, [56, 5, 32, 54, 40], ⟨567, true, (3223/25000)⟩⟩, ⟨.polynomial 68, [43, 36, 29, 1, 13], ⟨138, false, (273569/500000)⟩⟩, ⟨.polynomial 46, [30, 50, 11, 57, 27], ⟨17, true, (40243/250000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (40243/250000)⟩, ⟨138, false, (273569/500000)⟩, ⟨567, true, (3223/25000)⟩, ⟨148, true, (229593/1000000)⟩, ⟨346, true, (101321/500000)⟩, ⟨234, true, (66017/500000)⟩, ⟨235, true, (63611/250000)⟩, ⟨123, true, (227143/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [31, 50, 65, 58, 11], ⟨139, true, (51703/250000)⟩⟩, ⟨.polynomial 48, [10, 53, 0, 40, 30], ⟨149, true, (212277/1000000)⟩⟩, ⟨.polynomial 66, [25, 22, 68, 29, 10], ⟨37, false, (385411/1000000)⟩⟩, ⟨.polynomial 16, [58, 16, 53, 35, 1, 69, 49], ⟨479, true, (28309/125000)⟩⟩, ⟨.polynomial 36, [36, 62, 12, 35, 70, 13, 33], ⟨47, true, (378733/1000000)⟩⟩, ⟨.polynomial 59, [13, 23, 71, 9, 0, 64, 54], ⟨367, true, (247797/1000000)⟩⟩, ⟨.polynomial 49, [73, 62, 20, 10, 37, 63, 35], ⟨46, true, (54657/200000)⟩⟩, ⟨.polynomial 50, [75, 47, 22, 66, 38, 64, 45], ⟨56, true, (121301/500000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (121301/500000)⟩, ⟨46, true, (54657/200000)⟩, ⟨367, true, (247797/1000000)⟩, ⟨47, true, (378733/1000000)⟩, ⟨479, true, (28309/125000)⟩, ⟨37, false, (385411/1000000)⟩, ⟨149, true, (212277/1000000)⟩, ⟨139, true, (51703/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [76, 27, 17, 74, 39, 16, 56], ⟨357, true, (315133/1000000)⟩⟩, ⟨.polynomial 51, [79, 59, 24, 71, 78, 5, 53], ⟨79, true, (23871/200000)⟩⟩, ⟨.polynomial 64, [7, 5, 31], ⟨34, false, (17671/40000)⟩⟩, ⟨.polynomial 53, [4, 3, 68], ⟨45, true, (608887/1000000)⟩⟩, ⟨.polynomial 69, [0, 59, 25], ⟨459, true, (5543/40000)⟩⟩, ⟨.polynomial 22, [8, 13, 68], ⟨14, true, (126541/200000)⟩⟩, ⟨.polynomial 23, [80, 14, 33], ⟨15, true, (98993/250000)⟩⟩, ⟨.polynomial 65, [81, 5, 41], ⟨59, true, (44147/125000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (44147/125000)⟩, ⟨15, true, (98993/250000)⟩, ⟨14, true, (126541/200000)⟩, ⟨459, true, (5543/40000)⟩, ⟨45, true, (608887/1000000)⟩, ⟨34, false, (17671/40000)⟩, ⟨79, true, (23871/200000)⟩, ⟨357, true, (315133/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨59, true, (44147/125000)⟩, ⟨15, true, (98993/250000)⟩, ⟨14, true, (126541/200000)⟩, ⟨459, true, (5543/40000)⟩, ⟨45, true, (608887/1000000)⟩, ⟨34, false, (17671/40000)⟩, ⟨79, true, (23871/200000)⟩, ⟨357, true, (315133/1000000)⟩, ⟨56, true, (121301/500000)⟩, ⟨46, true, (54657/200000)⟩, ⟨367, true, (247797/1000000)⟩, ⟨47, true, (378733/1000000)⟩, ⟨17, true, (40243/250000)⟩, ⟨138, false, (273569/500000)⟩, ⟨567, true, (3223/25000)⟩, ⟨346, true, (101321/500000)⟩, ⟨234, true, (66017/500000)⟩, ⟨134, true, (141197/250000)⟩, ⟨16, false, (500587/1000000)⟩, ⟨157, true, (71/500)⟩, ⟨67, true, (94451/500000)⟩, ⟨134, false, (624207/1000000)⟩, ⟨145, true, (375793/1000000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 20, 21, 25, 33, 35, 41, 54, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [15, 38, 36], ⟨345, true, (194321/500000)⟩⟩, ⟨.polynomial 70, [8, 38, 20], ⟨135, true, (550133/1000000)⟩⟩, ⟨.polynomial 28, [38, 35, 16], ⟨457, true, (7873/25000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (98993/250000)⟩⟩, ⟨.polynomial 31, [21], ⟨145, false, (108803/250000)⟩⟩, ⟨.polynomial 32, [4], ⟨135, false, (305679/500000)⟩⟩, ⟨.polynomial 32, [4], ⟨345, false, (449867/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [35, 43, 15, 16, 3, 28, 1], ⟨136, false, (30101/62500)⟩⟩]
def state52 : List Endpoint := [⟨136, false, (30101/62500)⟩, ⟨345, false, (449867/1000000)⟩, ⟨135, false, (305679/500000)⟩, ⟨145, false, (108803/250000)⟩, ⟨13, true, (98993/250000)⟩, ⟨457, true, (7873/25000)⟩, ⟨135, true, (550133/1000000)⟩, ⟨345, true, (194321/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,9, false⟩, [36, 44, 16, 17, 8, 11], ⟨569, true, (24081/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,3, false⟩, [36, 43, 21, 20, 55, 5], ⟨37, true, (142653/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [35, 29, 22, 54, 56, 9, 27], ⟨347, true, (380317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [29, 41, 31, 23, 11, 42, 2], ⟨579, true, (35601/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,4, true⟩, [5, 48, 50, 27, 58, 40], ⟨46, false, (8577/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [6, 49, 51, 28, 9, 15, 14], ⟨16, true, (444911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [7, 50, 52, 29, 4, 25, 58], ⟨67, true, (191823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,4, true⟩, [8, 51, 53, 30, 8], ⟨346, false, (263867/1000000)⟩⟩]
def state53 : List Endpoint := [⟨346, false, (263867/1000000)⟩, ⟨67, true, (191823/1000000)⟩, ⟨16, true, (444911/1000000)⟩, ⟨46, false, (8577/25000)⟩, ⟨579, true, (35601/250000)⟩, ⟨347, true, (380317/1000000)⟩, ⟨37, true, (142653/500000)⟩, ⟨569, true, (24081/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [9, 52, 54, 31, 14, 38], ⟨156, true, (95707/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [10, 53, 55, 32, 24, 14], ⟨567, true, (130249/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [10, 48, 28, 55, 64, 45, 5], ⟨47, false, (217283/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 49, 29, 56, 15, 5], ⟨17, true, (81187/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [12, 50, 30, 57, 41, 4], ⟨347, false, (108523/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [13, 51, 31, 58, 15, 59], ⟨357, false, (178647/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 52, 32, 59, 20, 5], ⟨157, true, (17899/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [18, 6, 58, 59, 69, 68, 19], ⟨36, true, (372349/1000000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (372349/1000000)⟩, ⟨157, true, (17899/125000)⟩, ⟨357, false, (178647/500000)⟩, ⟨347, false, (108523/250000)⟩, ⟨17, true, (81187/500000)⟩, ⟨47, false, (217283/500000)⟩, ⟨567, true, (130249/1000000)⟩, ⟨156, true, (95707/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [19, 7, 59, 60, 51, 49], ⟨16, false, (499693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [20, 8, 60, 61, 24, 42], ⟨346, true, (203737/1000000)⟩⟩, ⟨.polynomial 55, [37, 6, 60], ⟨14, true, (634107/1000000)⟩⟩, ⟨.polynomial 33, [71, 7, 4], ⟨15, true, (199283/500000)⟩⟩, ⟨.polynomial 56, [72, 34, 16], ⟨59, true, (354759/1000000)⟩⟩, ⟨.polynomial 40, [9, 14, 59], ⟨16, true, (447197/1000000)⟩⟩, ⟨.polynomial 40, [5, 15, 60], ⟨17, false, (21487/100000)⟩⟩, ⟨.polynomial 0, [5, 69, 67], ⟨345, true, (389737/1000000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (389737/1000000)⟩, ⟨17, false, (21487/100000)⟩, ⟨16, true, (447197/1000000)⟩, ⟨59, true, (354759/1000000)⟩, ⟨15, true, (199283/500000)⟩, ⟨14, true, (634107/1000000)⟩, ⟨346, true, (203737/1000000)⟩, ⟨16, false, (499693/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 1, [21, 69, 66], ⟨134, true, (566317/1000000)⟩⟩, ⟨.polynomial 71, [40, 70, 10], ⟨135, true, (22053/40000)⟩⟩, ⟨.polynomial 3, [70, 69, 17], ⟨145, true, (188707/500000)⟩⟩, ⟨.polynomial 34, [71, 68, 17], ⟨457, true, (316249/1000000)⟩⟩, ⟨.polynomial 41, [85, 3, 32, 52, 41], ⟨123, true, (118781/500000)⟩⟩, ⟨.polynomial 5, [0, 76, 79, 4, 50], ⟨234, true, (136639/1000000)⟩⟩, ⟨.polynomial 7, [6, 73, 5, 74, 33], ⟨346, true, (102149/500000)⟩⟩, ⟨.polynomial 67, [6, 71, 78, 74, 23], ⟨148, true, (29047/125000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (29047/125000)⟩, ⟨346, true, (102149/500000)⟩, ⟨234, true, (136639/1000000)⟩, ⟨123, true, (118781/500000)⟩, ⟨457, true, (316249/1000000)⟩, ⟨145, true, (188707/500000)⟩, ⟨135, true, (22053/40000)⟩, ⟨134, true, (566317/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨148, true, (29047/125000)⟩, ⟨346, true, (102149/500000)⟩, ⟨234, true, (136639/1000000)⟩, ⟨457, true, (316249/1000000)⟩, ⟨145, true, (188707/500000)⟩, ⟨135, true, (22053/40000)⟩, ⟨134, true, (566317/1000000)⟩, ⟨17, false, (21487/100000)⟩, ⟨16, true, (447197/1000000)⟩, ⟨59, true, (354759/1000000)⟩, ⟨15, true, (199283/500000)⟩, ⟨14, true, (634107/1000000)⟩, ⟨16, false, (499693/1000000)⟩, ⟨36, true, (372349/1000000)⟩, ⟨357, false, (178647/500000)⟩, ⟨347, false, (108523/250000)⟩, ⟨47, false, (217283/500000)⟩, ⟨67, true, (191823/1000000)⟩, ⟨579, true, (35601/250000)⟩, ⟨347, true, (380317/1000000)⟩, ⟨136, false, (30101/62500)⟩, ⟨345, false, (449867/1000000)⟩, ⟨135, false, (305679/500000)⟩, ⟨13, true, (98993/250000)⟩, ⟨45, true, (608887/1000000)⟩, ⟨357, true, (315133/1000000)⟩, ⟨134, false, (624207/1000000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨18, false, (346929/500000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (7121409427/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 25, 28, 29, 32, 33, 34, 36, 44, 47, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 10, [5, 40, 42, 4, 21], ⟨156, true, (47999/250000)⟩⟩, ⟨.polynomial 11, [43, 4, 26, 41, 22], ⟨567, true, (32631/250000)⟩⟩, ⟨.polynomial 68, [30, 28, 25, 2, 13], ⟨138, false, (537917/1000000)⟩⟩, ⟨.polynomial 46, [26, 37, 11, 44, 23], ⟨17, true, (32563/200000)⟩⟩, ⟨.polynomial 47, [27, 37, 51, 45, 11], ⟨139, true, (52909/250000)⟩⟩, ⟨.polynomial 48, [11, 40, 0, 9, 27], ⟨149, true, (216799/1000000)⟩⟩, ⟨.polynomial 57, [11, 40, 47, 5, 26], ⟨157, true, (28707/200000)⟩⟩, ⟨.polynomial 66, [23, 21, 55, 26, 10], ⟨37, false, (379127/1000000)⟩⟩]
def state57 : List Endpoint := [⟨37, false, (379127/1000000)⟩, ⟨157, true, (28707/200000)⟩, ⟨149, true, (216799/1000000)⟩, ⟨139, true, (52909/250000)⟩, ⟨17, true, (32563/200000)⟩, ⟨138, false, (537917/1000000)⟩, ⟨567, true, (32631/250000)⟩, ⟨156, true, (47999/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 16, [46, 17, 41, 32, 2, 56, 37], ⟨479, true, (4583/20000)⟩⟩, ⟨.polynomial 36, [33, 50, 12, 32, 57, 15, 31], ⟨47, true, (95901/250000)⟩⟩, ⟨.polynomial 59, [13, 23, 58, 11, 0, 52, 42], ⟨367, true, (124949/500000)⟩⟩, ⟨.polynomial 49, [60, 50, 21, 12, 34, 51, 33], ⟨46, true, (138359/500000)⟩⟩, ⟨.polynomial 50, [62, 11, 23, 54, 35, 52, 38], ⟨56, true, (245177/1000000)⟩⟩, ⟨.polynomial 60, [63, 6, 19, 61, 36, 16, 44], ⟨357, true, (15903/50000)⟩⟩, ⟨.polynomial 60, [45, 28, 64, 7, 20, 62, 17], ⟨13, false, (482053/1000000)⟩⟩, ⟨.polynomial 51, [67, 48, 26, 59, 66, 6, 42], ⟨79, true, (6027/50000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (6027/50000)⟩, ⟨13, false, (482053/1000000)⟩, ⟨357, true, (15903/50000)⟩, ⟨56, true, (245177/1000000)⟩, ⟨46, true, (138359/500000)⟩, ⟨367, true, (124949/500000)⟩, ⟨47, true, (95901/250000)⟩, ⟨479, true, (4583/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 64, [8, 6, 31], ⟨34, false, (85923/200000)⟩⟩, ⟨.polynomial 53, [5, 4, 57], ⟨45, true, (122979/200000)⟩⟩, ⟨.polynomial 69, [0, 48, 27], ⟨459, true, (147689/1000000)⟩⟩, ⟨.polynomial 22, [9, 15, 57], ⟨14, true, (639419/1000000)⟩⟩, ⟨.polynomial 23, [68, 16, 13], ⟨15, true, (7987/20000)⟩⟩, ⟨.polynomial 65, [69, 5, 39], ⟨59, true, (44493/125000)⟩⟩, ⟨.polynomial 25, [23, 64, 62], ⟨345, true, (195149/500000)⟩⟩, ⟨.polynomial 70, [9, 64, 16], ⟨135, true, (110919/200000)⟩⟩]
def state59 : List Endpoint := [⟨135, true, (110919/200000)⟩, ⟨345, true, (195149/500000)⟩, ⟨59, true, (44493/125000)⟩, ⟨15, true, (7987/20000)⟩, ⟨14, true, (639419/1000000)⟩, ⟨459, true, (147689/1000000)⟩, ⟨45, true, (122979/200000)⟩, ⟨34, false, (85923/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [64, 63, 23], ⟨145, true, (94499/250000)⟩⟩, ⟨.polynomial 28, [65, 62, 23], ⟨457, true, (79131/250000)⟩⟩, ⟨.polynomial 30, [5], ⟨13, true, (7987/20000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (155501/250000)⟩⟩, ⟨.polynomial 31, [34], ⟨145, false, (433683/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨135, false, (304851/500000)⟩⟩, ⟨.polynomial 32, [6], ⟨345, false, (89081/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [63, 71, 18, 19, 4, 3, 1], ⟨136, false, (47941/100000)⟩⟩]
def state60 : List Endpoint := [⟨136, false, (47941/100000)⟩, ⟨345, false, (89081/200000)⟩, ⟨135, false, (304851/500000)⟩, ⟨145, false, (433683/1000000)⟩, ⟨134, false, (155501/250000)⟩, ⟨13, true, (7987/20000)⟩, ⟨457, true, (79131/250000)⟩, ⟨145, true, (94499/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,9, false⟩, [64, 72, 19, 20, 10, 13], ⟨569, true, (100453/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,3, false⟩, [64, 71, 29, 23, 83, 6], ⟨37, true, (58149/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 27, 30, 82, 84, 11, 40], ⟨347, true, (95381/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [47, 69, 52, 31, 13, 70, 2], ⟨579, true, (72183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,4, true⟩, [5, 76, 78, 37, 86, 68], ⟨46, false, (84901/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [6, 77, 79, 38, 10, 17, 16], ⟨16, true, (112369/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [7, 78, 80, 39, 4, 28, 86], ⟨67, true, (97483/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,4, true⟩, [8, 79, 81, 40, 8], ⟨346, false, (51881/200000)⟩⟩]
def state61 : List Endpoint := [⟨346, false, (51881/200000)⟩, ⟨67, true, (97483/500000)⟩, ⟨16, true, (112369/250000)⟩, ⟨46, false, (84901/250000)⟩, ⟨579, true, (72183/500000)⟩, ⟨347, true, (95381/250000)⟩, ⟨37, true, (58149/200000)⟩, ⟨569, true, (100453/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨346, false, (51881/200000)⟩, ⟨67, true, (97483/500000)⟩, ⟨16, true, (112369/250000)⟩, ⟨46, false, (84901/250000)⟩, ⟨579, true, (72183/500000)⟩, ⟨347, true, (95381/250000)⟩, ⟨136, false, (47941/100000)⟩, ⟨345, false, (89081/200000)⟩, ⟨135, false, (304851/500000)⟩, ⟨145, false, (433683/1000000)⟩, ⟨134, false, (155501/250000)⟩, ⟨13, true, (7987/20000)⟩, ⟨457, true, (79131/250000)⟩, ⟨145, true, (94499/250000)⟩, ⟨135, true, (110919/200000)⟩, ⟨345, true, (195149/500000)⟩, ⟨45, true, (122979/200000)⟩, ⟨34, false, (85923/200000)⟩, ⟨79, true, (6027/50000)⟩, ⟨13, false, (482053/1000000)⟩, ⟨357, true, (15903/50000)⟩, ⟨367, true, (124949/500000)⟩, ⟨47, true, (95901/250000)⟩, ⟨138, false, (537917/1000000)⟩, ⟨148, true, (29047/125000)⟩, ⟨346, true, (102149/500000)⟩, ⟨234, true, (136639/1000000)⟩, ⟨134, true, (566317/1000000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨15, false, (119769951741/250000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 29, 30, 37, 40, 41, 42, 46, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [7, 40, 42, 25, 14, 13], ⟨156, true, (194723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, false⟩, [8, 41, 43, 26, 21, 13], ⟨567, true, (53/400)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [8, 36, 23, 43, 52, 33, 5], ⟨47, false, (432699/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [9, 37, 24, 44, 14, 5], ⟨17, true, (82331/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [10, 38, 25, 45, 12, 46], ⟨357, false, (355111/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 39, 26, 46, 19, 4], ⟨157, true, (145359/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,1, false⟩, [15, 5, 45, 46, 37, 35], ⟨16, false, (7797/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [16, 6, 46, 47, 22, 34], ⟨346, true, (102569/500000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (102569/500000)⟩, ⟨16, false, (7797/15625)⟩, ⟨157, true, (145359/1000000)⟩, ⟨357, false, (355111/1000000)⟩, ⟨17, true, (82331/500000)⟩, ⟨47, false, (432699/1000000)⟩, ⟨567, true, (53/400)⟩, ⟨156, true, (194723/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 55, [30, 4, 46], ⟨14, true, (320633/500000)⟩⟩, ⟨.polynomial 33, [57, 5, 3], ⟨15, true, (403021/1000000)⟩⟩, ⟨.polynomial 56, [58, 28, 14], ⟨59, true, (178953/500000)⟩⟩, ⟨.polynomial 40, [7, 12, 45], ⟨16, true, (113157/250000)⟩⟩, ⟨.polynomial 40, [5, 13, 46], ⟨17, false, (105521/500000)⟩⟩, ⟨.polynomial 0, [5, 55, 53], ⟨345, true, (195569/500000)⟩⟩, ⟨.polynomial 1, [19, 55, 52], ⟨134, true, (141881/250000)⟩⟩, ⟨.polynomial 71, [35, 56, 9], ⟨135, true, (556419/1000000)⟩⟩]
def state63 : List Endpoint := [⟨135, true, (556419/1000000)⟩, ⟨134, true, (141881/250000)⟩, ⟨345, true, (195569/500000)⟩, ⟨17, false, (105521/500000)⟩, ⟨16, true, (113157/250000)⟩, ⟨59, true, (178953/500000)⟩, ⟨15, true, (403021/1000000)⟩, ⟨14, true, (320633/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 3, [56, 55, 15], ⟨145, true, (380723/1000000)⟩⟩, ⟨.polynomial 34, [57, 54, 15], ⟨457, true, (637/2000)⟩⟩, ⟨.polynomial 72, [70, 9, 69, 68, 37], ⟨24, true, (181237/1000000)⟩⟩, ⟨.polynomial 41, [71, 4, 30, 45, 36], ⟨123, true, (124933/500000)⟩⟩, ⟨.polynomial 42, [46, 4, 0, 6, 30], ⟨235, true, (69839/250000)⟩⟩, ⟨.polynomial 5, [1, 64, 67, 6, 44], ⟨234, true, (141317/1000000)⟩⟩, ⟨.polynomial 73, [72, 46, 13, 65, 32], ⟨48, true, (207267/1000000)⟩⟩, ⟨.polynomial 7, [9, 62, 8, 63, 32], ⟨346, true, (205577/1000000)⟩⟩]
def state64 : List Endpoint := [⟨346, true, (205577/1000000)⟩, ⟨48, true, (207267/1000000)⟩, ⟨234, true, (141317/1000000)⟩, ⟨235, true, (69839/250000)⟩, ⟨123, true, (124933/500000)⟩, ⟨24, true, (181237/1000000)⟩, ⟨457, true, (637/2000)⟩, ⟨145, true, (380723/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [9, 60, 67, 63, 24], ⟨148, true, (118403/500000)⟩⟩, ⟨.polynomial 10, [9, 65, 67, 8, 32], ⟨156, true, (97837/500000)⟩⟩, ⟨.polynomial 45, [57, 34, 37, 9, 11], ⟨15, false, (238761/500000)⟩⟩, ⟨.polynomial 46, [38, 61, 15, 68, 33], ⟨17, true, (165273/1000000)⟩⟩, ⟨.polynomial 47, [39, 61, 75, 69, 15], ⟨139, true, (54241/250000)⟩⟩, ⟨.polynomial 48, [14, 64, 0, 12, 37], ⟨149, true, (222047/1000000)⟩⟩, ⟨.polynomial 57, [14, 64, 71, 4, 36], ⟨157, true, (145897/1000000)⟩⟩, ⟨.polynomial 66, [28, 26, 79, 36, 13], ⟨37, false, (74207/200000)⟩⟩]
def state65 : List Endpoint := [⟨37, false, (74207/200000)⟩, ⟨157, true, (145897/1000000)⟩, ⟨149, true, (222047/1000000)⟩, ⟨139, true, (54241/250000)⟩, ⟨17, true, (165273/1000000)⟩, ⟨15, false, (238761/500000)⟩, ⟨156, true, (97837/500000)⟩, ⟨148, true, (118403/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨37, false, (74207/200000)⟩, ⟨157, true, (145897/1000000)⟩, ⟨149, true, (222047/1000000)⟩, ⟨17, true, (165273/1000000)⟩, ⟨15, false, (238761/500000)⟩, ⟨156, true, (97837/500000)⟩, ⟨148, true, (118403/500000)⟩, ⟨346, true, (205577/1000000)⟩, ⟨48, true, (207267/1000000)⟩, ⟨234, true, (141317/1000000)⟩, ⟨235, true, (69839/250000)⟩, ⟨123, true, (124933/500000)⟩, ⟨24, true, (181237/1000000)⟩, ⟨457, true, (637/2000)⟩, ⟨134, true, (141881/250000)⟩, ⟨59, true, (178953/500000)⟩, ⟨15, true, (403021/1000000)⟩, ⟨14, true, (320633/500000)⟩, ⟨16, false, (7797/15625)⟩, ⟨357, false, (355111/1000000)⟩, ⟨67, true, (97483/500000)⟩, ⟨579, true, (72183/500000)⟩, ⟨135, false, (304851/500000)⟩, ⟨134, false, (155501/250000)⟩, ⟨13, true, (7987/20000)⟩, ⟨45, true, (122979/200000)⟩, ⟨47, true, (95901/250000)⟩, ⟨124, false, (160676721611/200000000000)⟩, ⟨49, false, (32878590573/40000000000)⟩, ⟨14, false, (346929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (29755728099/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (273777/500000)⟩, ⟨34, true, (5963054963/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 22, 23, 25, 27, 33, 36, 40, 42, 43, 48, 54, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [31, 12, 42, 17, 43, 26, 28], ⟨127, true, (148607/1000000)⟩⟩, ⟨.polynomial 16, [37, 16, 32, 26, 3, 47, 5], ⟨479, true, (232703/1000000)⟩⟩, ⟨.polynomial 36, [27, 41, 15, 26, 48, 16, 24], ⟨47, true, (388973/1000000)⟩⟩, ⟨.polynomial 49, [50, 40, 19, 10, 27, 41, 25], ⟨46, true, (280323/1000000)⟩⟩, ⟨.polynomial 50, [52, 9, 21, 44, 28, 42, 27], ⟨56, true, (31173/125000)⟩⟩, ⟨.polynomial 60, [53, 6, 19, 51, 29, 18, 34], ⟨357, true, (40259/125000)⟩⟩, ⟨.polynomial 74, [54, 38, 20, 26, 30, 41, 35], ⟨367, true, (63239/250000)⟩⟩, ⟨.polynomial 51, [19, 38, 24, 49, 56, 5, 34], ⟨79, true, (122151/1000000)⟩⟩]
def state66 : List Endpoint := [⟨79, true, (122151/1000000)⟩, ⟨367, true, (63239/250000)⟩, ⟨357, true, (40259/125000)⟩, ⟨56, true, (31173/125000)⟩, ⟨46, true, (280323/1000000)⟩, ⟨47, true, (388973/1000000)⟩, ⟨479, true, (232703/1000000)⟩, ⟨127, true, (148607/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 38, [8, 54, 27], ⟨35, false, (316573/500000)⟩⟩, ⟨.polynomial 53, [5, 4, 47], ⟨45, true, (622707/1000000)⟩⟩, ⟨.polynomial 22, [7, 13, 46], ⟨14, true, (323623/500000)⟩⟩, ⟨.polynomial 75, [8, 3, 9], ⟨49, true, (743827/1000000)⟩⟩, ⟨.polynomial 23, [58, 15, 13], ⟨15, true, (40417/100000)⟩⟩, ⟨.polynomial 65, [59, 5, 34], ⟨59, true, (359517/1000000)⟩⟩, ⟨.polynomial 25, [21, 54, 52], ⟨345, true, (391577/1000000)⟩⟩, ⟨.polynomial 70, [9, 54, 16], ⟨135, true, (560969/1000000)⟩⟩]
def state67 : List Endpoint := [⟨135, true, (560969/1000000)⟩, ⟨345, true, (391577/1000000)⟩, ⟨59, true, (359517/1000000)⟩, ⟨15, true, (40417/100000)⟩, ⟨49, true, (743827/1000000)⟩, ⟨14, true, (323623/500000)⟩, ⟨45, true, (622707/1000000)⟩, ⟨35, false, (316573/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 27, [54, 53, 21], ⟨145, true, (190837/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (40417/100000)⟩⟩, ⟨.polynomial 31, [1], ⟨134, false, (309163/500000)⟩⟩, ⟨.polynomial 31, [33], ⟨145, false, (108119/250000)⟩⟩, ⟨.polynomial 32, [5], ⟨135, false, (608423/1000000)⟩⟩, ⟨.polynomial 32, [5], ⟨345, false, (439031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, false⟩, [52, 60, 17, 18, 69, 0], ⟨356, false, (63847/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,1, false⟩, [53, 61, 18, 19, 5, 4, 2], ⟨136, false, (476489/1000000)⟩⟩]
def state68 : List Endpoint := [⟨136, false, (476489/1000000)⟩, ⟨356, false, (63847/500000)⟩, ⟨345, false, (439031/1000000)⟩, ⟨135, false, (608423/1000000)⟩, ⟨145, false, (108119/250000)⟩, ⟨134, false, (309163/500000)⟩, ⟨13, true, (40417/100000)⟩, ⟨145, true, (190837/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,3, false⟩, [53, 60, 27, 21, 72, 6], ⟨37, true, (297593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [54, 61, 28, 22, 75, 34, 36], ⟨237, true, (192447/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,8, true⟩, [44, 58, 46, 29, 34, 32, 60], ⟨478, true, (170481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [5, 65, 67, 34, 9, 16, 14], ⟨16, true, (22783/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [6, 66, 68, 35, 3, 25, 74], ⟨67, true, (99517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, false⟩, [7, 67, 69, 36, 13, 12], ⟨156, true, (624/3125)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 62, 23, 69, 12, 2], ⟨17, true, (167819/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [7, 63, 24, 70, 10, 71], ⟨357, false, (352771/1000000)⟩⟩]
def state69 : List Endpoint := [⟨357, false, (352771/1000000)⟩, ⟨17, true, (167819/1000000)⟩, ⟨156, true, (624/3125)⟩, ⟨67, true, (99517/500000)⟩, ⟨16, true, (22783/50000)⟩, ⟨478, true, (170481/1000000)⟩, ⟨237, true, (192447/1000000)⟩, ⟨37, true, (297593/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨357, false, (352771/1000000)⟩, ⟨17, true, (167819/1000000)⟩, ⟨156, true, (624/3125)⟩, ⟨67, true, (99517/500000)⟩, ⟨16, true, (22783/50000)⟩, ⟨478, true, (170481/1000000)⟩, ⟨237, true, (192447/1000000)⟩, ⟨136, false, (476489/1000000)⟩, ⟨356, false, (63847/500000)⟩, ⟨135, false, (608423/1000000)⟩, ⟨145, false, (108119/250000)⟩, ⟨134, false, (309163/500000)⟩, ⟨13, true, (40417/100000)⟩, ⟨145, true, (190837/500000)⟩, ⟨345, true, (391577/1000000)⟩, ⟨59, true, (359517/1000000)⟩, ⟨15, true, (40417/100000)⟩, ⟨49, true, (743827/1000000)⟩, ⟨14, true, (323623/500000)⟩, ⟨45, true, (622707/1000000)⟩, ⟨35, false, (316573/500000)⟩, ⟨46, true, (280323/1000000)⟩, ⟨47, true, (388973/1000000)⟩, ⟨127, true, (148607/1000000)⟩, ⟨148, true, (118403/500000)⟩, ⟨48, true, (207267/1000000)⟩, ⟨235, true, (69839/250000)⟩, ⟨123, true, (124933/500000)⟩, ⟨134, true, (141881/250000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 28, 29, 31, 38, 40, 42, 43, 46, 63, 64, 65, 68, 69, 70, 73, 76, 77, 78, 81, 82] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 3,4, false⟩, [10, 2, 33, 34, 14, 28], ⟨346, true, (41249/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [11, 3, 34, 35, 11], ⟨156, false, (61619/250000)⟩⟩]
def state70 : List Endpoint := [⟨156, false, (61619/250000)⟩, ⟨346, true, (41249/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[2]), (1,[0, 2]), (-1,[0, 4]), ((316573/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-40417/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-207267/1000000),[])]
def factor5 : Polynomial := [((377293/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor6 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-743827/1000000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[0]), ((-323623/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-359517/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-40417/100000),[])]
def factor10 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]), (-1,[1]), ((-69839/250000),[])]
def factor13 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-124933/500000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [((608423/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor16 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((309163/500000),[])]
def factor17 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((608423/1000000),[])]
def factor18 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-118403/500000),[])]
def factor19 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((309163/500000),[])]
def factor20 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((907/1000),[]), (1,[3, 6])]
def factor22 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-22783/50000),[])]
def factor23 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((476489/1000000),[])]
def factor24 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-41249/200000),[])]
def factor25 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((61619/250000),[])]
def factor26 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-192447/1000000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-170481/1000000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-167819/1000000),[])]
def factor30 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-99517/500000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-280323/1000000),[])]
def factor33 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-388973/1000000),[])]
def factor34 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((63847/500000),[])]
def factor35 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-148607/1000000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((352771/1000000),[])]
def factor38 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, false, (316573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((316573/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (40417/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((40417/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (207267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((207267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (622707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((622707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (743827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((743827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (323623/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((323623/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (359517/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((359517/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (40417/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((40417/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (69839/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((69839/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (124933/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((124933/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (391577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((391577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (309163/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((309163/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (608423/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((608423/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (118403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((118403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (190837/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((190837/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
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
  · have he := hb (⟨456, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (22783/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((22783/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, false, (476489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,6)) ≤ (((476489/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (41249/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((41249/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (61619/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((61619/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (192447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((192447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (170481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((170481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (167819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((167819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (99517/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((99517/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (280323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((280323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (388973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((388973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (63847/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((63847/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (148607/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((148607/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (352771/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((352771/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((27919/200000),(72633/500000)), ((8383/62500),(581/1600)), ((58291/100000),(598557/1000000)), ((429577/1000000),(512983/1000000)), ((30563/50000),(123067/200000)), ((786841/1000000),(50421/62500)), ((170751/250000),(376753/500000)), ((77247/125000),(173013/250000)), ((251549/1000000),(253947/1000000)), ((128493/200000),(322909/500000)), ((872049/1000000),1), ((34947/200000),(321801/1000000)), ((8383/62500),(179041/1000000)), ((984441/1000000),1)]

def box0 : Box := [((27919/200000),(56607/250000)), ((8383/62500),(7849/20000)), ((58291/100000),(333181/500000)), ((429577/1000000),(71713/125000)), ((273777/500000),(345229/500000)), ((746127/1000000),(2603/3125)), ((15983/25000),(12704/15625)), ((144653/250000),(404503/500000)), ((113353/500000),(166887/500000)), ((139107/250000),(344967/500000)), ((200153/250000),1), ((69551/500000),(101257/250000)), ((134033/1000000),(330179/1000000)), ((222003/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(27919/200000)⟩, ⟨1,1,true,(8383/62500)⟩, ⟨2,2,false,(333181/500000)⟩, ⟨3,0,false,(56607/250000)⟩, ⟨3,2,true,(58291/100000)⟩, ⟨3,5,true,(746127/1000000)⟩, ⟨4,11,false,(101257/250000)⟩, ⟨5,3,false,(71713/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((27919/200000),(92857/500000)), ((8383/62500),(7849/20000)), ((58291/100000),(333181/500000)), ((429577/1000000),(71713/125000)), ((58291/100000),(345229/500000)), ((786841/1000000),(2603/3125)), ((15983/25000),(12704/15625)), ((144653/250000),(404503/500000)), ((113353/500000),(166887/500000)), ((139107/250000),(344967/500000)), ((200153/250000),1), ((34947/200000),(101257/250000)), ((8383/62500),(68153/250000)), ((922289/1000000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(922289/1000000)⟩, ⟨7,0,false,(92857/500000)⟩, ⟨7,5,true,(786841/1000000)⟩, ⟨8,4,true,(551879/1000000)⟩, ⟨8,12,false,(68153/250000)⟩, ⟨9,4,true,(58291/100000)⟩, ⟨10,12,true,(8383/62500)⟩, ⟨11,11,true,(34947/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((27919/200000),(92857/500000)), ((8383/62500),(366389/1000000)), ((58291/100000),(642759/1000000)), ((429577/1000000),(524667/1000000)), ((58291/100000),(123067/200000)), ((786841/1000000),(2603/3125)), ((15983/25000),(12704/15625)), ((144653/250000),(404503/500000)), ((113353/500000),(166887/500000)), ((139107/250000),(344967/500000)), ((872049/1000000),1), ((34947/200000),(350731/1000000)), ((8383/62500),(68153/250000)), ((922289/1000000),1)]
def cutGroup2 : List Cut := [⟨12,1,false,(193503/500000)⟩, ⟨13,1,false,(366389/1000000)⟩, ⟨14,10,true,(872049/1000000)⟩, ⟨14,11,false,(350731/1000000)⟩, ⟨15,2,false,(642759/1000000)⟩, ⟨15,4,false,(642301/1000000)⟩, ⟨16,3,false,(524667/1000000)⟩, ⟨17,4,false,(123067/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((27919/200000),(92857/500000)), ((8383/62500),(366389/1000000)), ((58291/100000),(642759/1000000)), ((429577/1000000),(512983/1000000)), ((58291/100000),(123067/200000)), ((786841/1000000),(50421/62500)), ((170751/250000),(378603/500000)), ((144653/250000),(145573/200000)), ((113353/500000),(166887/500000)), ((139107/250000),(344967/500000)), ((872049/1000000),1), ((34947/200000),(81827/250000)), ((8383/62500),(179041/1000000)), ((984441/1000000),1)]
def cutGroup3 : List Cut := [⟨18,11,false,(81827/250000)⟩, ⟨19,3,false,(512983/1000000)⟩, ⟨20,5,false,(50421/62500)⟩, ⟨20,12,false,(179041/1000000)⟩, ⟨20,13,true,(984441/1000000)⟩, ⟨21,6,false,(378603/500000)⟩, ⟨21,7,false,(145573/200000)⟩, ⟨22,6,true,(170751/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((27919/200000),(92857/500000)), ((8383/62500),(22739/62500)), ((58291/100000),(642759/1000000)), ((429577/1000000),(512983/1000000)), ((58291/100000),(123067/200000)), ((786841/1000000),(50421/62500)), ((170751/250000),(378603/500000)), ((610349/1000000),(173013/250000)), ((251549/1000000),(166887/500000)), ((139107/250000),(132957/200000)), ((872049/1000000),1), ((34947/200000),(321801/1000000)), ((8383/62500),(179041/1000000)), ((984441/1000000),1)]
def cutGroup4 : List Cut := [⟨23,7,false,(173013/250000)⟩, ⟨24,7,true,(74697/125000)⟩, ⟨25,7,true,(610349/1000000)⟩, ⟨26,1,false,(22739/62500)⟩, ⟨27,11,false,(321801/1000000)⟩, ⟨28,8,true,(6069/25000)⟩, ⟨28,9,false,(132957/200000)⟩, ⟨29,8,true,(251549/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((27919/200000),(72633/500000)), ((8383/62500),(22739/62500)), ((58291/100000),(642759/1000000)), ((429577/1000000),(512983/1000000)), ((30563/50000),(123067/200000)), ((786841/1000000),(50421/62500)), ((170751/250000),(376753/500000)), ((77247/125000),(173013/250000)), ((251549/1000000),(253947/1000000)), ((75189/125000),(322909/500000)), ((872049/1000000),1), ((34947/200000),(321801/1000000)), ((8383/62500),(179041/1000000)), ((984441/1000000),1)]
def cutGroup5 : List Cut := [⟨30,9,true,(111767/200000)⟩, ⟨31,9,false,(322909/500000)⟩, ⟨32,7,true,(77247/125000)⟩, ⟨33,9,true,(75189/125000)⟩, ⟨34,6,false,(376753/500000)⟩, ⟨35,0,false,(72633/500000)⟩, ⟨35,4,true,(30563/50000)⟩, ⟨35,8,false,(253947/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨35,9,true,(128493/200000)⟩, ⟨36,1,false,(581/1600)⟩, ⟨37,2,false,(598557/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  exact coordinate_false p hbox hs hstate70


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP
  exact Stage1.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpm
