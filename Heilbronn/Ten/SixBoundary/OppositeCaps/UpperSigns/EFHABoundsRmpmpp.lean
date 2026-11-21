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

/-! The scalar contradiction of the EF/HA route BoundsRmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.BoundsRmpmpp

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

def facts : List SFact := [Bracket.fact (4,7,9) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf11 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb13 := (Bracket.fact (6,8,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb14 := (Bracket.fact (6,8,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb15 := (Bracket.fact (7,8,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,0) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,9,2) true) :: tb16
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

def seeds : List Endpoint := [⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (19850037451069/62750000000000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 0 3 5 6
def clause : Clause := [[(-1,[35, 146]), (-1,[356, 14]), (-1,[56, 134]), (1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.2
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 26, 19], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [58, 48, 55, 51, 14], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [59, 29, 0, 40, 14], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 3, [38, 29, 37, 30, 11], ⟨156, true, (7799/62500)⟩⟩, ⟨.polynomial 4, [58, 31, 51, 1, 8], ⟨13, true, (56453/500000)⟩⟩, ⟨.polynomial 5, [32, 20, 30, 1, 4], ⟨157, true, (55139/500000)⟩⟩, ⟨.polynomial 6, [44, 48, 33, 58, 3, 51, 10], ⟨37, true, (59907/500000)⟩⟩, ⟨.polynomial 7, [55, 33, 29, 57, 50, 37, 9], ⟨46, true, (125117/1000000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (125117/1000000)⟩, ⟨37, true, (59907/500000)⟩, ⟨157, true, (55139/500000)⟩, ⟨13, true, (56453/500000)⟩, ⟨156, true, (7799/62500)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨136, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 33, 31, 3, 53, 37, 10], ⟨47, true, (22247/200000)⟩⟩, ⟨.polynomial 9, [59, 31, 35, 57, 55, 38, 10], ⟨36, true, (50607/250000)⟩⟩, ⟨.polynomial 10, [48, 32, 36, 46, 44, 39, 11], ⟨236, true, (7549/40000)⟩⟩, ⟨.polynomial 11, [67, 5, 47, 56, 65, 34, 21], ⟨257, true, (113047/1000000)⟩⟩, ⟨.polynomial 12, [4, 58, 36], ⟨45, true, (311117/1000000)⟩⟩, ⟨.polynomial 13, [58, 55, 7], ⟨15, true, (148139/500000)⟩⟩, ⟨.polynomial 14, [3, 48, 40], ⟨235, true, (14989/40000)⟩⟩, ⟨.polynomial 15, [39, 37, 11], ⟨145, true, (4856/15625)⟩⟩]
def state1 : List Endpoint := [⟨145, true, (4856/15625)⟩, ⟨235, true, (14989/40000)⟩, ⟨15, true, (148139/500000)⟩, ⟨45, true, (311117/1000000)⟩, ⟨257, true, (113047/1000000)⟩, ⟨236, true, (7549/40000)⟩, ⟨36, true, (50607/250000)⟩, ⟨47, true, (22247/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [39, 16], ⟨479, true, (149173/1000000)⟩⟩, ⟨.polynomial 17, [3], ⟨13, true, (148139/500000)⟩⟩, ⟨.polynomial 18, [2], ⟨134, false, (10769/15625)⟩⟩, ⟨.polynomial 19, [46], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [32, 46, 66, 10, 31, 29], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [30, 15, 63, 66, 74, 55, 54], ⟨267, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [31, 16, 64, 67, 73, 52, 51], ⟨347, true, (38683/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [2, 38, 63, 65, 67, 41, 39], ⟨579, true, (1529/12500)⟩⟩]
def state2 : List Endpoint := [⟨579, true, (1529/12500)⟩, ⟨347, true, (38683/200000)⟩, ⟨267, true, (119209/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10769/15625)⟩, ⟨13, true, (148139/500000)⟩, ⟨479, true, (149173/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [32, 50, 58, 13, 76, 17, 69], ⟨67, true, (96311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,9, false⟩, [33, 51, 59, 14, 32, 28], ⟨269, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 40, 57, 4, 80, 69, 67], ⟨17, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 48, 52, 4, 84, 83, 81], ⟨27, true, (102131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 49, 53, 5, 8, 29], ⟨457, false, (457/1000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 50, 54, 6, 56, 13], ⟨157, true, (135581/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 47, 50, 54, 86, 85, 2], ⟨26, true, (64301/500000)⟩⟩, ⟨.polynomial 20, [22, 4, 52], ⟨14, true, (80861/250000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (80861/250000)⟩, ⟨26, true, (64301/500000)⟩, ⟨157, true, (135581/1000000)⟩, ⟨457, false, (457/1000)⟩, ⟨27, true, (102131/1000000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨269, false, (659989/1000000)⟩, ⟨67, true, (96311/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨14, true, (80861/250000)⟩, ⟨26, true, (64301/500000)⟩, ⟨157, true, (135581/1000000)⟩, ⟨27, true, (102131/1000000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨67, true, (96311/1000000)⟩, ⟨579, true, (1529/12500)⟩, ⟨267, true, (119209/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (148139/500000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, true, (4856/15625)⟩, ⟨235, true, (14989/40000)⟩, ⟨45, true, (311117/1000000)⟩, ⟨257, true, (113047/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 33, 34, 35, 37, 38, 40, 41, 42, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 71, 73, 77, 78, 82, 83, 86, 87, 88, 89] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [47, 4, 2], ⟨15, true, (34779/100000)⟩⟩, ⟨.polynomial 22, [48, 46, 7], ⟨59, true, (1927/6250)⟩⟩, ⟨.polynomial 23, [6, 7, 27], ⟨16, true, (7713/25000)⟩⟩, ⟨.polynomial 24, [18, 44, 5], ⟨125, true, (85407/250000)⟩⟩, ⟨.polynomial 25, [45, 11, 29], ⟨126, true, (305209/1000000)⟩⟩, ⟨.polynomial 3, [1, 40, 47, 41, 26], ⟨156, true, (31977/250000)⟩⟩, ⟨.polynomial 7, [6, 41, 37, 55, 3, 45, 23], ⟨46, true, (16749/125000)⟩⟩, ⟨.polynomial 26, [50, 42, 38, 20, 2, 46, 24], ⟨246, true, (65033/500000)⟩⟩]
def state4 : List Endpoint := [⟨246, true, (65033/500000)⟩, ⟨46, true, (16749/125000)⟩, ⟨156, true, (31977/250000)⟩, ⟨126, true, (305209/1000000)⟩, ⟨125, true, (85407/250000)⟩, ⟨16, true, (7713/25000)⟩, ⟨59, true, (1927/6250)⟩, ⟨15, true, (34779/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 8, [22, 42, 40, 18, 55, 46, 25], ⟨47, true, (43253/250000)⟩⟩, ⟨.polynomial 27, [61, 39, 56, 52, 12, 21, 32], ⟨257, true, (5933/50000)⟩⟩, ⟨.polynomial 10, [23, 41, 45, 53, 52, 48, 26], ⟨236, true, (204361/1000000)⟩⟩, ⟨.polynomial 12, [4, 59, 44], ⟨45, true, (39999/125000)⟩⟩, ⟨.polynomial 14, [1, 54, 47], ⟨235, true, (390361/1000000)⟩⟩, ⟨.polynomial 28, [3, 54, 15], ⟨125, true, (347241/1000000)⟩⟩, ⟨.polynomial 15, [47, 45, 8], ⟨145, true, (78477/250000)⟩⟩, ⟨.polynomial 17, [14], ⟨13, true, (34779/100000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (34779/100000)⟩, ⟨145, true, (78477/250000)⟩, ⟨125, true, (347241/1000000)⟩, ⟨235, true, (390361/1000000)⟩, ⟨45, true, (39999/125000)⟩, ⟨236, true, (204361/1000000)⟩, ⟨257, true, (5933/50000)⟩, ⟨47, true, (43253/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 18, [1], ⟨134, false, (171523/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 19, 21, 64, 18, 59, 12], ⟨267, true, (16277/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 20, 22, 65, 68, 57, 56], ⟨347, true, (99763/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [27, 44, 24, 23, 17, 47, 45], ⟨579, true, (63471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 55, 62, 9, 6, 56], ⟨156, true, (128601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 54, 63, 13, 24, 12, 68], ⟨67, true, (52507/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [40, 2, 62, 12, 73, 21, 68], ⟨17, true, (31117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [6, 53, 57, 4, 77, 76, 74], ⟨27, true, (25543/250000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (25543/250000)⟩, ⟨17, true, (31117/250000)⟩, ⟨67, true, (52507/500000)⟩, ⟨156, true, (128601/1000000)⟩, ⟨579, true, (63471/500000)⟩, ⟨347, true, (99763/500000)⟩, ⟨267, true, (16277/125000)⟩, ⟨134, false, (171523/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [7, 54, 58, 5, 33, 40], ⟨457, false, (456489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [8, 55, 59, 6, 61, 10], ⟨157, true, (68311/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 53, 55, 59, 79, 78, 2], ⟨26, true, (25731/200000)⟩⟩, ⟨.polynomial 20, [18, 4, 57], ⟨14, true, (4881/12500)⟩⟩, ⟨.polynomial 22, [75, 73, 8], ⟨59, true, (156471/500000)⟩⟩, ⟨.polynomial 23, [6, 7, 54], ⟨16, true, (161241/500000)⟩⟩, ⟨.polynomial 24, [20, 71, 4], ⟨125, true, (174141/500000)⟩⟩, ⟨.polynomial 25, [72, 13, 56], ⟨126, true, (39527/125000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (39527/125000)⟩, ⟨125, true, (174141/500000)⟩, ⟨16, true, (161241/500000)⟩, ⟨59, true, (156471/500000)⟩, ⟨14, true, (4881/12500)⟩, ⟨26, true, (25731/200000)⟩, ⟨157, true, (68311/500000)⟩, ⟨457, false, (456489/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨126, true, (39527/125000)⟩, ⟨125, true, (174141/500000)⟩, ⟨16, true, (161241/500000)⟩, ⟨59, true, (156471/500000)⟩, ⟨14, true, (4881/12500)⟩, ⟨26, true, (25731/200000)⟩, ⟨27, true, (25543/250000)⟩, ⟨17, true, (31117/250000)⟩, ⟨67, true, (52507/500000)⟩, ⟨156, true, (128601/1000000)⟩, ⟨134, false, (171523/250000)⟩, ⟨13, true, (34779/100000)⟩, ⟨235, true, (390361/1000000)⟩, ⟨45, true, (39999/125000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 15, 16, 19, 20, 40, 41, 43, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 29, [33, 31, 9], ⟨145, true, (314601/1000000)⟩⟩, ⟨.polynomial 3, [2, 36, 43, 37, 22], ⟨156, true, (12873/100000)⟩⟩, ⟨.polynomial 30, [38, 32, 36, 1, 12], ⟨157, true, (34179/250000)⟩⟩, ⟨.polynomial 7, [7, 38, 34, 52, 5, 42, 21], ⟨46, true, (4471/31250)⟩⟩, ⟨.polynomial 26, [47, 39, 35, 16, 4, 43, 22], ⟨246, true, (33319/250000)⟩⟩, ⟨.polynomial 8, [18, 39, 37, 16, 52, 43, 23], ⟨47, true, (190351/1000000)⟩⟩, ⟨.polynomial 27, [58, 36, 53, 49, 12, 5, 29], ⟨257, true, (23839/200000)⟩⟩, ⟨.polynomial 10, [19, 38, 42, 50, 49, 45, 24], ⟨236, true, (41383/200000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (41383/200000)⟩, ⟨257, true, (23839/200000)⟩, ⟨47, true, (190351/1000000)⟩, ⟨246, true, (33319/250000)⟩, ⟨46, true, (4471/31250)⟩, ⟨157, true, (34179/250000)⟩, ⟨156, true, (12873/100000)⟩, ⟨145, true, (314601/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [4, 56, 41], ⟨45, true, (20567/62500)⟩⟩, ⟨.polynomial 31, [3, 16, 39], ⟨14, true, (407819/1000000)⟩⟩, ⟨.polynomial 13, [57, 17, 7], ⟨15, true, (44273/125000)⟩⟩, ⟨.polynomial 14, [3, 53, 46], ⟨235, true, (78583/200000)⟩⟩, ⟨.polynomial 32, [7, 54, 45], ⟨245, true, (79819/250000)⟩⟩, ⟨.polynomial 28, [6, 54, 10], ⟨125, true, (348911/1000000)⟩⟩, ⟨.polynomial 15, [47, 45, 12], ⟨145, true, (31473/100000)⟩⟩, ⟨.polynomial 17, [4], ⟨13, true, (44273/125000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (44273/125000)⟩, ⟨145, true, (31473/100000)⟩, ⟨125, true, (348911/1000000)⟩, ⟨245, true, (79819/250000)⟩, ⟨235, true, (78583/200000)⟩, ⟨15, true, (44273/125000)⟩, ⟨14, true, (407819/1000000)⟩, ⟨45, true, (20567/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [1], ⟨134, false, (68527/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [39, 14, 24, 64, 70, 4, 60], ⟨247, true, (230757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 15, 25, 65, 23, 60, 18], ⟨267, true, (131839/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 16, 26, 66, 69, 58, 57], ⟨347, true, (999/5000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 45, 28, 27, 23, 48, 46], ⟨579, true, (127671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [42, 56, 63, 13, 7, 57], ⟨156, true, (128807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [42, 55, 64, 17, 28, 16, 69], ⟨67, true, (107357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 39, 63, 5, 74, 13, 69], ⟨17, true, (126403/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (126403/1000000)⟩, ⟨67, true, (107357/1000000)⟩, ⟨156, true, (128807/1000000)⟩, ⟨579, true, (127671/1000000)⟩, ⟨347, true, (999/5000)⟩, ⟨267, true, (131839/1000000)⟩, ⟨247, true, (230757/1000000)⟩, ⟨134, false, (68527/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 54, 58, 4, 78, 77, 75], ⟨27, true, (102183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 55, 59, 5, 40, 42], ⟨457, false, (456353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 56, 60, 6, 62, 11], ⟨157, true, (136897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 54, 56, 60, 80, 79, 2], ⟨26, true, (12867/100000)⟩⟩, ⟨.polynomial 20, [22, 4, 58], ⟨14, true, (204877/500000)⟩⟩, ⟨.polynomial 22, [76, 74, 8], ⟨59, true, (313671/1000000)⟩⟩, ⟨.polynomial 23, [6, 7, 55], ⟨16, true, (8169/25000)⟩⟩, ⟨.polynomial 24, [24, 72, 4], ⟨125, true, (87273/250000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (87273/250000)⟩, ⟨16, true, (8169/25000)⟩, ⟨59, true, (313671/1000000)⟩, ⟨14, true, (204877/500000)⟩, ⟨26, true, (12867/100000)⟩, ⟨157, true, (136897/1000000)⟩, ⟨457, false, (456353/1000000)⟩, ⟨27, true, (102183/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨125, true, (87273/250000)⟩, ⟨16, true, (8169/25000)⟩, ⟨59, true, (313671/1000000)⟩, ⟨14, true, (204877/500000)⟩, ⟨26, true, (12867/100000)⟩, ⟨27, true, (102183/1000000)⟩, ⟨17, true, (126403/1000000)⟩, ⟨67, true, (107357/1000000)⟩, ⟨156, true, (128807/1000000)⟩, ⟨267, true, (131839/1000000)⟩, ⟨134, false, (68527/100000)⟩, ⟨13, true, (44273/125000)⟩, ⟨235, true, (78583/200000)⟩, ⟨45, true, (20567/62500)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 15, 16, 20, 23, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [41, 9, 25], ⟨126, true, (317839/1000000)⟩⟩, ⟨.polynomial 29, [34, 32, 9], ⟨145, true, (314807/1000000)⟩⟩, ⟨.polynomial 3, [2, 37, 44, 38, 23], ⟨156, true, (12883/100000)⟩⟩, ⟨.polynomial 30, [39, 33, 37, 1, 13], ⟨157, true, (34227/250000)⟩⟩, ⟨.polynomial 7, [7, 39, 35, 53, 5, 43, 22], ⟨46, true, (3643/25000)⟩⟩, ⟨.polynomial 26, [48, 40, 36, 17, 4, 44, 23], ⟨246, true, (8361/62500)⟩⟩, ⟨.polynomial 8, [19, 40, 38, 17, 53, 44, 24], ⟨47, true, (193349/1000000)⟩⟩, ⟨.polynomial 27, [59, 37, 54, 50, 12, 5, 30], ⟨257, true, (119227/1000000)⟩⟩]
def state12 : List Endpoint := [⟨257, true, (119227/1000000)⟩, ⟨47, true, (193349/1000000)⟩, ⟨246, true, (8361/62500)⟩, ⟨46, true, (3643/25000)⟩, ⟨157, true, (34227/250000)⟩, ⟨156, true, (12883/100000)⟩, ⟨145, true, (314807/1000000)⟩, ⟨126, true, (317839/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [20, 39, 43, 51, 50, 46, 25], ⟨236, true, (51833/250000)⟩⟩, ⟨.polynomial 12, [4, 57, 42], ⟨45, true, (8293/25000)⟩⟩, ⟨.polynomial 31, [3, 16, 40], ⟨14, true, (25797/62500)⟩⟩, ⟨.polynomial 13, [58, 17, 7], ⟨15, true, (356311/1000000)⟩⟩, ⟨.polynomial 14, [3, 54, 47], ⟨235, true, (98333/250000)⟩⟩, ⟨.polynomial 32, [7, 55, 46], ⟨245, true, (9993/31250)⟩⟩, ⟨.polynomial 28, [6, 55, 10], ⟨125, true, (69827/200000)⟩⟩, ⟨.polynomial 15, [48, 46, 12], ⟨145, true, (31483/100000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (31483/100000)⟩, ⟨125, true, (69827/200000)⟩, ⟨245, true, (9993/31250)⟩, ⟨235, true, (98333/250000)⟩, ⟨15, true, (356311/1000000)⟩, ⟨14, true, (25797/62500)⟩, ⟨45, true, (8293/25000)⟩, ⟨236, true, (51833/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [4], ⟨13, true, (356311/1000000)⟩⟩, ⟨.polynomial 18, [1], ⟨134, false, (68517/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 14, 24, 65, 71, 4, 61], ⟨247, true, (115659/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 15, 25, 66, 23, 61, 18], ⟨267, true, (132081/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 16, 26, 67, 70, 59, 58], ⟨347, true, (99923/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [35, 46, 28, 27, 23, 49, 47], ⟨579, true, (25557/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [43, 57, 64, 13, 7, 58], ⟨156, true, (25767/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [43, 56, 65, 17, 28, 16, 70], ⟨67, true, (107763/1000000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (107763/1000000)⟩, ⟨156, true, (25767/200000)⟩, ⟨579, true, (25557/200000)⟩, ⟨347, true, (99923/500000)⟩, ⟨267, true, (132081/1000000)⟩, ⟨247, true, (115659/500000)⟩, ⟨134, false, (68517/100000)⟩, ⟨13, true, (356311/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 40, 64, 5, 75, 13, 70], ⟨17, true, (126927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 55, 59, 4, 79, 78, 76], ⟨27, true, (20437/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 56, 60, 5, 41, 43], ⟨457, false, (456337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 57, 61, 6, 63, 11], ⟨157, true, (136931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 55, 57, 61, 81, 80, 2], ⟨26, true, (4021/31250)⟩⟩, ⟨.polynomial 20, [22, 4, 59], ⟨14, true, (103319/250000)⟩⟩, ⟨.polynomial 21, [77, 5, 2], ⟨15, true, (178429/500000)⟩⟩, ⟨.polynomial 22, [78, 76, 9], ⟨59, true, (62757/200000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (62757/200000)⟩, ⟨15, true, (178429/500000)⟩, ⟨14, true, (103319/250000)⟩, ⟨26, true, (4021/31250)⟩, ⟨157, true, (136931/1000000)⟩, ⟨457, false, (456337/1000000)⟩, ⟨27, true, (20437/200000)⟩, ⟨17, true, (126927/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨59, true, (62757/200000)⟩, ⟨15, true, (178429/500000)⟩, ⟨14, true, (103319/250000)⟩, ⟨26, true, (4021/31250)⟩, ⟨157, true, (136931/1000000)⟩, ⟨27, true, (20437/200000)⟩, ⟨17, true, (126927/1000000)⟩, ⟨67, true, (107763/1000000)⟩, ⟨156, true, (25767/200000)⟩, ⟨267, true, (132081/1000000)⟩, ⟨13, true, (356311/1000000)⟩, ⟨235, true, (98333/250000)⟩, ⟨45, true, (8293/25000)⟩, ⟨257, true, (119227/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 15, 19, 22, 24, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [6, 7, 24], ⟨16, true, (32769/100000)⟩⟩, ⟨.polynomial 24, [14, 41, 5], ⟨125, true, (174579/500000)⟩⟩, ⟨.polynomial 25, [42, 11, 26], ⟨126, true, (318081/1000000)⟩⟩, ⟨.polynomial 29, [35, 33, 11], ⟨145, true, (62967/200000)⟩⟩, ⟨.polynomial 3, [2, 38, 45, 39, 24], ⟨156, true, (64419/500000)⟩⟩, ⟨.polynomial 7, [7, 39, 35, 53, 4, 43, 22], ⟨46, true, (5849/40000)⟩⟩, ⟨.polynomial 26, [48, 40, 36, 17, 3, 44, 23], ⟨246, true, (66927/500000)⟩⟩, ⟨.polynomial 8, [19, 40, 38, 17, 53, 44, 24], ⟨47, true, (48577/250000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (48577/250000)⟩, ⟨246, true, (66927/500000)⟩, ⟨46, true, (5849/40000)⟩, ⟨156, true, (64419/500000)⟩, ⟨145, true, (62967/200000)⟩, ⟨126, true, (318081/1000000)⟩, ⟨125, true, (174579/500000)⟩, ⟨16, true, (32769/100000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [59, 37, 54, 50, 13, 4, 30], ⟨257, true, (1863/15625)⟩⟩, ⟨.polynomial 10, [20, 39, 43, 51, 50, 46, 25], ⟨236, true, (1037/5000)⟩⟩, ⟨.polynomial 12, [4, 57, 42], ⟨45, true, (13289/40000)⟩⟩, ⟨.polynomial 31, [3, 17, 40], ⟨14, true, (82847/200000)⟩⟩, ⟨.polynomial 14, [2, 53, 46], ⟨235, true, (1967/5000)⟩⟩, ⟨.polynomial 32, [6, 54, 45], ⟨245, true, (159927/500000)⟩⟩, ⟨.polynomial 15, [46, 44, 9], ⟨145, true, (157419/500000)⟩⟩, ⟨.polynomial 17, [16], ⟨13, true, (178429/500000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (178429/500000)⟩, ⟨145, true, (157419/500000)⟩, ⟨245, true, (159927/500000)⟩, ⟨235, true, (1967/5000)⟩, ⟨14, true, (82847/200000)⟩, ⟨45, true, (13289/40000)⟩, ⟨236, true, (1037/5000)⟩, ⟨257, true, (1863/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [1], ⟨134, false, (342581/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 21, 23, 63, 69, 3, 59], ⟨247, true, (231459/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 22, 24, 64, 21, 59, 15], ⟨267, true, (132117/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 23, 25, 65, 68, 57, 56], ⟨347, true, (49963/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 44, 27, 26, 20, 47, 45], ⟨579, true, (127803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [40, 53, 62, 14, 26, 13, 67], ⟨67, true, (26973/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 37, 61, 4, 72, 10, 67], ⟨17, true, (31771/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [6, 52, 56, 3, 58, 8], ⟨157, true, (136933/1000000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (136933/1000000)⟩, ⟨17, true, (31771/250000)⟩, ⟨67, true, (26973/250000)⟩, ⟨579, true, (127803/1000000)⟩, ⟨347, true, (49963/250000)⟩, ⟨267, true, (132117/1000000)⟩, ⟨247, true, (231459/1000000)⟩, ⟨134, false, (342581/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [16, 1, 53], ⟨14, true, (51799/125000)⟩⟩, ⟨.polynomial 21, [71, 2, 1], ⟨15, true, (357017/1000000)⟩⟩, ⟨.polynomial 22, [72, 70, 5], ⟨59, true, (313803/1000000)⟩⟩, ⟨.polynomial 23, [4, 5, 51], ⟨16, true, (40997/125000)⟩⟩, ⟨.polynomial 24, [19, 68, 4], ⟨125, true, (69833/200000)⟩⟩, ⟨.polynomial 25, [69, 10, 53], ⟨126, true, (318117/1000000)⟩⟩, ⟨.polynomial 3, [1, 64, 71, 65, 50], ⟨156, true, (128839/1000000)⟩⟩, ⟨.polynomial 7, [6, 65, 61, 79, 3, 69, 48], ⟨46, true, (9149/62500)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (9149/62500)⟩, ⟨156, true, (128839/1000000)⟩, ⟨126, true, (318117/1000000)⟩, ⟨125, true, (69833/200000)⟩, ⟨16, true, (40997/125000)⟩, ⟨59, true, (313803/1000000)⟩, ⟨15, true, (357017/1000000)⟩, ⟨14, true, (51799/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨46, true, (9149/62500)⟩, ⟨156, true, (128839/1000000)⟩, ⟨126, true, (318117/1000000)⟩, ⟨59, true, (313803/1000000)⟩, ⟨15, true, (357017/1000000)⟩, ⟨157, true, (136933/1000000)⟩, ⟨17, true, (31771/250000)⟩, ⟨67, true, (26973/250000)⟩, ⟨347, true, (49963/250000)⟩, ⟨13, true, (178429/500000)⟩, ⟨235, true, (1967/5000)⟩, ⟨45, true, (13289/40000)⟩, ⟨26, true, (4021/31250)⟩, ⟨27, true, (20437/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 5, 6, 8, 9, 10, 12, 16, 19, 21, 35, 37, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [41, 33, 29, 10, 2, 37, 17], ⟨246, true, (66933/500000)⟩⟩, ⟨.polynomial 8, [12, 33, 31, 10, 46, 37, 18], ⟨47, true, (38907/200000)⟩⟩, ⟨.polynomial 10, [12, 31, 35, 43, 42, 38, 18], ⟨236, true, (207411/1000000)⟩⟩, ⟨.polynomial 12, [3, 49, 34], ⟨45, true, (10387/31250)⟩⟩, ⟨.polynomial 31, [2, 10, 32], ⟨14, true, (414619/1000000)⟩⟩, ⟨.polynomial 14, [2, 45, 38], ⟨235, true, (393411/1000000)⟩⟩, ⟨.polynomial 32, [5, 46, 37], ⟨245, true, (159933/500000)⟩⟩, ⟨.polynomial 15, [38, 36, 8], ⟨145, true, (314839/1000000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (314839/1000000)⟩, ⟨245, true, (159933/500000)⟩, ⟨235, true, (393411/1000000)⟩, ⟨14, true, (414619/1000000)⟩, ⟨45, true, (10387/31250)⟩, ⟨236, true, (207411/1000000)⟩, ⟨47, true, (38907/200000)⟩, ⟨246, true, (66933/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [12], ⟨13, true, (357017/1000000)⟩⟩, ⟨.polynomial 18, [1], ⟨134, false, (685161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [30, 15, 16, 55, 60, 3, 51], ⟨247, true, (231499/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [31, 16, 17, 56, 23, 51, 13], ⟨267, true, (66061/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [26, 35, 19, 18, 15, 38, 36], ⟨579, true, (63903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [32, 44, 53, 12, 26, 11, 58], ⟨67, true, (107923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 29, 52, 3, 63, 9, 58], ⟨17, true, (1017/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [5, 43, 47, 23, 49, 7], ⟨157, true, (68467/500000)⟩⟩]
def state21 : List Endpoint := [⟨157, true, (68467/500000)⟩, ⟨17, true, (1017/8000)⟩, ⟨67, true, (107923/1000000)⟩, ⟨579, true, (63903/500000)⟩, ⟨267, true, (66061/500000)⟩, ⟨247, true, (231499/1000000)⟩, ⟨134, false, (685161/1000000)⟩, ⟨13, true, (357017/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [14, 1, 44], ⟨14, true, (20733/50000)⟩⟩, ⟨.polynomial 21, [62, 2, 1], ⟨15, true, (357059/1000000)⟩⟩, ⟨.polynomial 22, [63, 61, 5], ⟨59, true, (156903/500000)⟩⟩, ⟨.polynomial 23, [4, 5, 42], ⟨16, true, (20503/62500)⟩⟩, ⟨.polynomial 25, [59, 8, 43], ⟨126, true, (159061/500000)⟩⟩, ⟨.polynomial 7, [4, 54, 50, 68, 1, 58, 38], ⟨46, true, (73211/500000)⟩⟩, ⟨.polynomial 26, [63, 55, 51, 16, 1, 59, 39], ⟨246, true, (33467/250000)⟩⟩, ⟨.polynomial 8, [19, 55, 53, 14, 68, 59, 40], ⟨47, true, (194603/1000000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (194603/1000000)⟩, ⟨246, true, (33467/250000)⟩, ⟨46, true, (73211/500000)⟩, ⟨126, true, (159061/500000)⟩, ⟨16, true, (20503/62500)⟩, ⟨59, true, (156903/500000)⟩, ⟨15, true, (357059/1000000)⟩, ⟨14, true, (20733/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [18, 53, 57, 65, 64, 60, 40], ⟨236, true, (207413/1000000)⟩⟩, ⟨.polynomial 12, [3, 71, 56], ⟨45, true, (166211/500000)⟩⟩, ⟨.polynomial 31, [2, 11, 54], ⟨14, true, (51841/125000)⟩⟩, ⟨.polynomial 14, [2, 67, 60], ⟨235, true, (393413/1000000)⟩⟩, ⟨.polynomial 32, [5, 68, 59], ⟨245, true, (79967/250000)⟩⟩, ⟨.polynomial 17, [11], ⟨13, true, (357059/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 14, 15, 75, 80, 1, 71], ⟨247, true, (23151/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 15, 16, 76, 43, 71, 10], ⟨267, true, (132123/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (132123/1000000)⟩, ⟨247, true, (23151/100000)⟩, ⟨13, true, (357059/1000000)⟩, ⟨245, true, (79967/250000)⟩, ⟨235, true, (393413/1000000)⟩, ⟨14, true, (51841/125000)⟩, ⟨45, true, (166211/500000)⟩, ⟨236, true, (207413/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [46, 55, 18, 17, 13, 58, 56], ⟨579, true, (127807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [52, 64, 73, 10, 46, 9, 78], ⟨67, true, (26983/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 49, 72, 3, 83, 7, 78], ⟨17, true, (3973/31250)⟩⟩, ⟨.polynomial 20, [11, 0, 63], ⟨14, true, (414739/1000000)⟩⟩, ⟨.polynomial 21, [81, 1, 20], ⟨15, true, (35707/100000)⟩⟩, ⟨.polynomial 22, [82, 80, 4], ⟨59, true, (313807/1000000)⟩⟩, ⟨.polynomial 23, [3, 4, 61], ⟨16, true, (82017/250000)⟩⟩, ⟨.polynomial 33, [7, 77, 61], ⟨269, true, (318123/1000000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (318123/1000000)⟩, ⟨16, true, (82017/250000)⟩, ⟨59, true, (313807/1000000)⟩, ⟨15, true, (35707/100000)⟩, ⟨14, true, (414739/1000000)⟩, ⟨17, true, (3973/31250)⟩, ⟨67, true, (26983/250000)⟩, ⟨579, true, (127807/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨269, true, (318123/1000000)⟩, ⟨16, true, (82017/250000)⟩, ⟨59, true, (313807/1000000)⟩, ⟨15, true, (35707/100000)⟩, ⟨14, true, (414739/1000000)⟩, ⟨17, true, (3973/31250)⟩, ⟨13, true, (357059/1000000)⟩, ⟨245, true, (79967/250000)⟩, ⟨235, true, (393413/1000000)⟩, ⟨45, true, (166211/500000)⟩, ⟨246, true, (33467/250000)⟩, ⟨157, true, (68467/500000)⟩, ⟨134, false, (685161/1000000)⟩, ⟨145, true, (314839/1000000)⟩, ⟨27, true, (20437/200000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 10, 11, 12, 14, 17, 24, 30, 32, 53, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [4, 31, 27, 43, 1, 35, 17], ⟨46, true, (146433/1000000)⟩⟩, ⟨.polynomial 8, [10, 31, 29, 7, 42, 35, 18], ⟨47, true, (9731/50000)⟩⟩, ⟨.polynomial 10, [10, 29, 33, 40, 39, 36, 18], ⟨236, true, (103707/500000)⟩⟩, ⟨.polynomial 12, [2, 45, 32], ⟨45, true, (332433/1000000)⟩⟩, ⟨.polynomial 31, [2, 9, 30], ⟨14, true, (103689/250000)⟩⟩, ⟨.polynomial 14, [2, 42, 36], ⟨235, true, (196707/500000)⟩⟩, ⟨.polynomial 17, [9], ⟨13, true, (35707/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 18, 12, 48, 53, 14, 45], ⟨247, true, (28939/125000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (28939/125000)⟩, ⟨13, true, (35707/100000)⟩, ⟨235, true, (196707/500000)⟩, ⟨14, true, (103689/250000)⟩, ⟨45, true, (332433/1000000)⟩, ⟨236, true, (103707/500000)⟩, ⟨47, true, (9731/50000)⟩, ⟨46, true, (146433/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [27, 37, 45, 18, 22, 6, 49], ⟨67, true, (53967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [27, 24, 45, 1, 54, 4, 49], ⟨17, true, (127139/1000000)⟩⟩, ⟨.polynomial 20, [8, 0, 36], ⟨14, true, (414759/1000000)⟩⟩, ⟨.polynomial 21, [52, 1, 22], ⟨15, true, (357073/1000000)⟩⟩, ⟨.polynomial 23, [2, 3, 34], ⟨16, true, (328073/1000000)⟩⟩, ⟨.polynomial 7, [2, 44, 40, 56, 0, 48, 30], ⟨46, true, (36609/250000)⟩⟩, ⟨.polynomial 8, [10, 44, 42, 7, 55, 48, 31], ⟨47, true, (1557/8000)⟩⟩, ⟨.polynomial 12, [1, 57, 44], ⟨45, true, (83109/250000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (83109/250000)⟩, ⟨47, true, (1557/8000)⟩, ⟨46, true, (36609/250000)⟩, ⟨16, true, (328073/1000000)⟩, ⟨15, true, (357073/1000000)⟩, ⟨14, true, (414759/1000000)⟩, ⟨17, true, (127139/1000000)⟩, ⟨67, true, (53967/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [1, 6, 42], ⟨14, true, (103691/250000)⟩⟩, ⟨.polynomial 17, [5], ⟨13, true, (357073/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 29, 8, 59, 64, 25, 56], ⟨247, true, (231513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 48, 56, 29, 33, 4, 60], ⟨67, true, (21587/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 35, 56, 1, 65, 3, 60], ⟨17, true, (6357/50000)⟩⟩, ⟨.polynomial 21, [62, 0, 32], ⟨15, true, (178537/500000)⟩⟩, ⟨.polynomial 23, [1, 2, 44], ⟨16, true, (13123/40000)⟩⟩, ⟨.polynomial 8, [7, 53, 51, 5, 64, 57, 40], ⟨47, true, (97313/500000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (97313/500000)⟩, ⟨16, true, (13123/40000)⟩, ⟨15, true, (178537/500000)⟩, ⟨17, true, (6357/50000)⟩, ⟨67, true, (21587/200000)⟩, ⟨247, true, (231513/1000000)⟩, ⟨13, true, (357073/1000000)⟩, ⟨14, true, (103691/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨47, true, (97313/500000)⟩, ⟨16, true, (13123/40000)⟩, ⟨15, true, (178537/500000)⟩, ⟨17, true, (6357/50000)⟩, ⟨67, true, (21587/200000)⟩, ⟨13, true, (357073/1000000)⟩, ⟨235, true, (196707/500000)⟩, ⟨269, true, (318123/1000000)⟩, ⟨59, true, (313807/1000000)⟩, ⟨134, false, (685161/1000000)⟩, ⟨145, true, (314839/1000000)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 6, 18, 24, 26, 36, 37, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 60, 61, 63, 64, 65, 68, 69, 71] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [28, 12, 22, 4, 5, 15, 11], ⟨367, true, (4399/31250)⟩⟩, ⟨.polynomial 31, [1, 4, 17], ⟨14, true, (207383/500000)⟩⟩, ⟨.polynomial 35, [21, 1, 15], ⟨357, true, (20423/62500)⟩⟩, ⟨.polynomial 17, [5], ⟨13, true, (178537/500000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (178537/500000)⟩, ⟨357, true, (20423/62500)⟩, ⟨14, true, (207383/500000)⟩, ⟨367, true, (4399/31250)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-178537/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-207383/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-313807/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-196707/500000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((685161/1000000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((685161/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-13123/40000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-6357/50000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-97313/500000),[])]
def factor13 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-20423/62500),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-318123/1000000),[])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((721/1000),[]), (1,[3, 8])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (178537/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((178537/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (207383/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((207383/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (313807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((313807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨134, false, (685161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((685161/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (314839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((314839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (13123/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((13123/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (6357/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((6357/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (97313/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((97313/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (20423/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((20423/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (318123/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((318123/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62957/500000),(224507/500000)), ((124331/1000000),(93907/200000)), ((552561/1000000),(13467/15625)), ((212409/500000),(799277/1000000)), ((552561/1000000),(13467/15625)), ((275489/500000),(174783/200000)), ((92861/200000),(769943/1000000)), ((551691/1000000),(220/251)), ((108647/500000),(508337/1000000)), ((56721/125000),(755177/1000000)), ((91903/125000),1), ((62957/500000),(31657/55000)), ((124331/1000000),(100789/200000)), ((14353/20000),1)]

def box0 : Box := [((31/251),(461729/1000000)), ((31/251),(483081/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(163119/200000)), ((33591/62500),(220/251)), ((538271/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(518469/1000000)), ((81859/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(234553/500000)⟩, ⟨0,5,true,(265447/500000)⟩, ⟨1,0,false,(461729/1000000)⟩, ⟨1,5,true,(538271/1000000)⟩, ⟨2,12,false,(518469/1000000)⟩, ⟨3,1,false,(483081/1000000)⟩, ⟨4,3,false,(163119/200000)⟩, ⟨5,4,true,(33591/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(461729/1000000)), ((31/251),(483081/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(405789/500000)), ((33591/62500),(220/251)), ((538271/1000000),(220/251)), ((435697/1000000),(220/251)), ((531479/1000000),(220/251)), ((168847/1000000),(110777/200000)), ((18447/50000),(77039/100000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(518469/1000000)), ((709437/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(405789/500000)⟩, ⟨7,13,true,(709437/1000000)⟩, ⟨8,6,true,(435697/1000000)⟩, ⟨9,8,true,(168847/1000000)⟩, ⟨10,7,true,(440123/1000000)⟩, ⟨11,9,false,(77039/100000)⟩, ⟨12,9,true,(18447/50000)⟩, ⟨13,7,true,(531479/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(461729/1000000)), ((31/251),(483081/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(405789/500000)), ((33591/62500),(220/251)), ((538271/1000000),(220/251)), ((110407/250000),(156699/200000)), ((531479/1000000),(220/251)), ((43301/200000),(53983/100000)), ((89223/200000),(4809/6250)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(518469/1000000)), ((709437/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(436511/1000000)⟩, ⟨15,8,true,(43301/200000)⟩, ⟨16,6,false,(156699/200000)⟩, ⟨17,8,false,(549727/1000000)⟩, ⟨18,6,true,(110407/250000)⟩, ⟨19,9,false,(4809/6250)⟩, ⟨20,8,false,(53983/100000)⟩, ⟨20,9,true,(89223/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(461729/1000000)), ((123827/1000000),(483081/1000000)), ((33591/62500),(21621/25000)), ((23343/55000),(405789/500000)), ((33591/62500),(21621/25000)), ((538271/1000000),(874551/1000000)), ((115879/250000),(156699/200000)), ((531479/1000000),(220/251)), ((43301/200000),(134121/250000)), ((89223/200000),(4809/6250)), ((702049/1000000),1), ((31/251),(31657/55000)), ((123827/1000000),(518469/1000000)), ((709437/1000000),1)]
def cutGroup3 : List Cut := [⟨21,2,true,(33591/62500)⟩, ⟨22,2,false,(21621/25000)⟩, ⟨23,4,false,(21621/25000)⟩, ⟨24,5,false,(874551/1000000)⟩, ⟨25,12,true,(123827/1000000)⟩, ⟨26,1,true,(123827/1000000)⟩, ⟨27,6,true,(115879/250000)⟩, ⟨27,8,false,(134121/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125503/1000000),(91957/200000)), ((124157/1000000),(483081/1000000)), ((33591/62500),(21621/25000)), ((424573/1000000),(405789/500000)), ((33591/62500),(21621/25000)), ((540269/1000000),(874551/1000000)), ((115879/250000),(156699/200000)), ((531479/1000000),(220/251)), ((43301/200000),(134121/250000)), ((89223/200000),(4809/6250)), ((702049/1000000),1), ((31/251),(31657/55000)), ((123827/1000000),(252999/500000)), ((709437/1000000),1)]
def cutGroup4 : List Cut := [⟨28,3,true,(424573/1000000)⟩, ⟨29,0,true,(125503/1000000)⟩, ⟨30,1,true,(124157/1000000)⟩, ⟨0,0,false,(461673/1000000)⟩, ⟨0,5,true,(538381/1000000)⟩, ⟨1,0,false,(91957/200000)⟩, ⟨1,5,true,(540269/1000000)⟩, ⟨2,12,false,(252999/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125503/1000000),(91957/200000)), ((124157/1000000),(235713/500000)), ((33591/62500),(216109/250000)), ((424573/1000000),(201051/250000)), ((54897/100000),(21621/25000)), ((540269/1000000),(874551/1000000)), ((115879/250000),(156699/200000)), ((531479/1000000),(220/251)), ((43301/200000),(134121/250000)), ((89223/200000),(4809/6250)), ((723607/1000000),1), ((125559/1000000),(31657/55000)), ((124157/1000000),(252999/500000)), ((709437/1000000),1)]
def cutGroup5 : List Cut := [⟨31,12,true,(124157/1000000)⟩, ⟨32,11,true,(125559/1000000)⟩, ⟨3,1,false,(235713/500000)⟩, ⟨33,2,false,(216109/250000)⟩, ⟨33,10,true,(723607/1000000)⟩, ⟨4,3,false,(404929/500000)⟩, ⟨5,4,true,(54897/100000)⟩, ⟨6,3,false,(201051/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125503/1000000),(455709/1000000)), ((124157/1000000),(235713/500000)), ((33591/62500),(216109/250000)), ((424573/1000000),(201051/250000)), ((54897/100000),(21621/25000)), ((108847/200000),(874441/1000000)), ((115879/250000),(156699/200000)), ((68653/125000),(220/251)), ((217157/1000000),(510083/1000000)), ((89223/200000),(757079/1000000)), ((723607/1000000),1), ((125559/1000000),(31657/55000)), ((124157/1000000),(252999/500000)), ((356901/500000),1)]
def cutGroup6 : List Cut := [⟨7,5,false,(874441/1000000)⟩, ⟨7,13,true,(356901/500000)⟩, ⟨8,0,false,(455709/1000000)⟩, ⟨8,5,true,(108847/200000)⟩, ⟨34,8,false,(510083/1000000)⟩, ⟨10,7,true,(68653/125000)⟩, ⟨11,9,false,(757079/1000000)⟩, ⟨15,8,true,(217157/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31407/250000),(455709/1000000)), ((124157/1000000),(235713/500000)), ((54897/100000),(862949/1000000)), ((424573/1000000),(201051/250000)), ((54897/100000),(862949/1000000)), ((108847/200000),(874441/1000000)), ((115879/250000),(771791/1000000)), ((68653/125000),(220/251)), ((217157/1000000),(510083/1000000)), ((452619/1000000),(757079/1000000)), ((723607/1000000),1), ((31407/250000),(31657/55000)), ((124157/1000000),(252999/500000)), ((356901/500000),1)]
def cutGroup7 : List Cut := [⟨16,6,false,(771791/1000000)⟩, ⟨20,9,true,(452619/1000000)⟩, ⟨21,2,true,(54897/100000)⟩, ⟨21,4,false,(216109/250000)⟩, ⟨35,0,true,(31407/250000)⟩, ⟨36,11,true,(31407/250000)⟩, ⟨22,2,false,(862949/1000000)⟩, ⟨23,4,false,(862949/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15737/125000),(455709/1000000)), ((62147/500000),(235713/500000)), ((54897/100000),(862949/1000000)), ((212389/500000),(201051/250000)), ((54897/100000),(862949/1000000)), ((108847/200000),(874119/1000000)), ((58021/125000),(771791/1000000)), ((68653/125000),(220/251)), ((217157/1000000),(510083/1000000)), ((452619/1000000),(757079/1000000)), ((723607/1000000),1), ((31407/250000),(31657/55000)), ((124249/1000000),(100789/200000)), ((356901/500000),1)]
def cutGroup8 : List Cut := [⟨24,5,false,(874119/1000000)⟩, ⟨25,12,true,(124249/1000000)⟩, ⟨26,1,true,(124249/1000000)⟩, ⟨27,6,true,(58021/125000)⟩, ⟨28,3,true,(212389/500000)⟩, ⟨29,0,true,(15737/125000)⟩, ⟨30,1,true,(62147/500000)⟩, ⟨2,12,false,(100789/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15737/125000),(455709/1000000)), ((62147/500000),(93907/200000)), ((54897/100000),(862893/1000000)), ((212389/500000),(799277/1000000)), ((552561/1000000),(862949/1000000)), ((108847/200000),(874119/1000000)), ((58021/125000),(771791/1000000)), ((68653/125000),(220/251)), ((217157/1000000),(510083/1000000)), ((452619/1000000),(757079/1000000)), ((91903/125000),1), ((7869/62500),(31657/55000)), ((62147/500000),(100789/200000)), ((356901/500000),1)]
def cutGroup9 : List Cut := [⟨31,12,true,(62147/500000)⟩, ⟨32,11,true,(7869/62500)⟩, ⟨3,1,false,(93907/200000)⟩, ⟨33,2,false,(862893/1000000)⟩, ⟨33,10,true,(91903/125000)⟩, ⟨4,3,false,(160189/200000)⟩, ⟨5,4,true,(552561/1000000)⟩, ⟨6,3,false,(799277/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((15737/125000),(224507/500000)), ((62147/500000),(93907/200000)), ((54897/100000),(862893/1000000)), ((212389/500000),(799277/1000000)), ((552561/1000000),(862949/1000000)), ((275489/500000),(54631/62500)), ((58021/125000),(771791/1000000)), ((551691/1000000),(220/251)), ((108647/500000),(508337/1000000)), ((452619/1000000),(755177/1000000)), ((91903/125000),1), ((7869/62500),(31657/55000)), ((62147/500000),(100789/200000)), ((14353/20000),1)]
def cutGroup10 : List Cut := [⟨7,5,false,(54631/62500)⟩, ⟨7,13,true,(14353/20000)⟩, ⟨8,0,false,(224507/500000)⟩, ⟨8,5,true,(275489/500000)⟩, ⟨34,8,false,(508337/1000000)⟩, ⟨10,7,true,(551691/1000000)⟩, ⟨11,9,false,(755177/1000000)⟩, ⟨15,8,true,(108647/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((62957/500000),(224507/500000)), ((62147/500000),(93907/200000)), ((552561/1000000),(13467/15625)), ((212389/500000),(799277/1000000)), ((552561/1000000),(13467/15625)), ((275489/500000),(54631/62500)), ((58021/125000),(769943/1000000)), ((551691/1000000),(220/251)), ((108647/500000),(508337/1000000)), ((56721/125000),(755177/1000000)), ((91903/125000),1), ((62957/500000),(31657/55000)), ((62147/500000),(100789/200000)), ((14353/20000),1)]
def cutGroup11 : List Cut := [⟨16,6,false,(769943/1000000)⟩, ⟨20,9,true,(56721/125000)⟩, ⟨21,2,true,(552561/1000000)⟩, ⟨21,4,false,(862893/1000000)⟩, ⟨35,0,true,(62957/500000)⟩, ⟨36,11,true,(62957/500000)⟩, ⟨22,2,false,(13467/15625)⟩, ⟨23,4,false,(13467/15625)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,5,false,(174783/200000)⟩, ⟨25,12,true,(124331/1000000)⟩, ⟨26,1,true,(124331/1000000)⟩, ⟨27,6,true,(92861/200000)⟩, ⟨28,3,true,(212409/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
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
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  exact coordinate_bounds p hbox hs hstate28


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (6,0,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-265214751067/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10019492311/100000000000))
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
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((58391731/1760000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((334641175523/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((6584823249/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-9042340713/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-50893531647/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1475447127/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((34578358737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((222755123839/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-77243131833/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-691/15625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-698385306539/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb14 := (Bracket.fact (6,0,5) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb15 := (Bracket.fact (6,0,9) false) :: tb14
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
  have hf21 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb22 := (Bracket.fact (7,9,4) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨459, false, (231612716787/500000000000)⟩, ⟨457, false, (111550015023/250000000000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨259, false, (737557/1000000)⟩, ⟨125, false, (162483634399/200000000000)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737557/1000000)⟩, ⟨235, false, (737557/1000000)⟩, ⟨59, false, (322344123951/500000000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨13, false, (10073329467/15625000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨25, false, (322853494971/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (106432817367/500000000000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (18013815447/50000000000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (265214751067/1000000000000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (111399779957/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (231612716787/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((231612716787/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (111550015023/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((111550015023/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (871496547/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((871496547/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (13467/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((13467/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (737557/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((737557/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (162483634399/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((162483634399/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875669/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875669/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (737557/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((737557/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (737557/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((737557/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (322344123951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((322344123951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (10073329467/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((10073329467/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (748001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((748001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (10073329467/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((10073329467/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13467/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13467/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (322853494971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((322853494971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (106432817367/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-106432817367/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (691003453/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-691003453/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (2158/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-2158/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (18013815447/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-18013815447/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (1229353661/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1229353661/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,6) true (265214751067/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-265214751067/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (552561/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-552561/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (36384586643/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-36384586643/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (111399779957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-111399779957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (8912557611/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-8912557611/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (20384629153/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-20384629153/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C14.terms (by simpa [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.2
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 31, 21], ⟨136, false, (42243/62500)⟩⟩, ⟨.polynomial 1, [65, 55, 62, 58, 16], ⟨13, true, (14971/125000)⟩⟩, ⟨.polynomial 2, [66, 34, 0, 47, 16], ⟨123, true, (56827/500000)⟩⟩, ⟨.polynomial 3, [44, 34, 43, 35, 12], ⟨156, true, (26587/200000)⟩⟩, ⟨.polynomial 4, [36, 21, 34, 0, 3], ⟨157, true, (113783/1000000)⟩⟩, ⟨.polynomial 5, [50, 54, 37, 64, 2, 57, 10], ⟨37, true, (15549/125000)⟩⟩, ⟨.polynomial 6, [49, 55, 35, 65, 48, 58, 11], ⟨47, true, (120167/1000000)⟩⟩, ⟨.polynomial 7, [62, 38, 31, 64, 57, 43, 10], ⟨46, true, (26887/200000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (26887/200000)⟩, ⟨47, true, (120167/1000000)⟩, ⟨37, true, (15549/125000)⟩, ⟨157, true, (113783/1000000)⟩, ⟨156, true, (26587/200000)⟩, ⟨123, true, (56827/500000)⟩, ⟨13, true, (14971/125000)⟩, ⟨136, false, (42243/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 32, 39, 50, 48, 43, 10], ⟨236, true, (202251/1000000)⟩⟩, ⟨.polynomial 9, [1, 62, 37], ⟨45, true, (64087/200000)⟩⟩, ⟨.polynomial 10, [62, 59, 5], ⟨15, true, (299783/1000000)⟩⟩, ⟨.polynomial 11, [2, 51, 42], ⟨235, true, (388251/1000000)⟩⟩, ⟨.polynomial 12, [40, 36, 8], ⟨145, true, (63787/200000)⟩⟩, ⟨.polynomial 13, [40, 13], ⟨479, true, (30533/200000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (299783/1000000)⟩⟩, ⟨.polynomial 15, [2], ⟨134, false, (136213/200000)⟩⟩]
def state1 : List Endpoint := [⟨134, false, (136213/200000)⟩, ⟨13, true, (299783/1000000)⟩, ⟨479, true, (30533/200000)⟩, ⟨145, true, (63787/200000)⟩, ⟨235, true, (388251/1000000)⟩, ⟨15, true, (299783/1000000)⟩, ⟨45, true, (64087/200000)⟩, ⟨236, true, (202251/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [31, 48, 70, 73, 30, 28], ⟨16, false, (575129/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [30, 41, 67, 11, 69, 43, 38], ⟨579, true, (929/8000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [29, 0, 65, 71, 79, 59, 57], ⟨267, true, (24629/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [2, 37, 67, 69, 71, 40, 38], ⟨579, true, (30769/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [30, 52, 61, 12, 80, 15, 73], ⟨67, true, (48479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,9, false⟩, [31, 53, 62, 13, 30, 26], ⟨269, false, (644557/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 39, 60, 3, 84, 73, 71], ⟨17, true, (119837/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (119837/1000000)⟩, ⟨269, false, (644557/1000000)⟩, ⟨67, true, (48479/500000)⟩, ⟨579, true, (30769/250000)⟩, ⟨267, true, (24629/200000)⟩, ⟨579, true, (929/8000)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨17, true, (119837/1000000)⟩, ⟨67, true, (48479/500000)⟩, ⟨579, true, (30769/250000)⟩, ⟨267, true, (24629/200000)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (136213/200000)⟩, ⟨13, true, (299783/1000000)⟩, ⟨479, true, (30533/200000)⟩, ⟨145, true, (63787/200000)⟩, ⟨235, true, (388251/1000000)⟩, ⟨45, true, (64087/200000)⟩, ⟨47, true, (120167/1000000)⟩, ⟨457, false, (111550015023/250000000000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨259, false, (737557/1000000)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (106432817367/500000000000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 17, 25, 26, 27, 28, 30, 31, 33, 35, 36, 38, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 68, 70, 72, 76, 77, 81, 82, 85, 86, 87, 88] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [6, 28, 33, 37, 54, 53, 51], ⟨27, true, (102569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 29, 34, 38, 36, 10], ⟨157, true, (138317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [15, 27, 29, 34, 55, 54, 1], ⟨26, true, (65477/500000)⟩⟩, ⟨.polynomial 17, [15, 3, 31], ⟨14, true, (83251/250000)⟩⟩, ⟨.polynomial 18, [51, 4, 2], ⟨15, true, (175577/500000)⟩⟩, ⟨.polynomial 19, [52, 50, 7], ⟨59, true, (77269/250000)⟩⟩, ⟨.polynomial 20, [6, 7, 29], ⟨16, true, (61959/200000)⟩⟩, ⟨.polynomial 21, [48, 10, 30], ⟨126, true, (61829/200000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (61829/200000)⟩, ⟨16, true, (61959/200000)⟩, ⟨59, true, (77269/250000)⟩, ⟨15, true, (175577/500000)⟩, ⟨14, true, (83251/250000)⟩, ⟨26, true, (65477/500000)⟩, ⟨157, true, (138317/1000000)⟩, ⟨27, true, (102569/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 2, [62, 43, 15, 18, 30], ⟨123, true, (104963/500000)⟩⟩, ⟨.polynomial 22, [0, 37, 52, 42, 15], ⟨127, true, (95813/1000000)⟩⟩, ⟨.polynomial 7, [6, 44, 39, 59, 3, 49, 25], ⟨46, true, (145197/1000000)⟩⟩, ⟨.polynomial 23, [54, 45, 40, 21, 3, 50, 26], ⟨246, true, (36123/250000)⟩⟩, ⟨.polynomial 24, [23, 45, 43, 19, 59, 50, 27], ⟨47, true, (179337/1000000)⟩⟩, ⟨.polynomial 25, [65, 41, 60, 56, 12, 22, 34], ⟨257, true, (63517/500000)⟩⟩, ⟨.polynomial 8, [24, 43, 48, 57, 56, 52, 28], ⟨236, true, (55117/250000)⟩⟩, ⟨.polynomial 9, [4, 63, 47], ⟨45, true, (331197/1000000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (331197/1000000)⟩, ⟨236, true, (55117/250000)⟩, ⟨257, true, (63517/500000)⟩, ⟨47, true, (179337/1000000)⟩, ⟨246, true, (36123/250000)⟩, ⟨46, true, (145197/1000000)⟩, ⟨127, true, (95813/1000000)⟩, ⟨123, true, (104963/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 11, [1, 58, 50], ⟨235, true, (101617/250000)⟩⟩, ⟨.polynomial 26, [3, 7, 15], ⟨125, true, (90291/250000)⟩⟩, ⟨.polynomial 27, [8, 21, 41], ⟨126, true, (155979/500000)⟩⟩, ⟨.polynomial 14, [14], ⟨13, true, (175577/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 18, 20, 67, 17, 62, 1], ⟨267, true, (16591/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [25, 44, 22, 21, 15, 47, 45], ⟨579, true, (6397/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 56, 64, 7, 4, 57], ⟨156, true, (133047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 55, 65, 11, 22, 10, 70], ⟨67, true, (52963/500000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (52963/500000)⟩, ⟨156, true, (133047/1000000)⟩, ⟨579, true, (6397/50000)⟩, ⟨267, true, (16591/125000)⟩, ⟨13, true, (175577/500000)⟩, ⟨126, true, (155979/500000)⟩, ⟨125, true, (90291/250000)⟩, ⟨235, true, (101617/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [40, 2, 64, 10, 75, 19, 70], ⟨17, true, (125551/1000000)⟩⟩, ⟨.polynomial 17, [12, 0, 53], ⟨14, true, (6217/15625)⟩⟩, ⟨.polynomial 19, [73, 71, 4], ⟨59, true, (15697/50000)⟩⟩, ⟨.polynomial 20, [2, 3, 50], ⟨16, true, (324477/1000000)⟩⟩, ⟨.polynomial 21, [18, 7, 51], ⟨126, true, (321541/1000000)⟩⟩, ⟨.polynomial 28, [61, 58, 6], ⟨145, true, (319047/1000000)⟩⟩, ⟨.polynomial 2, [84, 65, 10, 13, 52], ⟨123, true, (240489/1000000)⟩⟩, ⟨.polynomial 22, [0, 59, 74, 64, 37], ⟨127, true, (49993/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (49993/500000)⟩, ⟨123, true, (240489/1000000)⟩, ⟨145, true, (319047/1000000)⟩, ⟨126, true, (321541/1000000)⟩, ⟨16, true, (324477/1000000)⟩, ⟨59, true, (15697/50000)⟩, ⟨14, true, (6217/15625)⟩, ⟨17, true, (125551/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [67, 60, 65, 2, 38], ⟨157, true, (34583/250000)⟩⟩, ⟨.polynomial 7, [7, 67, 62, 82, 5, 72, 48], ⟨46, true, (154551/1000000)⟩⟩, ⟨.polynomial 23, [77, 68, 63, 17, 5, 73, 49], ⟨246, true, (37111/250000)⟩⟩, ⟨.polynomial 24, [19, 68, 66, 15, 82, 73, 50], ⟨47, true, (197127/1000000)⟩⟩, ⟨.polynomial 25, [88, 64, 83, 79, 35, 6, 57], ⟨257, true, (2541/20000)⟩⟩, ⟨.polynomial 8, [20, 66, 71, 80, 79, 75, 51], ⟨236, true, (44701/200000)⟩⟩, ⟨.polynomial 9, [4, 86, 70], ⟨45, true, (340551/1000000)⟩⟩, ⟨.polynomial 30, [3, 14, 67], ⟨14, true, (207839/500000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (207839/500000)⟩, ⟨45, true, (340551/1000000)⟩, ⟨236, true, (44701/200000)⟩, ⟨257, true, (2541/20000)⟩, ⟨47, true, (197127/1000000)⟩, ⟨246, true, (37111/250000)⟩, ⟨46, true, (154551/1000000)⟩, ⟨157, true, (34583/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨14, true, (207839/500000)⟩, ⟨45, true, (340551/1000000)⟩, ⟨236, true, (44701/200000)⟩, ⟨257, true, (2541/20000)⟩, ⟨47, true, (197127/1000000)⟩, ⟨246, true, (37111/250000)⟩, ⟨157, true, (34583/250000)⟩, ⟨127, true, (49993/500000)⟩, ⟨123, true, (240489/1000000)⟩, ⟨145, true, (319047/1000000)⟩, ⟨59, true, (15697/50000)⟩, ⟨17, true, (125551/1000000)⟩, ⟨67, true, (52963/500000)⟩, ⟨267, true, (16591/125000)⟩, ⟨26, true, (65477/500000)⟩, ⟨27, true, (102569/1000000)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨457, false, (111550015023/250000000000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 16, 19, 37, 39, 44, 45, 48, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [50, 11, 6], ⟨15, true, (356883/1000000)⟩⟩, ⟨.polynomial 11, [3, 46, 40], ⟨235, true, (81901/200000)⟩⟩, ⟨.polynomial 31, [7, 47, 39], ⟨245, true, (83611/250000)⟩⟩, ⟨.polynomial 26, [6, 10, 9], ⟨125, true, (45671/125000)⟩⟩, ⟨.polynomial 27, [11, 17, 32], ⟨126, true, (162857/500000)⟩⟩, ⟨.polynomial 14, [4], ⟨13, true, (356883/1000000)⟩⟩, ⟨.polynomial 15, [15], ⟨134, false, (680953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [32, 13, 18, 57, 63, 4, 53], ⟨247, true, (243861/1000000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (243861/1000000)⟩, ⟨134, false, (680953/1000000)⟩, ⟨13, true, (356883/1000000)⟩, ⟨126, true, (162857/500000)⟩, ⟨125, true, (45671/125000)⟩, ⟨245, true, (83611/250000)⟩, ⟨235, true, (81901/200000)⟩, ⟨15, true, (356883/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 14, 19, 58, 22, 53, 3], ⟨267, true, (134713/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [34, 15, 20, 59, 62, 52, 51], ⟨347, true, (42961/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [26, 38, 22, 21, 20, 41, 39], ⟨579, true, (64363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [35, 50, 56, 13, 7, 51], ⟨156, true, (133577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [35, 49, 57, 17, 27, 16, 62], ⟨67, true, (27081/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 31, 57, 5, 67, 13, 62], ⟨17, true, (127269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 47, 52, 4, 71, 70, 68], ⟨27, true, (10257/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [8, 48, 53, 5, 23, 61], ⟨127, true, (100003/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (100003/1000000)⟩, ⟨27, true, (10257/100000)⟩, ⟨17, true, (127269/1000000)⟩, ⟨67, true, (27081/250000)⟩, ⟨156, true, (133577/1000000)⟩, ⟨579, true, (64363/500000)⟩, ⟨347, true, (42961/200000)⟩, ⟨267, true, (134713/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 49, 54, 6, 56, 25], ⟨157, true, (27671/200000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [36, 47, 49, 54, 73, 72, 2], ⟨26, true, (26191/200000)⟩⟩, ⟨.polynomial 17, [22, 4, 51], ⟨14, true, (104349/250000)⟩⟩, ⟨.polynomial 19, [69, 67, 8], ⟨59, true, (157363/500000)⟩⟩, ⟨.polynomial 20, [6, 7, 48], ⟨16, true, (328593/1000000)⟩⟩, ⟨.polynomial 32, [24, 5, 4], ⟨125, true, (11419/31250)⟩⟩, ⟨.polynomial 21, [6, 13, 50], ⟨126, true, (81929/250000)⟩⟩, ⟨.polynomial 28, [60, 57, 11], ⟨145, true, (319577/1000000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (319577/1000000)⟩, ⟨126, true, (81929/250000)⟩, ⟨125, true, (11419/31250)⟩, ⟨16, true, (328593/1000000)⟩, ⟨59, true, (157363/500000)⟩, ⟨14, true, (104349/250000)⟩, ⟨26, true, (26191/200000)⟩, ⟨157, true, (27671/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [81, 64, 18, 22, 51], ⟨123, true, (7639/31250)⟩⟩, ⟨.polynomial 3, [3, 64, 70, 65, 49], ⟨156, true, (66791/500000)⟩⟩, ⟨.polynomial 22, [1, 59, 72, 64, 19], ⟨127, true, (100543/1000000)⟩⟩, ⟨.polynomial 29, [67, 60, 65, 3, 20], ⟨157, true, (138427/1000000)⟩⟩, ⟨.polynomial 7, [9, 67, 62, 80, 7, 71, 49], ⟨46, true, (31463/200000)⟩⟩, ⟨.polynomial 23, [75, 68, 63, 27, 6, 72, 50], ⟨246, true, (149761/1000000)⟩⟩, ⟨.polynomial 24, [31, 68, 66, 24, 80, 72, 51], ⟨47, true, (199991/1000000)⟩⟩, ⟨.polynomial 25, [86, 64, 81, 77, 16, 7, 57], ⟨257, true, (127123/1000000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (127123/1000000)⟩, ⟨47, true, (199991/1000000)⟩, ⟨246, true, (149761/1000000)⟩, ⟨46, true, (31463/200000)⟩, ⟨157, true, (138427/1000000)⟩, ⟨127, true, (100543/1000000)⟩, ⟨156, true, (66791/500000)⟩, ⟨123, true, (7639/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨257, true, (127123/1000000)⟩, ⟨47, true, (199991/1000000)⟩, ⟨246, true, (149761/1000000)⟩, ⟨46, true, (31463/200000)⟩, ⟨157, true, (138427/1000000)⟩, ⟨127, true, (100543/1000000)⟩, ⟨156, true, (66791/500000)⟩, ⟨123, true, (7639/31250)⟩, ⟨59, true, (157363/500000)⟩, ⟨26, true, (26191/200000)⟩, ⟨27, true, (10257/100000)⟩, ⟨17, true, (127269/1000000)⟩, ⟨67, true, (27081/250000)⟩, ⟨267, true, (134713/1000000)⟩, ⟨235, true, (81901/200000)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨457, false, (111550015023/250000000000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 17, 18, 19, 23, 30, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [14, 33, 38, 45, 44, 41, 19], ⟨236, true, (56003/250000)⟩⟩, ⟨.polynomial 9, [4, 51, 37], ⟨45, true, (68663/200000)⟩⟩, ⟨.polynomial 30, [3, 13, 34], ⟨14, true, (21013/50000)⟩⟩, ⟨.polynomial 10, [52, 14, 7], ⟨15, true, (44837/125000)⟩⟩, ⟨.polynomial 11, [3, 48, 42], ⟨235, true, (102503/250000)⟩⟩, ⟨.polynomial 31, [7, 49, 41], ⟨245, true, (335761/1000000)⟩⟩, ⟨.polynomial 26, [6, 11, 10], ⟨125, true, (366093/1000000)⟩⟩, ⟨.polynomial 27, [12, 20, 34], ⟨126, true, (5129/15625)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (5129/15625)⟩, ⟨125, true, (366093/1000000)⟩, ⟨245, true, (335761/1000000)⟩, ⟨235, true, (102503/250000)⟩, ⟨15, true, (44837/125000)⟩, ⟨14, true, (21013/50000)⟩, ⟨45, true, (68663/200000)⟩, ⟨236, true, (56003/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [44, 41, 14], ⟨145, true, (159791/500000)⟩⟩, ⟨.polynomial 14, [5], ⟨13, true, (44837/125000)⟩⟩, ⟨.polynomial 15, [1], ⟨134, false, (340209/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [35, 15, 22, 60, 66, 5, 56], ⟨247, true, (244577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 16, 23, 61, 21, 56, 4], ⟨267, true, (67543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 17, 24, 62, 65, 55, 54], ⟨347, true, (53707/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [29, 41, 26, 25, 22, 44, 42], ⟨579, true, (128853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [38, 53, 59, 14, 8, 54], ⟨156, true, (133669/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (133669/1000000)⟩, ⟨579, true, (128853/1000000)⟩, ⟨347, true, (53707/250000)⟩, ⟨267, true, (67543/500000)⟩, ⟨247, true, (244577/1000000)⟩, ⟨134, false, (340209/500000)⟩, ⟨13, true, (44837/125000)⟩, ⟨145, true, (159791/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 52, 60, 18, 26, 17, 65], ⟨67, true, (10871/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 34, 60, 5, 70, 14, 65], ⟨17, true, (31939/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 50, 55, 4, 74, 73, 71], ⟨27, true, (51289/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [8, 51, 56, 5, 26, 64], ⟨127, true, (50311/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 52, 57, 6, 59, 11], ⟨157, true, (138537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [39, 50, 52, 57, 76, 75, 2], ⟨26, true, (130959/1000000)⟩⟩, ⟨.polynomial 17, [23, 4, 54], ⟨14, true, (420747/1000000)⟩⟩, ⟨.polynomial 19, [72, 70, 8], ⟨59, true, (314853/1000000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (314853/1000000)⟩, ⟨14, true, (420747/1000000)⟩, ⟨26, true, (130959/1000000)⟩, ⟨157, true, (138537/1000000)⟩, ⟨127, true, (50311/500000)⟩, ⟨27, true, (51289/500000)⟩, ⟨17, true, (31939/250000)⟩, ⟨67, true, (10871/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [6, 7, 51], ⟨16, true, (164733/500000)⟩⟩, ⟨.polynomial 32, [25, 5, 4], ⟨125, true, (183141/500000)⟩⟩, ⟨.polynomial 21, [6, 13, 53], ⟨126, true, (82177/250000)⟩⟩, ⟨.polynomial 28, [63, 60, 11], ⟨145, true, (319669/1000000)⟩⟩, ⟨.polynomial 2, [84, 67, 18, 23, 54], ⟨123, true, (245521/1000000)⟩⟩, ⟨.polynomial 3, [3, 67, 73, 68, 52], ⟨156, true, (133693/1000000)⟩⟩, ⟨.polynomial 22, [1, 62, 75, 67, 19], ⟨127, true, (100769/1000000)⟩⟩, ⟨.polynomial 29, [70, 63, 68, 3, 20], ⟨157, true, (34637/250000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (34637/250000)⟩, ⟨127, true, (100769/1000000)⟩, ⟨156, true, (133693/1000000)⟩, ⟨123, true, (245521/1000000)⟩, ⟨145, true, (319669/1000000)⟩, ⟨126, true, (82177/250000)⟩, ⟨125, true, (183141/500000)⟩, ⟨16, true, (164733/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 7, [9, 70, 65, 83, 7, 74, 52], ⟨46, true, (157817/1000000)⟩⟩, ⟨.polynomial 23, [78, 71, 66, 28, 6, 75, 53], ⟨246, true, (74987/500000)⟩⟩, ⟨.polynomial 24, [32, 71, 69, 24, 83, 75, 54], ⟨47, true, (50219/250000)⟩⟩, ⟨.polynomial 25, [89, 67, 84, 80, 16, 7, 60], ⟨257, true, (127139/1000000)⟩⟩, ⟨.polynomial 8, [31, 69, 74, 81, 80, 77, 55], ⟨236, true, (7003/31250)⟩⟩, ⟨.polynomial 9, [4, 87, 73], ⟨45, true, (343817/1000000)⟩⟩, ⟨.polynomial 30, [3, 20, 70], ⟨14, true, (6588/15625)⟩⟩, ⟨.polynomial 10, [88, 21, 7], ⟨15, true, (44913/125000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (44913/125000)⟩, ⟨14, true, (6588/15625)⟩, ⟨45, true, (343817/1000000)⟩, ⟨236, true, (7003/31250)⟩, ⟨257, true, (127139/1000000)⟩, ⟨47, true, (50219/250000)⟩, ⟨246, true, (74987/500000)⟩, ⟨46, true, (157817/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨15, true, (44913/125000)⟩, ⟨14, true, (6588/15625)⟩, ⟨45, true, (343817/1000000)⟩, ⟨236, true, (7003/31250)⟩, ⟨257, true, (127139/1000000)⟩, ⟨47, true, (50219/250000)⟩, ⟨246, true, (74987/500000)⟩, ⟨157, true, (34637/250000)⟩, ⟨127, true, (100769/1000000)⟩, ⟨156, true, (133693/1000000)⟩, ⟨123, true, (245521/1000000)⟩, ⟨59, true, (314853/1000000)⟩, ⟨26, true, (130959/1000000)⟩, ⟨27, true, (51289/500000)⟩, ⟨17, true, (31939/250000)⟩, ⟨67, true, (10871/100000)⟩, ⟨267, true, (67543/500000)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨457, false, (111550015023/250000000000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 16, 18, 21, 22, 23, 27, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [3, 46, 40], ⟨235, true, (25631/62500)⟩⟩, ⟨.polynomial 31, [7, 47, 39], ⟨245, true, (167987/500000)⟩⟩, ⟨.polynomial 26, [6, 10, 9], ⟨125, true, (45807/125000)⟩⟩, ⟨.polynomial 27, [11, 19, 32], ⟨126, true, (65771/200000)⟩⟩, ⟨.polynomial 12, [42, 39, 13], ⟨145, true, (319693/1000000)⟩⟩, ⟨.polynomial 14, [5], ⟨13, true, (44913/125000)⟩⟩, ⟨.polynomial 15, [1], ⟨134, false, (680307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [33, 14, 21, 58, 64, 5, 54], ⟨247, true, (979/4000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (979/4000)⟩, ⟨134, false, (680307/1000000)⟩, ⟨13, true, (44913/125000)⟩, ⟨145, true, (319693/1000000)⟩, ⟨126, true, (65771/200000)⟩, ⟨125, true, (45807/125000)⟩, ⟨245, true, (167987/500000)⟩, ⟨235, true, (25631/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [34, 15, 22, 59, 20, 54, 4], ⟨267, true, (6759/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [35, 16, 23, 60, 63, 53, 52], ⟨347, true, (214857/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [27, 39, 25, 24, 21, 42, 40], ⟨579, true, (64437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [36, 51, 57, 14, 8, 52], ⟨156, true, (66857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [36, 50, 58, 18, 25, 17, 63], ⟨67, true, (10883/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [36, 32, 58, 5, 68, 14, 63], ⟨17, true, (63951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 48, 53, 4, 72, 71, 69], ⟨27, true, (102579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [8, 49, 54, 5, 25, 62], ⟨127, true, (20157/200000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (20157/200000)⟩, ⟨27, true, (102579/1000000)⟩, ⟨17, true, (63951/500000)⟩, ⟨67, true, (10883/100000)⟩, ⟨156, true, (66857/500000)⟩, ⟨579, true, (64437/500000)⟩, ⟨347, true, (214857/1000000)⟩, ⟨267, true, (6759/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 50, 55, 6, 57, 11], ⟨157, true, (69287/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [37, 48, 50, 55, 74, 73, 2], ⟨26, true, (1637/12500)⟩⟩, ⟨.polynomial 17, [23, 4, 52], ⟨14, true, (210889/500000)⟩⟩, ⟨.polynomial 19, [70, 68, 8], ⟨59, true, (157437/500000)⟩⟩, ⟨.polynomial 20, [6, 7, 49], ⟨16, true, (82433/250000)⟩⟩, ⟨.polynomial 32, [25, 5, 4], ⟨125, true, (183249/500000)⟩⟩, ⟨.polynomial 21, [6, 13, 51], ⟨126, true, (65793/200000)⟩⟩, ⟨.polynomial 28, [61, 58, 11], ⟨145, true, (159857/500000)⟩⟩]
def state19 : List Endpoint := [⟨145, true, (159857/500000)⟩, ⟨126, true, (65793/200000)⟩, ⟨125, true, (183249/500000)⟩, ⟨16, true, (82433/250000)⟩, ⟨59, true, (157437/500000)⟩, ⟨14, true, (210889/500000)⟩, ⟨26, true, (1637/12500)⟩, ⟨157, true, (69287/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [82, 65, 18, 23, 52], ⟨123, true, (49169/200000)⟩⟩, ⟨.polynomial 3, [3, 65, 71, 66, 50], ⟨156, true, (3343/25000)⟩⟩, ⟨.polynomial 22, [1, 60, 73, 65, 19], ⟨127, true, (10083/100000)⟩⟩, ⟨.polynomial 29, [68, 61, 66, 3, 20], ⟨157, true, (138577/1000000)⟩⟩, ⟨.polynomial 7, [9, 68, 63, 81, 7, 72, 50], ⟨46, true, (157971/1000000)⟩⟩, ⟨.polynomial 23, [76, 69, 64, 28, 6, 73, 51], ⟨246, true, (6001/40000)⟩⟩, ⟨.polynomial 24, [32, 69, 67, 24, 81, 73, 52], ⟨47, true, (201127/1000000)⟩⟩, ⟨.polynomial 25, [87, 65, 82, 78, 16, 7, 58], ⟨257, true, (25429/200000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (25429/200000)⟩, ⟨47, true, (201127/1000000)⟩, ⟨246, true, (6001/40000)⟩, ⟨46, true, (157971/1000000)⟩, ⟨157, true, (138577/1000000)⟩, ⟨127, true, (10083/100000)⟩, ⟨156, true, (3343/25000)⟩, ⟨123, true, (49169/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨257, true, (25429/200000)⟩, ⟨47, true, (201127/1000000)⟩, ⟨246, true, (6001/40000)⟩, ⟨46, true, (157971/1000000)⟩, ⟨157, true, (138577/1000000)⟩, ⟨127, true, (10083/100000)⟩, ⟨156, true, (3343/25000)⟩, ⟨123, true, (49169/200000)⟩, ⟨59, true, (157437/500000)⟩, ⟨26, true, (1637/12500)⟩, ⟨27, true, (102579/1000000)⟩, ⟨17, true, (63951/500000)⟩, ⟨67, true, (10883/100000)⟩, ⟨267, true, (6759/50000)⟩, ⟨235, true, (25631/62500)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨457, false, (111550015023/250000000000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 17, 18, 19, 23, 31, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 8, [14, 33, 38, 45, 44, 41, 19], ⟨236, true, (22411/100000)⟩⟩, ⟨.polynomial 9, [4, 51, 37], ⟨45, true, (343971/1000000)⟩⟩, ⟨.polynomial 30, [3, 13, 34], ⟨14, true, (422029/1000000)⟩⟩, ⟨.polynomial 10, [52, 14, 7], ⟨15, true, (359479/1000000)⟩⟩, ⟨.polynomial 11, [3, 48, 42], ⟨235, true, (41011/100000)⟩⟩, ⟨.polynomial 31, [7, 49, 41], ⟨245, true, (13441/40000)⟩⟩, ⟨.polynomial 26, [6, 11, 10], ⟨125, true, (45819/125000)⟩⟩, ⟨.polynomial 27, [12, 20, 34], ⟨126, true, (32901/100000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (32901/100000)⟩, ⟨125, true, (45819/125000)⟩, ⟨245, true, (13441/40000)⟩, ⟨235, true, (41011/100000)⟩, ⟨15, true, (359479/1000000)⟩, ⟨14, true, (422029/1000000)⟩, ⟨45, true, (343971/1000000)⟩, ⟨236, true, (22411/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [44, 41, 14], ⟨145, true, (7993/25000)⟩⟩, ⟨.polynomial 14, [5], ⟨13, true, (359479/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨134, false, (17007/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [35, 15, 22, 60, 66, 5, 56], ⟨247, true, (244799/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 16, 23, 61, 21, 56, 4], ⟨267, true, (27041/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 17, 24, 62, 65, 55, 54], ⟨347, true, (13429/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [29, 41, 26, 25, 22, 44, 42], ⟨579, true, (128877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [38, 53, 59, 14, 8, 54], ⟨156, true, (133727/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (133727/1000000)⟩, ⟨579, true, (128877/1000000)⟩, ⟨347, true, (13429/62500)⟩, ⟨267, true, (27041/200000)⟩, ⟨247, true, (244799/1000000)⟩, ⟨134, false, (17007/25000)⟩, ⟨13, true, (359479/1000000)⟩, ⟨145, true, (7993/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 52, 60, 18, 26, 17, 65], ⟨67, true, (1701/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 34, 60, 5, 70, 14, 65], ⟨17, true, (15993/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 50, 55, 4, 74, 73, 71], ⟨27, true, (5129/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [8, 51, 56, 5, 26, 64], ⟨127, true, (50417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 52, 57, 6, 59, 11], ⟨157, true, (17323/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [39, 50, 52, 57, 76, 75, 2], ⟨26, true, (130961/1000000)⟩⟩, ⟨.polynomial 17, [23, 4, 54], ⟨14, true, (422071/1000000)⟩⟩, ⟨.polynomial 19, [72, 70, 8], ⟨59, true, (314877/1000000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (314877/1000000)⟩, ⟨14, true, (422071/1000000)⟩, ⟨26, true, (130961/1000000)⟩, ⟨157, true, (17323/125000)⟩, ⟨127, true, (50417/500000)⟩, ⟨27, true, (5129/50000)⟩, ⟨17, true, (15993/125000)⟩, ⟨67, true, (1701/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [6, 7, 51], ⟨16, true, (20613/62500)⟩⟩, ⟨.polynomial 32, [25, 5, 4], ⟨125, true, (366563/1000000)⟩⟩, ⟨.polynomial 21, [6, 13, 53], ⟨126, true, (329039/1000000)⟩⟩, ⟨.polynomial 28, [63, 60, 11], ⟨145, true, (319727/1000000)⟩⟩, ⟨.polynomial 2, [84, 67, 18, 23, 54], ⟨123, true, (122967/500000)⟩⟩, ⟨.polynomial 3, [3, 67, 73, 68, 52], ⟨156, true, (4179/31250)⟩⟩, ⟨.polynomial 22, [1, 62, 75, 67, 19], ⟨127, true, (50423/500000)⟩⟩, ⟨.polynomial 29, [70, 63, 68, 3, 20], ⟨157, true, (27717/200000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (27717/200000)⟩, ⟨127, true, (50423/500000)⟩, ⟨156, true, (4179/31250)⟩, ⟨123, true, (122967/500000)⟩, ⟨145, true, (319727/1000000)⟩, ⟨126, true, (329039/1000000)⟩, ⟨125, true, (366563/1000000)⟩, ⟨16, true, (20613/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨157, true, (27717/200000)⟩, ⟨127, true, (50423/500000)⟩, ⟨156, true, (4179/31250)⟩, ⟨123, true, (122967/500000)⟩, ⟨145, true, (319727/1000000)⟩, ⟨126, true, (329039/1000000)⟩, ⟨16, true, (20613/62500)⟩, ⟨59, true, (314877/1000000)⟩, ⟨14, true, (422071/1000000)⟩, ⟨26, true, (130961/1000000)⟩, ⟨27, true, (5129/50000)⟩, ⟨17, true, (15993/125000)⟩, ⟨67, true, (1701/15625)⟩, ⟨267, true, (27041/200000)⟩, ⟨13, true, (359479/1000000)⟩, ⟨235, true, (41011/100000)⟩, ⟨45, true, (343971/1000000)⟩, ⟨16, false, (575129/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨14, false, (748001/1000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨34, true, (36384586643/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8912557611/50000000000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 19, 22, 27, 30, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [8, 38, 33, 51, 6, 42, 21], ⟨46, true, (79007/500000)⟩⟩, ⟨.polynomial 23, [46, 39, 34, 16, 6, 43, 22], ⟨246, true, (75019/500000)⟩⟩, ⟨.polynomial 24, [18, 39, 37, 16, 51, 43, 23], ⟨47, true, (503/2500)⟩⟩, ⟨.polynomial 25, [57, 35, 52, 48, 13, 7, 29], ⟨257, true, (31787/250000)⟩⟩, ⟨.polynomial 8, [19, 37, 42, 49, 48, 45, 24], ⟨236, true, (14007/62500)⟩⟩, ⟨.polynomial 9, [4, 55, 41], ⟨45, true, (172007/500000)⟩⟩, ⟨.polynomial 30, [3, 17, 38], ⟨14, true, (6596/15625)⟩⟩, ⟨.polynomial 10, [56, 18, 7], ⟨15, true, (359529/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (359529/1000000)⟩, ⟨14, true, (6596/15625)⟩, ⟨45, true, (172007/500000)⟩, ⟨236, true, (14007/62500)⟩, ⟨257, true, (31787/250000)⟩, ⟨47, true, (503/2500)⟩, ⟨246, true, (75019/500000)⟩, ⟨46, true, (79007/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [3, 52, 46], ⟨235, true, (6408/15625)⟩⟩, ⟨.polynomial 31, [7, 53, 45], ⟨245, true, (168019/500000)⟩⟩, ⟨.polynomial 26, [6, 11, 10], ⟨125, true, (366579/1000000)⟩⟩, ⟨.polynomial 27, [12, 24, 39], ⟨126, true, (329051/1000000)⟩⟩, ⟨.polynomial 12, [48, 45, 14], ⟨145, true, (19983/62500)⟩⟩, ⟨.polynomial 14, [5], ⟨13, true, (359529/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨134, false, (42517/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 15, 26, 64, 70, 5, 60], ⟨247, true, (244813/1000000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (244813/1000000)⟩, ⟨134, false, (42517/62500)⟩, ⟨13, true, (359529/1000000)⟩, ⟨145, true, (19983/62500)⟩, ⟨126, true, (329051/1000000)⟩, ⟨125, true, (366579/1000000)⟩, ⟨245, true, (168019/500000)⟩, ⟨235, true, (6408/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 16, 27, 65, 25, 60, 4], ⟨267, true, (135211/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 17, 28, 66, 69, 59, 58], ⟨347, true, (42973/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [35, 46, 30, 29, 25, 48, 47], ⟨579, true, (64439/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [43, 57, 63, 14, 8, 58], ⟨156, true, (13373/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [43, 56, 64, 18, 30, 17, 69], ⟨67, true, (54437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 40, 64, 5, 74, 14, 69], ⟨17, true, (31989/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [7, 54, 59, 4, 25, 67], ⟨127, true, (100847/1000000)⟩⟩, ⟨.polynomial 17, [20, 1, 55], ⟨14, true, (105539/250000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (105539/250000)⟩, ⟨127, true, (100847/1000000)⟩, ⟨17, true, (31989/250000)⟩, ⟨67, true, (54437/500000)⟩, ⟨156, true, (13373/100000)⟩, ⟨579, true, (64439/500000)⟩, ⟨347, true, (42973/200000)⟩, ⟨267, true, (135211/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨14, true, (105539/250000)⟩, ⟨127, true, (100847/1000000)⟩, ⟨17, true, (31989/250000)⟩, ⟨67, true, (54437/500000)⟩, ⟨156, true, (13373/100000)⟩, ⟨579, true, (64439/500000)⟩, ⟨267, true, (135211/1000000)⟩, ⟨134, false, (42517/62500)⟩, ⟨13, true, (359529/1000000)⟩, ⟨235, true, (6408/15625)⟩, ⟨45, true, (172007/500000)⟩, ⟨257, true, (31787/250000)⟩, ⟨26, true, (130961/1000000)⟩, ⟨27, true, (5129/50000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨145, false, (871496547/1562500000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (737557/1000000)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨35, false, (13467/15625)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (552561/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 9, 10, 15, 18, 20, 33, 34, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [43, 41, 5], ⟨59, true, (157439/500000)⟩⟩, ⟨.polynomial 20, [3, 4, 24], ⟨16, true, (32983/100000)⟩⟩, ⟨.polynomial 21, [3, 8, 25], ⟨126, true, (164529/500000)⟩⟩, ⟨.polynomial 28, [33, 30, 7], ⟨145, true, (31973/100000)⟩⟩, ⟨.polynomial 2, [52, 37, 12, 13, 26], ⟨123, true, (245959/1000000)⟩⟩, ⟨.polynomial 22, [0, 31, 44, 36, 12], ⟨127, true, (100851/1000000)⟩⟩, ⟨.polynomial 29, [39, 32, 37, 2, 13], ⟨157, true, (138587/1000000)⟩⟩, ⟨.polynomial 7, [7, 39, 34, 52, 5, 43, 24], ⟨46, true, (158027/1000000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (158027/1000000)⟩, ⟨157, true, (138587/1000000)⟩, ⟨127, true, (100851/1000000)⟩, ⟨123, true, (245959/1000000)⟩, ⟨145, true, (31973/100000)⟩, ⟨126, true, (164529/500000)⟩, ⟨16, true, (32983/100000)⟩, ⟨59, true, (157439/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [47, 40, 35, 17, 5, 44, 25], ⟨246, true, (150041/1000000)⟩⟩, ⟨.polynomial 24, [19, 40, 38, 17, 52, 44, 26], ⟨47, true, (201221/1000000)⟩⟩, ⟨.polynomial 8, [19, 37, 42, 49, 48, 45, 26], ⟨236, true, (224113/1000000)⟩⟩, ⟨.polynomial 9, [3, 55, 41], ⟨45, true, (344027/1000000)⟩⟩, ⟨.polynomial 30, [2, 14, 38], ⟨14, true, (422177/1000000)⟩⟩, ⟨.polynomial 10, [56, 15, 6], ⟨15, true, (359543/1000000)⟩⟩, ⟨.polynomial 11, [3, 52, 46], ⟨235, true, (410113/1000000)⟩⟩, ⟨.polynomial 31, [6, 53, 45], ⟨245, true, (336041/1000000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (336041/1000000)⟩, ⟨235, true, (410113/1000000)⟩, ⟨15, true, (359543/1000000)⟩, ⟨14, true, (422177/1000000)⟩, ⟨45, true, (344027/1000000)⟩, ⟨236, true, (224113/1000000)⟩, ⟨47, true, (201221/1000000)⟩, ⟨246, true, (150041/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [27, 10, 9], ⟨125, true, (183293/500000)⟩⟩, ⟨.polynomial 27, [11, 23, 40], ⟨126, true, (164531/500000)⟩⟩, ⟨.polynomial 14, [4], ⟨13, true, (359543/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 12, 21, 62, 66, 3, 58], ⟨247, true, (244817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 13, 22, 63, 32, 58, 2], ⟨267, true, (135213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 53, 59, 10, 4, 54], ⟨156, true, (133731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 37, 59, 2, 68, 9, 64], ⟨17, true, (3199/25000)⟩⟩, ⟨.polynomial 21, [17, 2, 46], ⟨126, true, (41133/125000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (41133/125000)⟩, ⟨17, true, (3199/25000)⟩, ⟨156, true, (133731/1000000)⟩, ⟨267, true, (135213/1000000)⟩, ⟨247, true, (244817/1000000)⟩, ⟨13, true, (359543/1000000)⟩, ⟨126, true, (164531/500000)⟩, ⟨125, true, (183293/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨126, true, (41133/125000)⟩, ⟨17, true, (3199/25000)⟩, ⟨156, true, (133731/1000000)⟩, ⟨13, true, (359543/1000000)⟩, ⟨235, true, (410113/1000000)⟩, ⟨45, true, (344027/1000000)⟩, ⟨157, true, (138587/1000000)⟩, ⟨59, true, (157439/500000)⟩, ⟨27, true, (5129/50000)⟩, ⟨345, false, (153/500)⟩, ⟨479, true, (30533/200000)⟩, ⟨135, false, (13467/15625)⟩, ⟨249, false, (875669/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (10073329467/15625000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (691003453/1562500000)⟩, ⟨345, true, (2158/15625)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1229353661/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (20384629153/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 5, 9, 12, 17, 23, 37, 38, 39, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 70, 71, 72] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [22, 19, 2], ⟨145, true, (319731/1000000)⟩⟩, ⟨.polynomial 33, [28, 21, 27, 0, 10], ⟨148, true, (11579/50000)⟩⟩, ⟨.polynomial 23, [33, 26, 21, 6, 2, 30, 13], ⟨246, true, (75021/500000)⟩⟩, ⟨.polynomial 24, [8, 26, 24, 6, 37, 30, 14], ⟨47, true, (201227/1000000)⟩⟩, ⟨.polynomial 30, [0, 5, 22], ⟨14, true, (422187/1000000)⟩⟩, ⟨.polynomial 31, [2, 35, 27], ⟨245, true, (168021/500000)⟩⟩, ⟨.polynomial 15, [5], ⟨134, false, (680269/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [21, 13, 8, 41, 43, 1, 38], ⟨247, true, (122409/500000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (122409/500000)⟩, ⟨134, false, (680269/1000000)⟩, ⟨245, true, (168021/500000)⟩, ⟨14, true, (422187/1000000)⟩, ⟨47, true, (201227/1000000)⟩, ⟨246, true, (75021/500000)⟩, ⟨148, true, (11579/50000)⟩, ⟨145, true, (319731/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [21, 30, 38, 5, 16, 4, 42], ⟨67, true, (54439/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [21, 19, 38, 1, 44, 4, 42], ⟨17, true, (127961/1000000)⟩⟩, ⟨.polynomial 20, [0, 1, 25], ⟨16, true, (329839/1000000)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (329839/1000000)⟩, ⟨17, true, (127961/1000000)⟩, ⟨67, true, (54439/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-157439/500000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-410113/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((680269/1000000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((680269/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-329839/1000000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((721/1000),[]), (1,[3, 8])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor27 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-11579/50000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨59, true, (157439/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((157439/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (410113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((410113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨134, false, (680269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((680269/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (319731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((319731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (329839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((329839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨148, true, (11579/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((11579/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31737/250000),(110533/250000)), ((124657/1000000),(27947/62500)), ((563493/1000000),(856887/1000000)), ((26561/62500),(194193/250000)), ((563493/1000000),(856887/1000000)), ((557863/1000000),(436497/500000)), ((116163/250000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((752921/1000000),1), ((6347/50000),(563717/1000000)), ((124657/1000000),(496607/1000000)), ((91097/125000),1)]

def box0 : Box := [((126091/1000000),(224507/500000)), ((3109/25000),(18071/40000)), ((552561/1000000),(17237/20000)), ((212409/500000),(799277/1000000)), ((552561/1000000),(13467/15625)), ((275489/500000),(174783/200000)), ((92861/200000),(769943/1000000)), ((551691/1000000),(220/251)), ((108647/500000),(508337/1000000)), ((56721/125000),(755177/1000000)), ((147901/200000),1), ((7881/62500),(31657/55000)), ((3109/25000),(501579/1000000)), ((14353/20000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(126091/1000000)⟩, ⟨1,1,true,(3109/25000)⟩, ⟨2,12,false,(501579/1000000)⟩, ⟨3,12,true,(3109/25000)⟩, ⟨4,11,true,(7881/62500)⟩, ⟨5,1,false,(18071/40000)⟩, ⟨6,2,false,(17237/20000)⟩, ⟨6,10,true,(147901/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126091/1000000),(44551/100000)), ((3109/25000),(18071/40000)), ((552561/1000000),(17237/20000)), ((212409/500000),(195753/250000)), ((557209/1000000),(13467/15625)), ((110897/200000),(54619/62500)), ((92861/200000),(769943/1000000)), ((551691/1000000),(220/251)), ((108647/500000),(101597/200000)), ((56721/125000),(755177/1000000)), ((147901/200000),1), ((7881/62500),(31657/55000)), ((3109/25000),(501579/1000000)), ((723669/1000000),1)]
def cutGroup1 : List Cut := [⟨7,3,false,(196241/250000)⟩, ⟨8,4,true,(557209/1000000)⟩, ⟨9,3,false,(195753/250000)⟩, ⟨10,5,false,(54619/62500)⟩, ⟨10,13,true,(723669/1000000)⟩, ⟨11,0,false,(44551/100000)⟩, ⟨11,5,true,(110897/200000)⟩, ⟨12,8,false,(101597/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126103/1000000),(44551/100000)), ((3109/25000),(18071/40000)), ((557209/1000000),(17237/20000)), ((212409/500000),(195753/250000)), ((557209/1000000),(17237/20000)), ((110897/200000),(54619/62500)), ((92861/200000),(192221/250000)), ((110429/200000),(220/251)), ((2717/12500),(101597/200000)), ((90877/200000),(30193/40000)), ((147901/200000),1), ((7881/62500),(31657/55000)), ((3109/25000),(501579/1000000)), ((723669/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(110429/200000)⟩, ⟨14,9,false,(30193/40000)⟩, ⟨15,8,true,(2717/12500)⟩, ⟨16,6,false,(192221/250000)⟩, ⟨17,9,true,(90877/200000)⟩, ⟨18,2,true,(557209/1000000)⟩, ⟨18,4,false,(17237/20000)⟩, ⟨19,0,true,(126103/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126103/1000000),(44551/100000)), ((124463/1000000),(18071/40000)), ((557209/1000000),(85843/100000)), ((212441/500000),(195753/250000)), ((557209/1000000),(85843/100000)), ((110897/200000),(87331/100000)), ((464371/1000000),(192221/250000)), ((110429/200000),(220/251)), ((2717/12500),(101597/200000)), ((90877/200000),(30193/40000)), ((147901/200000),1), ((7881/62500),(572981/1000000)), ((124463/1000000),(501579/1000000)), ((723669/1000000),1)]
def cutGroup3 : List Cut := [⟨20,2,false,(85843/100000)⟩, ⟨20,11,false,(572981/1000000)⟩, ⟨21,4,false,(85843/100000)⟩, ⟨22,5,false,(87331/100000)⟩, ⟨23,12,true,(124463/1000000)⟩, ⟨24,1,true,(124463/1000000)⟩, ⟨25,6,true,(464371/1000000)⟩, ⟨26,3,true,(212441/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31677/250000),(44551/100000)), ((31141/250000),(448317/1000000)), ((557209/1000000),(429147/500000)), ((212441/500000),(195753/250000)), ((557209/1000000),(85843/100000)), ((110897/200000),(87331/100000)), ((464371/1000000),(192221/250000)), ((110429/200000),(220/251)), ((2717/12500),(101597/200000)), ((90877/200000),(30193/40000)), ((186911/250000),1), ((63363/500000),(572981/1000000)), ((31141/250000),(248933/500000)), ((723669/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(31677/250000)⟩, ⟨1,1,true,(31141/250000)⟩, ⟨2,12,false,(248933/500000)⟩, ⟨3,12,true,(31141/250000)⟩, ⟨4,11,true,(63363/500000)⟩, ⟨5,1,false,(448317/1000000)⟩, ⟨6,2,false,(429147/500000)⟩, ⟨6,10,true,(186911/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31677/250000),(44429/100000)), ((31141/250000),(448317/1000000)), ((557209/1000000),(429147/500000)), ((212441/500000),(778303/1000000)), ((561993/1000000),(85843/100000)), ((138923/250000),(436637/500000)), ((464371/1000000),(192221/250000)), ((110429/200000),(220/251)), ((2717/12500),(101597/200000)), ((90877/200000),(30193/40000)), ((186911/250000),1), ((63363/500000),(71517/125000)), ((31141/250000),(248933/500000)), ((727469/1000000),1)]
def cutGroup5 : List Cut := [⟨7,3,false,(31209/40000)⟩, ⟨8,4,true,(561993/1000000)⟩, ⟨27,11,false,(71517/125000)⟩, ⟨9,3,false,(778303/1000000)⟩, ⟨10,5,false,(436637/500000)⟩, ⟨10,13,true,(727469/1000000)⟩, ⟨11,0,false,(44429/100000)⟩, ⟨11,5,true,(138923/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31677/250000),(44429/100000)), ((31141/250000),(448317/1000000)), ((561993/1000000),(429147/500000)), ((212441/500000),(778303/1000000)), ((561993/1000000),(429147/500000)), ((138923/250000),(436637/500000)), ((464371/1000000),(382707/500000)), ((276211/500000),(220/251)), ((54391/250000),(25381/50000)), ((3651/8000),(377223/500000)), ((186911/250000),1), ((63363/500000),(71517/125000)), ((31141/250000),(248933/500000)), ((727469/1000000),1)]
def cutGroup6 : List Cut := [⟨12,8,false,(25381/50000)⟩, ⟨13,7,true,(276211/500000)⟩, ⟨14,9,false,(377223/500000)⟩, ⟨15,8,true,(54391/250000)⟩, ⟨16,6,false,(382707/500000)⟩, ⟨17,9,true,(3651/8000)⟩, ⟨18,2,true,(561993/1000000)⟩, ⟨18,4,false,(429147/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126749/1000000),(44429/100000)), ((12461/100000),(448317/1000000)), ((561993/1000000),(171453/200000)), ((212441/500000),(778303/1000000)), ((561993/1000000),(171453/200000)), ((138923/250000),(873073/1000000)), ((464371/1000000),(382707/500000)), ((276211/500000),(220/251)), ((54391/250000),(25381/50000)), ((3651/8000),(377223/500000)), ((186911/250000),1), ((126749/1000000),(282989/500000)), ((12461/100000),(248933/500000)), ((727469/1000000),1)]
def cutGroup7 : List Cut := [⟨19,0,true,(126749/1000000)⟩, ⟨28,11,true,(126749/1000000)⟩, ⟨20,2,false,(171453/200000)⟩, ⟨20,11,false,(282989/500000)⟩, ⟨21,4,false,(171453/200000)⟩, ⟨22,5,false,(873073/1000000)⟩, ⟨23,12,true,(12461/100000)⟩, ⟨24,1,true,(12461/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25387/200000),(44429/100000)), ((124641/1000000),(27947/62500)), ((561993/1000000),(171453/200000)), ((424953/1000000),(778303/1000000)), ((561993/1000000),(171453/200000)), ((138923/250000),(873073/1000000)), ((18583/40000),(382707/500000)), ((276211/500000),(220/251)), ((54391/250000),(25381/50000)), ((3651/8000),(377223/500000)), ((186911/250000),1), ((6347/50000),(282989/500000)), ((124641/1000000),(496607/1000000)), ((727469/1000000),1)]
def cutGroup8 : List Cut := [⟨25,6,true,(18583/40000)⟩, ⟨26,3,true,(424953/1000000)⟩, ⟨0,0,true,(25387/200000)⟩, ⟨1,1,true,(124641/1000000)⟩, ⟨2,12,false,(496607/1000000)⟩, ⟨3,12,true,(124641/1000000)⟩, ⟨4,11,true,(6347/50000)⟩, ⟨5,1,false,(27947/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25387/200000),(110533/250000)), ((124641/1000000),(27947/62500)), ((561993/1000000),(857223/1000000)), ((424953/1000000),(194193/250000)), ((563493/1000000),(171453/200000)), ((138923/250000),(43653/50000)), ((18583/40000),(382707/500000)), ((276211/500000),(220/251)), ((54391/250000),(25381/50000)), ((3651/8000),(377223/500000)), ((752921/1000000),1), ((6347/50000),(282989/500000)), ((124641/1000000),(496607/1000000)), ((91097/125000),1)]
def cutGroup9 : List Cut := [⟨6,2,false,(857223/1000000)⟩, ⟨6,10,true,(752921/1000000)⟩, ⟨7,3,false,(777363/1000000)⟩, ⟨8,4,true,(563493/1000000)⟩, ⟨9,3,false,(194193/250000)⟩, ⟨10,5,false,(43653/50000)⟩, ⟨10,13,true,(91097/125000)⟩, ⟨11,0,false,(110533/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((25387/200000),(110533/250000)), ((124641/1000000),(27947/62500)), ((563493/1000000),(857223/1000000)), ((424953/1000000),(194193/250000)), ((563493/1000000),(171453/200000)), ((557863/1000000),(43653/50000)), ((18583/40000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((752921/1000000),1), ((6347/50000),(282989/500000)), ((124641/1000000),(496607/1000000)), ((91097/125000),1)]
def cutGroup10 : List Cut := [⟨11,5,true,(557863/1000000)⟩, ⟨12,8,false,(507023/1000000)⟩, ⟨13,7,true,(553233/1000000)⟩, ⟨14,9,false,(94229/125000)⟩, ⟨15,8,true,(217641/1000000)⟩, ⟨16,6,false,(38213/50000)⟩, ⟨17,9,true,(457071/1000000)⟩, ⟨18,2,true,(563493/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((31737/250000),(110533/250000)), ((124657/1000000),(27947/62500)), ((563493/1000000),(856887/1000000)), ((424953/1000000),(194193/250000)), ((563493/1000000),(856887/1000000)), ((557863/1000000),(436497/500000)), ((18583/40000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((752921/1000000),1), ((6347/50000),(563717/1000000)), ((124657/1000000),(496607/1000000)), ((91097/125000),1)]
def cutGroup11 : List Cut := [⟨18,4,false,(857223/1000000)⟩, ⟨19,0,true,(31737/250000)⟩, ⟨20,2,false,(856887/1000000)⟩, ⟨20,11,false,(563717/1000000)⟩, ⟨21,4,false,(856887/1000000)⟩, ⟨22,5,false,(436497/500000)⟩, ⟨23,12,true,(124657/1000000)⟩, ⟨24,1,true,(124657/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,6,true,(116163/250000)⟩, ⟨26,3,true,(26561/62500)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact coordinate_bounds p hbox hs hstate32


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.BoundsRmpmpp
