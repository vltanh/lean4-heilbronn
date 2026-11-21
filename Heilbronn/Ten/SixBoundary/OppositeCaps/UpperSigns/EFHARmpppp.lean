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

/-! The scalar contradiction of the EF/HA route Rmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpppp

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

def facts : List SFact := [Bracket.fact (4,7,9) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (5,0,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (3,6,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩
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
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,3,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,6,9)) (sg := true) ht8 (by decide))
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
  have hf10 : SFact.Holds W (Bracket.fact (6,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,6,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,2,9) false
    exact h
  let tb11 := (Bracket.fact (6,2,9) false) :: tb10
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
  have hf19 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (5,0,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (8,9,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb22 := (Bracket.fact (5,2,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (4,7,9) false) :=
    Plucker.infer_sound (p := ⟨4,0,1,7,9⟩) ht22
      (by decide : Plucker.infer ⟨4,0,1,7,9⟩ tb22 = some (Bracket.fact (4,7,9) false))
  let tb23 := (Bracket.fact (4,7,9) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨158, false, (13121730891/15750250000)⟩, ⟨459, false, (82145203/172562500)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,9)]), (1,[(5,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,9⟩
def clause : Clause := [[(-1,[245, 129]), (-1,[124, 259]), (1,[249, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,5,1,7,9⟩
def clause : Clause := [[(-1,[125, 279]), (-1,[257, 129]), (1,[259, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(1,[25, 156]), (-1,[15, 256]), (-1,[56, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(1,[125, 579]), (-1,[257, 159]), (-1,[259, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [[(-1,[256, 579]), (1,[257, 569]), (-1,[259, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [[(1,[17, 679]), (-1,[67, 179]), (-1,[79, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(-1,[156, 279]), (-1,[167, 259]), (-1,[567, 129]), (1,[157, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 1 6 2 5 7 9
def clause : Clause := [[(-1,[257, 169]), (1,[579, 126]), (-1,[279, 156]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (1,6,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (-1,[256, 157]), (1,[257, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(1,[127, 679]), (-1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(-1,[35, 146]), (1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(1,[345, 168]), (-1,[458, 136]), (-1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(-1,[256, 578]), (1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (1,[127, 579]), (-1,[279, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (-1,[256, 457]), (1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,4,5,7,9⟩
def clause : Clause := [[(-1,[145, 179]), (-1,[147, 159]), (1,[149, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (-1,[179, 245]), (1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (1,[125, 79]), (-1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 5) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 20], ⟨679, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [7, 44, 24], ⟨126, false, (65333/100000)⟩⟩, ⟨.polynomial 2, [7, 45, 20], ⟨269, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [8, 42, 20], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 4, [69, 48, 67, 52, 17], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [69, 45, 68, 46, 11], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 6, [52, 46, 51, 47, 12], ⟨249, true, (193199/500000)⟩⟩, ⟨.polynomial 7, [51, 46, 49, 47, 12], ⟨127, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (120173/1000000)⟩, ⟨249, true, (193199/500000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨257, false, (566989/1000000)⟩, ⟨269, false, (566989/1000000)⟩, ⟨126, false, (65333/100000)⟩, ⟨679, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 41, 55, 43, 11], ⟨235, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [65, 52, 64, 53, 22], ⟨156, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [1, 0, 53, 45, 16], ⟨356, true, (46873/500000)⟩⟩, ⟨.polynomial 11, [53, 32, 52, 33, 17], ⟨579, true, (107811/1000000)⟩⟩, ⟨.polynomial 12, [55, 0, 53, 32, 8], ⟨569, true, (32879/250000)⟩⟩, ⟨.polynomial 13, [33, 28, 0, 29, 12], ⟨156, true, (68173/500000)⟩⟩, ⟨.polynomial 14, [65, 28, 64, 30, 13], ⟨17, true, (28239/250000)⟩⟩, ⟨.polynomial 15, [9, 36, 67, 56, 23], ⟨129, true, (14123/125000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (14123/125000)⟩, ⟨17, true, (28239/250000)⟩, ⟨156, true, (68173/500000)⟩, ⟨569, true, (32879/250000)⟩, ⟨579, true, (107811/1000000)⟩, ⟨356, true, (46873/500000)⟩, ⟨156, true, (131143/1000000)⟩, ⟨235, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 55, 45, 10, 70, 9, 21], ⟨47, true, (7633/62500)⟩⟩, ⟨.polynomial 17, [3, 56, 33, 58, 37, 1, 14], ⟨157, true, (154729/1000000)⟩⟩, ⟨.polynomial 18, [75, 7, 44, 78, 71, 56, 22], ⟨46, true, (62677/500000)⟩⟩, ⟨.polynomial 19, [83, 45, 62, 76, 74, 64, 21], ⟨26, true, (163957/1000000)⟩⟩, ⟨.polynomial 20, [63, 45, 40, 65, 62, 46, 22], ⟨267, true, (16697/125000)⟩⟩, ⟨.polynomial 21, [10, 46, 41, 58, 55, 47, 23], ⟨367, true, (16403/125000)⟩⟩, ⟨.polynomial 22, [64, 37, 61, 8, 63, 38, 20], ⟨579, true, (19739/125000)⟩⟩, ⟨.polynomial 23, [44, 2, 7, 43, 64, 39, 29], ⟨679, true, (13027/125000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (13027/125000)⟩, ⟨579, true, (19739/125000)⟩, ⟨367, true, (16403/125000)⟩, ⟨267, true, (16697/125000)⟩, ⟨26, true, (163957/1000000)⟩, ⟨46, true, (62677/500000)⟩, ⟨157, true, (154729/1000000)⟩, ⟨47, true, (7633/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [4, 79, 67], ⟨25, true, (349957/1000000)⟩⟩, ⟨.polynomial 25, [6, 80, 55], ⟨45, true, (155677/500000)⟩⟩, ⟨.polynomial 26, [80, 11, 8], ⟨15, true, (72137/200000)⟩⟩, ⟨.polynomial 27, [12, 78, 43], ⟨16, true, (74739/250000)⟩⟩, ⟨.polynomial 28, [71, 7, 48], ⟨257, true, (39947/125000)⟩⟩, ⟨.polynomial 29, [34, 68, 6], ⟨257, false, (502077/1000000)⟩⟩, ⟨.polynomial 29, [1, 35, 69], ⟨579, false, (340413/1000000)⟩⟩, ⟨.polynomial 30, [23, 10, 47], ⟨126, true, (346749/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (346749/1000000)⟩, ⟨579, false, (340413/1000000)⟩, ⟨257, false, (502077/1000000)⟩, ⟨257, true, (39947/125000)⟩, ⟨16, true, (74739/250000)⟩, ⟨15, true, (72137/200000)⟩, ⟨45, true, (155677/500000)⟩, ⟨25, true, (349957/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [11, 71, 8], ⟨269, true, (41349/125000)⟩⟩, ⟨.polynomial 32, [65, 11, 49], ⟨136, true, (39653/125000)⟩⟩, ⟨.polynomial 33, [64, 60, 20], ⟨145, true, (161173/500000)⟩⟩, ⟨.polynomial 34, [1, 38], ⟨168, true, (5163/50000)⟩⟩, ⟨.polynomial 35, [65, 37], ⟨479, true, (149173/1000000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (72137/200000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (338827/500000)⟩⟩, ⟨.polynomial 38, [74], ⟨345, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (338827/500000)⟩, ⟨13, true, (72137/200000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨168, true, (5163/50000)⟩, ⟨145, true, (161173/500000)⟩, ⟨136, true, (39653/125000)⟩, ⟨269, true, (41349/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (338827/500000)⟩, ⟨13, true, (72137/200000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨168, true, (5163/50000)⟩, ⟨136, true, (39653/125000)⟩, ⟨269, true, (41349/125000)⟩, ⟨126, true, (346749/1000000)⟩, ⟨579, false, (340413/1000000)⟩, ⟨257, false, (502077/1000000)⟩, ⟨257, true, (39947/125000)⟩, ⟨16, true, (74739/250000)⟩, ⟨15, true, (72137/200000)⟩, ⟨45, true, (155677/500000)⟩, ⟨25, true, (349957/1000000)⟩, ⟨679, true, (13027/125000)⟩, ⟨367, true, (16403/125000)⟩, ⟨267, true, (16697/125000)⟩, ⟨26, true, (163957/1000000)⟩, ⟨157, true, (154729/1000000)⟩, ⟨47, true, (7633/62500)⟩, ⟨129, true, (14123/125000)⟩, ⟨235, true, (21567/200000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨679, false, (153139/1000000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 31, 32, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 89, 91, 92, 94, 95, 99, 100, 101, 102, 103, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 0,3, true⟩, [36, 58, 67, 18, 73, 35], ⟨36, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 5,1, false⟩, [37, 59, 68, 19, 13, 60], ⟨156, true, (142153/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [31, 0, 9, 60, 65, 57, 56], ⟨346, true, (143013/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [32, 1, 10, 61, 25, 55], ⟨356, true, (2379/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [33, 23, 27, 14, 33], ⟨127, false, (14601/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [34, 24, 28, 15, 62, 46], ⟨579, true, (163347/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [15, 46, 23, 64, 35, 1], ⟨126, false, (119201/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [16, 47, 24, 65, 66, 26], ⟨156, true, (15721/100000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (15721/100000)⟩, ⟨126, false, (119201/200000)⟩, ⟨579, true, (163347/1000000)⟩, ⟨127, false, (14601/40000)⟩, ⟨356, true, (2379/25000)⟩, ⟨346, true, (143013/1000000)⟩, ⟨156, true, (142153/1000000)⟩, ⟨36, false, (627687/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,9, false⟩, [17, 48, 25, 66, 65, 2], ⟨569, true, (79403/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,9, false⟩, [37, 0, 15, 67, 37], ⟨269, false, (501183/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,1, true⟩, [38, 4, 66, 20, 69, 31], ⟨127, true, (66833/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [39, 5, 67, 21, 41, 56], ⟨479, false, (384761/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [5, 50, 29, 1, 85, 46, 11], ⟨37, false, (2141/4000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 51, 30, 2, 70, 54, 4], ⟨579, true, (201537/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 29, 70, 31, 86, 25, 79], ⟨17, true, (131217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [42, 7, 20, 11, 88, 29, 87], ⟨26, true, (92999/500000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (92999/500000)⟩, ⟨17, true, (131217/1000000)⟩, ⟨579, true, (201537/1000000)⟩, ⟨37, false, (2141/4000)⟩, ⟨479, false, (384761/1000000)⟩, ⟨127, true, (66833/500000)⟩, ⟨269, false, (501183/1000000)⟩, ⟨569, true, (79403/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [56, 31], ⟨259, true, (352033/500000)⟩⟩, ⟨.polynomial 39, [1, 84, 75], ⟨25, true, (185999/500000)⟩⟩, ⟨.polynomial 40, [38, 3, 61], ⟨14, true, (69269/200000)⟩⟩, ⟨.polynomial 41, [85, 4, 38], ⟨15, true, (189473/500000)⟩⟩, ⟨.polynomial 42, [5, 84, 58], ⟨16, true, (317217/1000000)⟩⟩, ⟨.polynomial 3, [49, 77, 7], ⟨257, false, (114613/250000)⟩⟩, ⟨.polynomial 43, [18, 38, 62], ⟨357, true, (39923/125000)⟩⟩, ⟨.polynomial 44, [71, 67, 15], ⟨145, true, (34321/100000)⟩⟩]
def state7 : List Endpoint := [⟨145, true, (34321/100000)⟩, ⟨357, true, (39923/125000)⟩, ⟨257, false, (114613/250000)⟩, ⟨16, true, (317217/1000000)⟩, ⟨15, true, (189473/500000)⟩, ⟨14, true, (69269/200000)⟩, ⟨25, true, (185999/500000)⟩, ⟨259, true, (352033/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [16, 63, 28], ⟨158, true, (35347/100000)⟩⟩, ⟨.polynomial 5, [7, 46, 97, 8, 54], ⟨29, true, (128087/1000000)⟩⟩, ⟨.polynomial 46, [99, 78, 28, 48, 61], ⟨123, true, (118011/1000000)⟩⟩, ⟨.polynomial 47, [29, 78, 95, 79, 62], ⟨138, true, (55953/500000)⟩⟩, ⟨.polynomial 48, [91, 80, 1, 83, 29], ⟨235, true, (116751/1000000)⟩⟩, ⟨.polynomial 49, [84, 1, 82, 81, 30], ⟨358, true, (57819/500000)⟩⟩, ⟨.polynomial 50, [84, 76, 83, 6, 30], ⟨148, true, (58797/250000)⟩⟩, ⟨.polynomial 10, [2, 23, 89, 83, 60], ⟨356, true, (19753/200000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (19753/200000)⟩, ⟨148, true, (58797/250000)⟩, ⟨358, true, (57819/500000)⟩, ⟨235, true, (116751/1000000)⟩, ⟨138, true, (55953/500000)⟩, ⟨123, true, (118011/1000000)⟩, ⟨29, true, (128087/1000000)⟩, ⟨158, true, (35347/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [91, 72, 90, 51, 10], ⟨156, true, (17217/100000)⟩⟩, ⟨.polynomial 12, [91, 19, 16, 73, 11], ⟨569, true, (183707/1000000)⟩⟩, ⟨.polynomial 52, [86, 80, 4, 10, 59], ⟨345, true, (125109/1000000)⟩⟩, ⟨.polynomial 53, [45, 38, 91, 82, 43], ⟨247, true, (27033/125000)⟩⟩, ⟨.polynomial 54, [53, 73, 92, 74, 60], ⟨127, true, (137597/1000000)⟩⟩, ⟨.polynomial 15, [11, 78, 102, 20, 68], ⟨129, true, (117259/1000000)⟩⟩, ⟨.polynomial 55, [7, 9, 10, 99, 91, 97, 39], ⟨258, true, (32459/200000)⟩⟩, ⟨.polynomial 56, [91, 110, 19, 101, 41, 0, 74], ⟨128, true, (18063/100000)⟩⟩]
def state9 : List Endpoint := [⟨128, true, (18063/100000)⟩, ⟨258, true, (32459/200000)⟩, ⟨129, true, (117259/1000000)⟩, ⟨127, true, (137597/1000000)⟩, ⟨247, true, (27033/125000)⟩, ⟨345, true, (125109/1000000)⟩, ⟨569, true, (183707/1000000)⟩, ⟨156, true, (17217/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨128, true, (18063/100000)⟩, ⟨129, true, (117259/1000000)⟩, ⟨127, true, (137597/1000000)⟩, ⟨247, true, (27033/125000)⟩, ⟨345, true, (125109/1000000)⟩, ⟨569, true, (183707/1000000)⟩, ⟨156, true, (17217/100000)⟩, ⟨356, true, (19753/200000)⟩, ⟨358, true, (57819/500000)⟩, ⟨235, true, (116751/1000000)⟩, ⟨123, true, (118011/1000000)⟩, ⟨158, true, (35347/100000)⟩, ⟨357, true, (39923/125000)⟩, ⟨257, false, (114613/250000)⟩, ⟨16, true, (317217/1000000)⟩, ⟨15, true, (189473/500000)⟩, ⟨14, true, (69269/200000)⟩, ⟨25, true, (185999/500000)⟩, ⟨259, true, (352033/500000)⟩, ⟨17, true, (131217/1000000)⟩, ⟨579, true, (201537/1000000)⟩, ⟨37, false, (2141/4000)⟩, ⟨479, false, (384761/1000000)⟩, ⟨269, false, (501183/1000000)⟩, ⟨346, true, (143013/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (338827/500000)⟩, ⟨13, true, (72137/200000)⟩, ⟨479, true, (149173/1000000)⟩, ⟨136, true, (39653/125000)⟩, ⟨257, true, (39947/125000)⟩, ⟨45, true, (155677/500000)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (67424598147/151250000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 37, 40, 41, 42, 43, 45, 50, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [6, 59, 44, 18, 46, 1, 23], ⟨157, true, (184353/1000000)⟩⟩, ⟨.polynomial 57, [62, 58, 12, 66, 1, 5, 27], ⟨258, true, (1771/10000)⟩⟩, ⟨.polynomial 58, [33, 57, 54, 29, 69, 60, 36], ⟨47, true, (193539/1000000)⟩⟩, ⟨.polynomial 19, [20, 53, 63, 19, 71, 65, 36], ⟨26, true, (47537/250000)⟩⟩, ⟨.polynomial 20, [64, 53, 50, 66, 34, 54, 37], ⟨267, true, (35051/250000)⟩⟩, ⟨.polynomial 21, [12, 54, 51, 63, 17, 55, 38], ⟨367, true, (1733/12500)⟩⟩, ⟨.polynomial 59, [76, 56, 21, 30, 33, 59, 40], ⟨46, true, (156301/1000000)⟩⟩, ⟨.polynomial 60, [58, 36, 15, 57, 64, 13, 32], ⟨168, true, (91941/500000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (91941/500000)⟩, ⟨46, true, (156301/1000000)⟩, ⟨367, true, (1733/12500)⟩, ⟨267, true, (35051/250000)⟩, ⟨26, true, (47537/250000)⟩, ⟨47, true, (193539/1000000)⟩, ⟨258, true, (1771/10000)⟩, ⟨157, true, (184353/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [55, 3, 9, 54, 26, 52, 44], ⟨679, true, (5327/50000)⟩⟩, ⟨.polynomial 61, [60, 3, 17, 57, 66, 55, 34], ⟨678, true, (21109/200000)⟩⟩, ⟨.polynomial 24, [6, 78, 70], ⟨25, true, (94037/250000)⟩⟩, ⟨.polynomial 25, [4, 79, 64], ⟨45, true, (342301/1000000)⟩⟩, ⟨.polynomial 26, [79, 31, 11], ⟨15, true, (40857/100000)⟩⟩, ⟨.polynomial 62, [16, 72, 41], ⟨249, true, (458437/1000000)⟩⟩, ⟨.polynomial 28, [74, 9, 60], ⟨257, true, (81551/250000)⟩⟩, ⟨.polynomial 63, [75, 50, 20], ⟨269, false, (238141/500000)⟩⟩]
def state11 : List Endpoint := [⟨269, false, (238141/500000)⟩, ⟨257, true, (81551/250000)⟩, ⟨249, true, (458437/1000000)⟩, ⟨15, true, (40857/100000)⟩, ⟨45, true, (342301/1000000)⟩, ⟨25, true, (94037/250000)⟩, ⟨678, true, (21109/200000)⟩, ⟨679, true, (5327/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [1, 51, 75], ⟨579, false, (66757/200000)⟩⟩, ⟨.polynomial 30, [19, 12, 61], ⟨126, true, (370801/1000000)⟩⟩, ⟨.polynomial 32, [73, 12, 62], ⟨136, true, (2029/6250)⟩⟩, ⟨.polynomial 33, [72, 69, 25], ⟨145, true, (35817/100000)⟩⟩, ⟨.polynomial 64, [72, 42, 40], ⟨459, true, (2993/31250)⟩⟩, ⟨.polynomial 65, [67, 66, 11], ⟨578, true, (58309/200000)⟩⟩, ⟨.polynomial 36, [9], ⟨13, true, (40857/100000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (64183/100000)⟩⟩]
def state12 : List Endpoint := [⟨134, false, (64183/100000)⟩, ⟨13, true, (40857/100000)⟩, ⟨578, true, (58309/200000)⟩, ⟨459, true, (2993/31250)⟩, ⟨145, true, (35817/100000)⟩, ⟨136, true, (2029/6250)⟩, ⟨126, true, (370801/1000000)⟩, ⟨579, false, (66757/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [28], ⟨135, false, (874891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [64, 24, 44, 92, 98, 34, 35], ⟨237, true, (50623/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [62, 32, 8, 86, 91, 30, 84], ⟨346, true, (36149/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [63, 33, 9, 87, 36, 83], ⟨356, true, (20169/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [64, 27, 30, 13, 64], ⟨127, false, (328773/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [42, 75, 24, 89, 102, 71, 50], ⟨36, false, (610603/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [43, 76, 25, 90, 66, 1], ⟨126, false, (565497/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [44, 77, 26, 91, 92, 30], ⟨156, true, (178179/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (178179/1000000)⟩, ⟨126, false, (565497/1000000)⟩, ⟨36, false, (610603/1000000)⟩, ⟨127, false, (328773/1000000)⟩, ⟨356, true, (20169/200000)⟩, ⟨346, true, (36149/250000)⟩, ⟨237, true, (50623/500000)⟩, ⟨135, false, (874891/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [45, 78, 27, 92, 30, 10], ⟨568, true, (95067/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,4, false⟩, [68, 53, 92, 18, 96, 19], ⟨247, true, (54611/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [69, 54, 93, 19, 71, 13], ⟨479, false, (376703/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [4, 79, 30, 37, 108, 76, 5], ⟨37, false, (524139/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 80, 31, 38, 54, 83, 41], ⟨579, true, (43113/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [21, 28, 96, 32, 109, 51, 103], ⟨17, true, (136781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 6, 19, 10, 111, 27, 110], ⟨26, true, (39613/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [72, 7, 89, 92, 110, 109, 16], ⟨36, true, (21483/62500)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (21483/62500)⟩, ⟨26, true, (39613/200000)⟩, ⟨17, true, (136781/1000000)⟩, ⟨579, true, (43113/200000)⟩, ⟨37, false, (524139/1000000)⟩, ⟨479, false, (376703/1000000)⟩, ⟨247, true, (54611/250000)⟩, ⟨568, true, (95067/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨36, true, (21483/62500)⟩, ⟨26, true, (39613/200000)⟩, ⟨17, true, (136781/1000000)⟩, ⟨579, true, (43113/200000)⟩, ⟨37, false, (524139/1000000)⟩, ⟨479, false, (376703/1000000)⟩, ⟨247, true, (54611/250000)⟩, ⟨568, true, (95067/1000000)⟩, ⟨156, true, (178179/1000000)⟩, ⟨356, true, (20169/200000)⟩, ⟨346, true, (36149/250000)⟩, ⟨237, true, (50623/500000)⟩, ⟨135, false, (874891/1000000)⟩, ⟨134, false, (64183/100000)⟩, ⟨13, true, (40857/100000)⟩, ⟨136, true, (2029/6250)⟩, ⟨579, false, (66757/200000)⟩, ⟨269, false, (238141/500000)⟩, ⟨257, true, (81551/250000)⟩, ⟨45, true, (342301/1000000)⟩, ⟨678, true, (21109/200000)⟩, ⟨679, true, (5327/50000)⟩, ⟨168, true, (91941/500000)⟩, ⟨367, true, (1733/12500)⟩, ⟨47, true, (193539/1000000)⟩, ⟨258, true, (1771/10000)⟩, ⟨157, true, (184353/1000000)⟩, ⟨129, true, (117259/1000000)⟩, ⟨127, true, (137597/1000000)⟩, ⟨345, true, (125109/1000000)⟩, ⟨358, true, (57819/500000)⟩, ⟨235, true, (116751/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 23, 24, 25, 28, 30, 31, 32, 34, 37, 38, 39, 41, 42, 44, 48, 49, 65, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [45, 21], ⟨259, true, (70639/100000)⟩⟩, ⟨.polynomial 39, [2, 66, 60], ⟨25, true, (76813/200000)⟩⟩, ⟨.polynomial 66, [2, 67, 11], ⟨35, true, (537573/1000000)⟩⟩, ⟨.polynomial 40, [27, 5, 51], ⟨14, true, (10583/25000)⟩⟩, ⟨.polynomial 41, [68, 6, 30], ⟨15, true, (207067/500000)⟩⟩, ⟨.polynomial 67, [11, 33, 53], ⟨124, true, (449041/1000000)⟩⟩, ⟨.polynomial 3, [41, 64, 9], ⟨257, false, (55553/125000)⟩⟩, ⟨.polynomial 43, [16, 30, 52], ⟨357, true, (66497/200000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (66497/200000)⟩, ⟨257, false, (55553/125000)⟩, ⟨124, true, (449041/1000000)⟩, ⟨15, true, (207067/500000)⟩, ⟨14, true, (10583/25000)⟩, ⟨35, true, (537573/1000000)⟩, ⟨25, true, (76813/200000)⟩, ⟨259, true, (70639/100000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [60, 57, 16], ⟨145, true, (364179/1000000)⟩⟩, ⟨.polynomial 45, [17, 16, 31], ⟨158, true, (57141/125000)⟩⟩, ⟨.polynomial 68, [55, 17, 30], ⟨578, true, (73403/250000)⟩⟩, ⟨.polynomial 5, [9, 38, 79, 10, 47], ⟨29, true, (5277/40000)⟩⟩, ⟨.polynomial 46, [81, 67, 26, 43, 54], ⟨123, true, (128059/1000000)⟩⟩, ⟨.polynomial 47, [27, 43, 79, 68, 55], ⟨138, true, (6377/50000)⟩⟩, ⟨.polynomial 48, [76, 69, 1, 43, 27], ⟨235, true, (125521/1000000)⟩⟩, ⟨.polynomial 49, [44, 1, 71, 70, 28], ⟨358, true, (6271/50000)⟩⟩]
def state16 : List Endpoint := [⟨358, true, (6271/50000)⟩, ⟨235, true, (125521/1000000)⟩, ⟨138, true, (6377/50000)⟩, ⟨123, true, (128059/1000000)⟩, ⟨29, true, (5277/40000)⟩, ⟨578, true, (73403/250000)⟩, ⟨158, true, (57141/125000)⟩, ⟨145, true, (364179/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 10, [1, 24, 75, 71, 52], ⟨356, true, (103543/1000000)⟩⟩, ⟨.polynomial 51, [77, 62, 76, 43, 10], ⟨156, true, (183803/1000000)⟩⟩, ⟨.polynomial 69, [77, 7, 43, 63, 11], ⟨568, true, (98501/1000000)⟩⟩, ⟨.polynomial 12, [78, 22, 18, 64, 12], ⟨569, true, (192927/1000000)⟩⟩, ⟨.polynomial 52, [75, 70, 4, 11, 53], ⟨345, true, (26459/200000)⟩⟩, ⟨.polynomial 70, [39, 64, 79, 47, 37], ⟨127, true, (35563/250000)⟩⟩, ⟨.polynomial 15, [10, 68, 85, 21, 60], ⟨129, true, (7383/62500)⟩⟩, ⟨.polynomial 71, [83, 89, 13, 92, 48, 37, 65], ⟨128, true, (204693/1000000)⟩⟩]
def state17 : List Endpoint := [⟨128, true, (204693/1000000)⟩, ⟨129, true, (7383/62500)⟩, ⟨127, true, (35563/250000)⟩, ⟨345, true, (26459/200000)⟩, ⟨569, true, (192927/1000000)⟩, ⟨568, true, (98501/1000000)⟩, ⟨156, true, (183803/1000000)⟩, ⟨356, true, (103543/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 72, [3, 2, 15, 35, 81, 42, 36], ⟨247, true, (224217/1000000)⟩⟩, ⟨.polynomial 17, [7, 83, 69, 24, 70, 2, 42], ⟨157, true, (196887/1000000)⟩⟩, ⟨.polynomial 57, [86, 82, 16, 88, 2, 5, 39], ⟨258, true, (208987/1000000)⟩⟩, ⟨.polynomial 58, [46, 81, 78, 41, 91, 84, 39], ⟨47, true, (106227/500000)⟩⟩, ⟨.polynomial 19, [26, 77, 87, 24, 93, 22, 62], ⟨26, true, (25653/125000)⟩⟩, ⟨.polynomial 20, [88, 77, 74, 23, 47, 78, 63], ⟨267, true, (141819/1000000)⟩⟩, ⟨.polynomial 21, [13, 78, 75, 87, 22, 79, 64], ⟨367, true, (3539/25000)⟩⟩, ⟨.polynomial 59, [28, 80, 26, 41, 45, 83, 43], ⟨46, true, (169019/1000000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (169019/1000000)⟩, ⟨367, true, (3539/25000)⟩, ⟨267, true, (141819/1000000)⟩, ⟨26, true, (25653/125000)⟩, ⟨47, true, (106227/500000)⟩, ⟨258, true, (208987/1000000)⟩, ⟨157, true, (196887/1000000)⟩, ⟨247, true, (224217/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨46, true, (169019/1000000)⟩, ⟨367, true, (3539/25000)⟩, ⟨267, true, (141819/1000000)⟩, ⟨26, true, (25653/125000)⟩, ⟨47, true, (106227/500000)⟩, ⟨258, true, (208987/1000000)⟩, ⟨157, true, (196887/1000000)⟩, ⟨247, true, (224217/1000000)⟩, ⟨129, true, (7383/62500)⟩, ⟨127, true, (35563/250000)⟩, ⟨345, true, (26459/200000)⟩, ⟨569, true, (192927/1000000)⟩, ⟨568, true, (98501/1000000)⟩, ⟨156, true, (183803/1000000)⟩, ⟨356, true, (103543/1000000)⟩, ⟨358, true, (6271/50000)⟩, ⟨235, true, (125521/1000000)⟩, ⟨123, true, (128059/1000000)⟩, ⟨257, false, (55553/125000)⟩, ⟨259, true, (70639/100000)⟩, ⟨36, true, (21483/62500)⟩, ⟨17, true, (136781/1000000)⟩, ⟨579, true, (43113/200000)⟩, ⟨37, false, (524139/1000000)⟩, ⟨479, false, (376703/1000000)⟩, ⟨136, true, (2029/6250)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25, 31, 32, 34, 35, 36, 37, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [44, 25, 15, 43, 50, 13, 26], ⟨168, true, (48161/250000)⟩⟩, ⟨.polynomial 23, [41, 3, 9, 40, 20, 39, 31], ⟨679, true, (1673/15625)⟩⟩, ⟨.polynomial 61, [46, 3, 17, 43, 52, 41, 28], ⟨678, true, (21881/200000)⟩⟩, ⟨.polynomial 24, [6, 62, 56], ⟨25, true, (48903/125000)⟩⟩, ⟨.polynomial 73, [24, 63, 18], ⟨35, true, (540271/1000000)⟩⟩, ⟨.polynomial 25, [5, 64, 51], ⟨45, true, (355019/1000000)⟩⟩, ⟨.polynomial 26, [64, 27, 12], ⟨15, true, (106667/250000)⟩⟩, ⟨.polynomial 74, [14, 16, 49], ⟨124, true, (459469/1000000)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (459469/1000000)⟩, ⟨15, true, (106667/250000)⟩, ⟨45, true, (355019/1000000)⟩, ⟨35, true, (540271/1000000)⟩, ⟨25, true, (48903/125000)⟩, ⟨678, true, (21881/200000)⟩, ⟨679, true, (1673/15625)⟩, ⟨168, true, (48161/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [61, 10, 47], ⟨257, true, (327819/1000000)⟩⟩, ⟨.polynomial 63, [62, 38, 20], ⟨269, false, (233531/500000)⟩⟩, ⟨.polynomial 29, [1, 39, 62], ⟨579, false, (33217/100000)⟩⟩, ⟨.polynomial 30, [20, 13, 49], ⟨126, true, (377071/1000000)⟩⟩, ⟨.polynomial 75, [26, 13, 51], ⟨357, true, (338103/1000000)⟩⟩, ⟨.polynomial 32, [61, 14, 51], ⟨136, true, (8189/25000)⟩⟩, ⟨.polynomial 33, [60, 57, 27], ⟨145, true, (369803/1000000)⟩⟩, ⟨.polynomial 64, [60, 39, 37], ⟨459, true, (58931/500000)⟩⟩]
def state20 : List Endpoint := [⟨459, true, (58931/500000)⟩, ⟨145, true, (369803/1000000)⟩, ⟨136, true, (8189/25000)⟩, ⟨357, true, (338103/1000000)⟩, ⟨126, true, (377071/1000000)⟩, ⟨579, false, (33217/100000)⟩, ⟨269, false, (233531/500000)⟩, ⟨257, true, (327819/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [55, 28, 13], ⟨578, true, (150453/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (106667/250000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (630197/1000000)⟩⟩, ⟨.polynomial 38, [29], ⟨135, false, (173541/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [53, 26, 41, 78, 83, 36, 37], ⟨237, true, (2617/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [51, 34, 9, 74, 77, 31, 72], ⟨346, true, (4627/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [52, 35, 10, 75, 38, 71], ⟨356, true, (1631/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 29, 32, 14, 53], ⟨127, false, (4916/15625)⟩⟩]
def state21 : List Endpoint := [⟨127, false, (4916/15625)⟩, ⟨356, true, (1631/15625)⟩, ⟨346, true, (4627/31250)⟩, ⟨237, true, (2617/25000)⟩, ⟨135, false, (173541/200000)⟩, ⟨134, false, (630197/1000000)⟩, ⟨13, true, (106667/250000)⟩, ⟨578, true, (150453/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [42, 63, 26, 77, 87, 60, 47], ⟨36, false, (119977/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [43, 64, 27, 78, 55, 1], ⟨126, false, (553893/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [44, 65, 28, 79, 80, 32], ⟨156, true, (93213/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [45, 66, 29, 80, 32, 10], ⟨568, true, (1067/10000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [57, 50, 80, 19, 59, 12], ⟨479, false, (74419/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [3, 67, 31, 38, 92, 64, 4], ⟨37, false, (829/1600)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [4, 68, 32, 39, 49, 70, 41], ⟨579, true, (221653/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 4, 17, 8, 94, 27, 93], ⟨26, true, (10279/50000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (10279/50000)⟩, ⟨579, true, (221653/1000000)⟩, ⟨37, false, (829/1600)⟩, ⟨479, false, (74419/200000)⟩, ⟨568, true, (1067/10000)⟩, ⟨156, true, (93213/500000)⟩, ⟨126, false, (553893/1000000)⟩, ⟨36, false, (119977/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 38, 80, 19, 14, 25], ⟨17, true, (142543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [61, 6, 76, 79, 94, 28, 15], ⟨36, true, (69683/200000)⟩⟩, ⟨.polynomial 0, [73, 32], ⟨259, true, (353461/500000)⟩⟩, ⟨.polynomial 39, [3, 94, 88], ⟨25, true, (19579/50000)⟩⟩, ⟨.polynomial 66, [2, 95, 13], ⟨35, true, (545799/1000000)⟩⟩, ⟨.polynomial 40, [41, 4, 79], ⟨14, true, (447997/1000000)⟩⟩, ⟨.polynomial 41, [96, 5, 44], ⟨15, true, (43243/100000)⟩⟩, ⟨.polynomial 3, [68, 91, 8], ⟨257, false, (6849/15625)⟩⟩]
def state23 : List Endpoint := [⟨257, false, (6849/15625)⟩, ⟨15, true, (43243/100000)⟩, ⟨14, true, (447997/1000000)⟩, ⟨35, true, (545799/1000000)⟩, ⟨25, true, (19579/50000)⟩, ⟨259, true, (353461/500000)⟩, ⟨36, true, (69683/200000)⟩, ⟨17, true, (142543/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨257, false, (6849/15625)⟩, ⟨15, true, (43243/100000)⟩, ⟨14, true, (447997/1000000)⟩, ⟨35, true, (545799/1000000)⟩, ⟨25, true, (19579/50000)⟩, ⟨259, true, (353461/500000)⟩, ⟨36, true, (69683/200000)⟩, ⟨579, true, (221653/1000000)⟩, ⟨37, false, (829/1600)⟩, ⟨479, false, (74419/200000)⟩, ⟨568, true, (1067/10000)⟩, ⟨156, true, (93213/500000)⟩, ⟨356, true, (1631/15625)⟩, ⟨346, true, (4627/31250)⟩, ⟨237, true, (2617/25000)⟩, ⟨135, false, (173541/200000)⟩, ⟨134, false, (630197/1000000)⟩, ⟨13, true, (106667/250000)⟩, ⟨136, true, (8189/25000)⟩, ⟨579, false, (33217/100000)⟩, ⟨269, false, (233531/500000)⟩, ⟨257, true, (327819/1000000)⟩, ⟨124, true, (459469/1000000)⟩, ⟨45, true, (355019/1000000)⟩, ⟨678, true, (21881/200000)⟩, ⟨168, true, (48161/250000)⟩, ⟨367, true, (3539/25000)⟩, ⟨258, true, (208987/1000000)⟩, ⟨157, true, (196887/1000000)⟩, ⟨129, true, (7383/62500)⟩, ⟨345, true, (26459/200000)⟩, ⟨358, true, (6271/50000)⟩, ⟨235, true, (125521/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 26, 29, 30, 31, 32, 34, 37, 39, 41, 45, 46, 48, 50, 55, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [12, 26, 46], ⟨357, true, (5296/15625)⟩⟩, ⟨.polynomial 44, [54, 51, 12], ⟨145, true, (186213/500000)⟩⟩, ⟨.polynomial 45, [13, 12, 27], ⟨158, true, (48577/100000)⟩⟩, ⟨.polynomial 68, [49, 13, 27], ⟨578, true, (61821/200000)⟩⟩, ⟨.polynomial 5, [8, 33, 73, 9, 41], ⟨29, true, (417/3125)⟩⟩, ⟨.polynomial 46, [75, 61, 22, 37, 48], ⟨123, true, (67369/500000)⟩⟩, ⟨.polynomial 47, [23, 37, 73, 62, 49], ⟨138, true, (134689/1000000)⟩⟩, ⟨.polynomial 48, [70, 63, 1, 37, 23], ⟨235, true, (1307/10000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (1307/10000)⟩, ⟨138, true, (134689/1000000)⟩, ⟨123, true, (67369/500000)⟩, ⟨29, true, (417/3125)⟩, ⟨578, true, (61821/200000)⟩, ⟨158, true, (48577/100000)⟩, ⟨145, true, (186213/500000)⟩, ⟨357, true, (5296/15625)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [38, 1, 65, 64, 24], ⟨358, true, (13069/100000)⟩⟩, ⟨.polynomial 10, [1, 20, 69, 65, 46], ⟨356, true, (105927/1000000)⟩⟩, ⟨.polynomial 76, [71, 61, 37, 8, 44], ⟨245, true, (85447/500000)⟩⟩, ⟨.polynomial 77, [0, 57, 71, 63, 11], ⟨456, true, (23863/250000)⟩⟩, ⟨.polynomial 51, [73, 58, 72, 40, 12], ⟨156, true, (37803/200000)⟩⟩, ⟨.polynomial 69, [73, 9, 40, 59, 13], ⟨568, true, (109921/1000000)⟩⟩, ⟨.polynomial 12, [74, 21, 19, 60, 14], ⟨569, true, (49253/250000)⟩⟩, ⟨.polynomial 52, [71, 66, 6, 13, 49], ⟨345, true, (135893/1000000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (135893/1000000)⟩, ⟨569, true, (49253/250000)⟩, ⟨568, true, (109921/1000000)⟩, ⟨156, true, (37803/200000)⟩, ⟨456, true, (23863/250000)⟩, ⟨245, true, (85447/500000)⟩, ⟨356, true, (105927/1000000)⟩, ⟨358, true, (13069/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 78, [33, 44, 17, 71, 31], ⟨17, true, (3579/25000)⟩⟩, ⟨.polynomial 70, [38, 61, 76, 45, 36], ⟨127, true, (29381/200000)⟩⟩, ⟨.polynomial 15, [13, 65, 82, 23, 57], ⟨129, true, (7401/62500)⟩⟩, ⟨.polynomial 71, [80, 86, 16, 89, 46, 36, 62], ⟨128, true, (226911/1000000)⟩⟩, ⟨.polynomial 72, [4, 2, 18, 34, 78, 41, 35], ⟨247, true, (23063/100000)⟩⟩, ⟨.polynomial 17, [8, 80, 66, 26, 67, 2, 41], ⟨157, true, (100987/500000)⟩⟩, ⟨.polynomial 57, [83, 79, 19, 85, 2, 6, 38], ⟨258, true, (27879/125000)⟩⟩, ⟨.polynomial 58, [46, 78, 75, 40, 88, 81, 38], ⟨47, true, (44279/200000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (44279/200000)⟩, ⟨258, true, (27879/125000)⟩, ⟨157, true, (100987/500000)⟩, ⟨247, true, (23063/100000)⟩, ⟨128, true, (226911/1000000)⟩, ⟨129, true, (7401/62500)⟩, ⟨127, true, (29381/200000)⟩, ⟨17, true, (3579/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [28, 74, 84, 26, 90, 46, 59], ⟨26, true, (106093/500000)⟩⟩, ⟨.polynomial 20, [85, 74, 71, 47, 46, 75, 60], ⟨267, true, (71893/500000)⟩⟩, ⟨.polynomial 21, [16, 75, 72, 84, 25, 76, 61], ⟨367, true, (28601/200000)⟩⟩, ⟨.polynomial 59, [30, 77, 28, 40, 44, 15, 42], ⟨46, true, (179223/1000000)⟩⟩, ⟨.polynomial 60, [79, 46, 19, 78, 85, 15, 61], ⟨168, true, (196717/1000000)⟩⟩, ⟨.polynomial 23, [76, 3, 10, 75, 34, 74, 66], ⟨679, true, (107381/1000000)⟩⟩, ⟨.polynomial 61, [81, 3, 21, 78, 87, 76, 63], ⟨678, true, (55723/500000)⟩⟩, ⟨.polynomial 24, [6, 97, 91], ⟨25, true, (199093/500000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (199093/500000)⟩, ⟨678, true, (55723/500000)⟩, ⟨679, true, (107381/1000000)⟩, ⟨168, true, (196717/1000000)⟩, ⟨46, true, (179223/1000000)⟩, ⟨367, true, (28601/200000)⟩, ⟨267, true, (71893/500000)⟩, ⟨26, true, (106093/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨25, true, (199093/500000)⟩, ⟨678, true, (55723/500000)⟩, ⟨679, true, (107381/1000000)⟩, ⟨168, true, (196717/1000000)⟩, ⟨46, true, (179223/1000000)⟩, ⟨367, true, (28601/200000)⟩, ⟨267, true, (71893/500000)⟩, ⟨47, true, (44279/200000)⟩, ⟨258, true, (27879/125000)⟩, ⟨157, true, (100987/500000)⟩, ⟨247, true, (23063/100000)⟩, ⟨129, true, (7401/62500)⟩, ⟨127, true, (29381/200000)⟩, ⟨17, true, (3579/25000)⟩, ⟨345, true, (135893/1000000)⟩, ⟨569, true, (49253/250000)⟩, ⟨568, true, (109921/1000000)⟩, ⟨156, true, (37803/200000)⟩, ⟨456, true, (23863/250000)⟩, ⟨245, true, (85447/500000)⟩, ⟨356, true, (105927/1000000)⟩, ⟨358, true, (13069/100000)⟩, ⟨235, true, (1307/10000)⟩, ⟨123, true, (67369/500000)⟩, ⟨257, false, (6849/15625)⟩, ⟨259, true, (353461/500000)⟩, ⟨36, true, (69683/200000)⟩, ⟨579, true, (221653/1000000)⟩, ⟨37, false, (829/1600)⟩, ⟨479, false, (74419/200000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 32, 37, 38, 39, 40, 41, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 73, [26, 61, 20], ⟨35, true, (273671/500000)⟩⟩, ⟨.polynomial 26, [61, 14, 10], ⟨15, true, (219067/500000)⟩⟩, ⟨.polynomial 74, [12, 14, 48], ⟨124, true, (94107/200000)⟩⟩, ⟨.polynomial 28, [58, 9, 46], ⟨257, true, (164893/500000)⟩⟩, ⟨.polynomial 63, [59, 37, 19], ⟨269, false, (462977/1000000)⟩⟩, ⟨.polynomial 29, [1, 38, 59], ⟨579, false, (330203/1000000)⟩⟩, ⟨.polynomial 30, [18, 12, 48], ⟨126, true, (383691/1000000)⟩⟩, ⟨.polynomial 75, [27, 12, 50], ⟨357, true, (85483/250000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (85483/250000)⟩, ⟨126, true, (383691/1000000)⟩, ⟨579, false, (330203/1000000)⟩, ⟨269, false, (462977/1000000)⟩, ⟨257, true, (164893/500000)⟩, ⟨124, true, (94107/200000)⟩, ⟨15, true, (219067/500000)⟩, ⟨35, true, (273671/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [58, 13, 50], ⟨136, true, (65801/200000)⟩⟩, ⟨.polynomial 33, [27, 56, 26], ⟨145, true, (377467/1000000)⟩⟩, ⟨.polynomial 79, [28, 55, 53], ⟨457, true, (70363/250000)⟩⟩, ⟨.polynomial 64, [0, 40, 38], ⟨459, true, (13101/100000)⟩⟩, ⟨.polynomial 65, [55, 28, 13], ⟨578, true, (314367/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (219067/500000)⟩⟩, ⟨.polynomial 37, [4], ⟨134, false, (622533/1000000)⟩⟩, ⟨.polynomial 38, [29], ⟨135, false, (864107/1000000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (864107/1000000)⟩, ⟨134, false, (622533/1000000)⟩, ⟨13, true, (219067/500000)⟩, ⟨578, true, (314367/1000000)⟩, ⟨459, true, (13101/100000)⟩, ⟨457, true, (70363/250000)⟩, ⟨145, true, (377467/1000000)⟩, ⟨136, true, (65801/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [53, 25, 29, 76, 81, 38, 39], ⟨237, true, (53529/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [51, 34, 10, 72, 75, 31, 70], ⟨346, true, (75009/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [52, 35, 11, 73, 40, 69], ⟨356, true, (10633/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 28, 31, 15, 53], ⟨127, false, (30757/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [44, 63, 26, 75, 85, 60, 48], ⟨36, false, (594767/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [45, 64, 27, 76, 55, 1], ⟨126, false, (34277/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [46, 65, 28, 77, 41, 11], ⟨456, true, (23993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [47, 66, 29, 78, 79, 32], ⟨156, true, (38019/200000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (38019/200000)⟩, ⟨456, true, (23993/250000)⟩, ⟨126, false, (34277/62500)⟩, ⟨36, false, (594767/1000000)⟩, ⟨127, false, (30757/100000)⟩, ⟨356, true, (10633/100000)⟩, ⟨346, true, (75009/500000)⟩, ⟨237, true, (53529/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [48, 67, 30, 79, 32, 11], ⟨568, true, (114017/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [58, 52, 79, 21, 60, 13], ⟨479, false, (184091/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [4, 68, 32, 38, 91, 65, 5], ⟨37, false, (32177/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 69, 33, 39, 52, 71, 42], ⟨579, true, (112483/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 37, 78, 20, 14, 26], ⟨17, true, (74781/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [61, 5, 76, 6, 92, 28, 15], ⟨36, true, (352253/1000000)⟩⟩, ⟨.polynomial 0, [73, 32], ⟨259, true, (707231/1000000)⟩⟩, ⟨.polynomial 66, [1, 92, 12], ⟨35, true, (551583/1000000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (551583/1000000)⟩, ⟨259, true, (707231/1000000)⟩, ⟨36, true, (352253/1000000)⟩, ⟨17, true, (74781/500000)⟩, ⟨579, true, (112483/500000)⟩, ⟨37, false, (32177/62500)⟩, ⟨479, false, (184091/500000)⟩, ⟨568, true, (114017/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 80, [36, 93, 9], ⟨45, true, (73639/200000)⟩⟩, ⟨.polynomial 40, [40, 4, 79], ⟨14, true, (463957/1000000)⟩⟩, ⟨.polynomial 41, [94, 5, 43], ⟨15, true, (55567/125000)⟩⟩, ⟨.polynomial 3, [68, 89, 7], ⟨257, false, (435023/1000000)⟩⟩, ⟨.polynomial 43, [17, 41, 79], ⟨357, true, (68467/200000)⟩⟩, ⟨.polynomial 44, [14, 84, 13], ⟨145, true, (379067/1000000)⟩⟩, ⟨.polynomial 81, [15, 83, 81], ⟨457, true, (70493/250000)⟩⟩, ⟨.polynomial 45, [15, 14, 42], ⟨158, true, (500829/1000000)⟩⟩]
def state32 : List Endpoint := [⟨158, true, (500829/1000000)⟩, ⟨457, true, (70493/250000)⟩, ⟨145, true, (379067/1000000)⟩, ⟨357, true, (68467/200000)⟩, ⟨257, false, (435023/1000000)⟩, ⟨15, true, (55567/125000)⟩, ⟨14, true, (463957/1000000)⟩, ⟨45, true, (73639/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨158, true, (500829/1000000)⟩, ⟨457, true, (70493/250000)⟩, ⟨145, true, (379067/1000000)⟩, ⟨357, true, (68467/200000)⟩, ⟨257, false, (435023/1000000)⟩, ⟨15, true, (55567/125000)⟩, ⟨14, true, (463957/1000000)⟩, ⟨45, true, (73639/200000)⟩, ⟨35, true, (551583/1000000)⟩, ⟨259, true, (707231/1000000)⟩, ⟨36, true, (352253/1000000)⟩, ⟨579, true, (112483/500000)⟩, ⟨37, false, (32177/62500)⟩, ⟨479, false, (184091/500000)⟩, ⟨568, true, (114017/1000000)⟩, ⟨156, true, (38019/200000)⟩, ⟨346, true, (75009/500000)⟩, ⟨237, true, (53529/500000)⟩, ⟨135, false, (864107/1000000)⟩, ⟨134, false, (622533/1000000)⟩, ⟨13, true, (219067/500000)⟩, ⟨136, true, (65801/200000)⟩, ⟨579, false, (330203/1000000)⟩, ⟨269, false, (462977/1000000)⟩, ⟨257, true, (164893/500000)⟩, ⟨124, true, (94107/200000)⟩, ⟨25, true, (199093/500000)⟩, ⟨678, true, (55723/500000)⟩, ⟨258, true, (27879/125000)⟩, ⟨157, true, (100987/500000)⟩, ⟨129, true, (7401/62500)⟩, ⟨345, true, (135893/1000000)⟩, ⟨358, true, (13069/100000)⟩, ⟨235, true, (1307/10000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 31, 34, 35, 36, 37, 40, 41, 48, 49, 51, 54, 61, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [47, 14, 27], ⟨578, true, (318463/1000000)⟩⟩, ⟨.polynomial 5, [27, 31, 69, 10, 39], ⟨29, true, (6727/50000)⟩⟩, ⟨.polynomial 46, [71, 57, 22, 35, 46], ⟨123, true, (138969/1000000)⟩⟩, ⟨.polynomial 47, [23, 35, 69, 58, 47], ⟨138, true, (34741/250000)⟩⟩, ⟨.polynomial 48, [66, 59, 1, 35, 23], ⟨235, true, (33503/250000)⟩⟩, ⟨.polynomial 49, [36, 1, 61, 60, 24], ⟨358, true, (13401/100000)⟩⟩, ⟨.polynomial 10, [1, 21, 65, 61, 44], ⟨356, true, (6703/62500)⟩⟩, ⟨.polynomial 76, [67, 59, 35, 9, 42], ⟨245, true, (3579/20000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (3579/20000)⟩, ⟨356, true, (6703/62500)⟩, ⟨358, true, (13401/100000)⟩, ⟨235, true, (33503/250000)⟩, ⟨138, true, (34741/250000)⟩, ⟨123, true, (138969/1000000)⟩, ⟨29, true, (6727/50000)⟩, ⟨578, true, (318463/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 77, [0, 55, 67, 9, 12], ⟨456, true, (12317/125000)⟩⟩, ⟨.polynomial 51, [69, 56, 68, 38, 13], ⟨156, true, (95771/500000)⟩⟩, ⟨.polynomial 69, [69, 9, 38, 57, 14], ⟨568, true, (115761/1000000)⟩⟩, ⟨.polynomial 12, [70, 22, 20, 58, 15], ⟨569, true, (99643/500000)⟩⟩, ⟨.polynomial 52, [67, 64, 6, 14, 47], ⟨345, true, (27689/200000)⟩⟩, ⟨.polynomial 78, [33, 42, 18, 67, 31], ⟨17, true, (150251/1000000)⟩⟩, ⟨.polynomial 70, [38, 59, 72, 43, 36], ⟨127, true, (149767/1000000)⟩⟩, ⟨.polynomial 15, [13, 63, 78, 24, 55], ⟨129, true, (23723/200000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (23723/200000)⟩, ⟨127, true, (149767/1000000)⟩, ⟨17, true, (150251/1000000)⟩, ⟨345, true, (27689/200000)⟩, ⟨569, true, (99643/500000)⟩, ⟨568, true, (115761/1000000)⟩, ⟨156, true, (95771/500000)⟩, ⟨456, true, (12317/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [76, 82, 16, 85, 44, 36, 60], ⟨128, true, (29783/125000)⟩⟩, ⟨.polynomial 72, [4, 2, 19, 34, 74, 41, 35], ⟨247, true, (235311/1000000)⟩⟩, ⟨.polynomial 17, [8, 76, 64, 27, 65, 2, 41], ⟨157, true, (102183/500000)⟩⟩, ⟨.polynomial 57, [79, 75, 19, 81, 2, 6, 38], ⟨258, true, (115741/500000)⟩⟩, ⟨.polynomial 58, [27, 74, 21, 40, 84, 77, 38], ⟨47, true, (14309/62500)⟩⟩, ⟨.polynomial 19, [47, 72, 80, 27, 86, 46, 57], ⟨26, true, (217679/1000000)⟩⟩, ⟨.polynomial 20, [81, 72, 69, 47, 46, 73, 58], ⟨267, true, (72957/500000)⟩⟩, ⟨.polynomial 21, [16, 73, 70, 80, 26, 74, 59], ⟨367, true, (71887/500000)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (71887/500000)⟩, ⟨267, true, (72957/500000)⟩, ⟨26, true, (217679/1000000)⟩, ⟨47, true, (14309/62500)⟩, ⟨258, true, (115741/500000)⟩, ⟨157, true, (102183/500000)⟩, ⟨247, true, (235311/1000000)⟩, ⟨128, true, (29783/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 59, [32, 75, 29, 40, 44, 15, 42], ⟨46, true, (186501/1000000)⟩⟩, ⟨.polynomial 60, [77, 46, 19, 76, 81, 15, 59], ⟨168, true, (198933/1000000)⟩⟩, ⟨.polynomial 23, [74, 3, 10, 73, 35, 72, 64], ⟨679, true, (107673/1000000)⟩⟩, ⟨.polynomial 61, [79, 3, 21, 76, 83, 74, 61], ⟨678, true, (112689/1000000)⟩⟩, ⟨.polynomial 24, [6, 93, 87], ⟨25, true, (403679/1000000)⟩⟩, ⟨.polynomial 73, [39, 94, 22], ⟨35, true, (552501/1000000)⟩⟩, ⟨.polynomial 26, [94, 16, 11], ⟨15, true, (447617/1000000)⟩⟩, ⟨.polynomial 74, [13, 16, 81], ⟨124, true, (239039/500000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (239039/500000)⟩, ⟨15, true, (447617/1000000)⟩, ⟨35, true, (552501/1000000)⟩, ⟨25, true, (403679/1000000)⟩, ⟨678, true, (112689/1000000)⟩, ⟨679, true, (107673/1000000)⟩, ⟨168, true, (198933/1000000)⟩, ⟨46, true, (186501/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨124, true, (239039/500000)⟩, ⟨15, true, (447617/1000000)⟩, ⟨35, true, (552501/1000000)⟩, ⟨25, true, (403679/1000000)⟩, ⟨678, true, (112689/1000000)⟩, ⟨679, true, (107673/1000000)⟩, ⟨168, true, (198933/1000000)⟩, ⟨46, true, (186501/1000000)⟩, ⟨367, true, (71887/500000)⟩, ⟨267, true, (72957/500000)⟩, ⟨47, true, (14309/62500)⟩, ⟨258, true, (115741/500000)⟩, ⟨157, true, (102183/500000)⟩, ⟨129, true, (23723/200000)⟩, ⟨127, true, (149767/1000000)⟩, ⟨17, true, (150251/1000000)⟩, ⟨345, true, (27689/200000)⟩, ⟨569, true, (99643/500000)⟩, ⟨568, true, (115761/1000000)⟩, ⟨156, true, (95771/500000)⟩, ⟨456, true, (12317/125000)⟩, ⟨245, true, (3579/20000)⟩, ⟨356, true, (6703/62500)⟩, ⟨358, true, (13401/100000)⟩, ⟨235, true, (33503/250000)⟩, ⟨123, true, (138969/1000000)⟩, ⟨257, false, (435023/1000000)⟩, ⟨259, true, (707231/1000000)⟩, ⟨579, true, (112483/500000)⟩, ⟨37, false, (32177/62500)⟩, ⟨479, false, (184091/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 36, 41, 43, 44, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [56, 9, 44], ⟨257, true, (165957/500000)⟩⟩, ⟨.polynomial 63, [57, 35, 18], ⟨269, false, (460703/1000000)⟩⟩, ⟨.polynomial 29, [1, 36, 57], ⟨579, false, (13123/40000)⟩⟩, ⟨.polynomial 30, [17, 12, 46], ⟨126, true, (388681/1000000)⟩⟩, ⟨.polynomial 75, [26, 12, 48], ⟨357, true, (172011/500000)⟩⟩, ⟨.polynomial 32, [56, 13, 48], ⟨136, true, (164887/500000)⟩⟩, ⟨.polynomial 33, [26, 54, 25], ⟨145, true, (191539/500000)⟩⟩, ⟨.polynomial 79, [27, 53, 51], ⟨457, true, (35567/125000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (35567/125000)⟩, ⟨145, true, (191539/500000)⟩, ⟨136, true, (164887/500000)⟩, ⟨357, true, (172011/500000)⟩, ⟨126, true, (388681/1000000)⟩, ⟨579, false, (13123/40000)⟩, ⟨269, false, (460703/1000000)⟩, ⟨257, true, (165957/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [0, 38, 36], ⟨459, true, (3533/25000)⟩⟩, ⟨.polynomial 65, [53, 27, 13], ⟨578, true, (6429/20000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (447617/1000000)⟩⟩, ⟨.polynomial 37, [4], ⟨134, false, (308461/500000)⟩⟩, ⟨.polynomial 38, [28], ⟨135, false, (172311/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [51, 25, 28, 74, 79, 37, 38], ⟨237, true, (54407/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [49, 33, 10, 70, 73, 30, 68], ⟨346, true, (30291/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [50, 34, 11, 71, 39, 67], ⟨356, true, (107479/1000000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (107479/1000000)⟩, ⟨346, true, (30291/200000)⟩, ⟨237, true, (54407/500000)⟩, ⟨135, false, (172311/200000)⟩, ⟨134, false, (308461/500000)⟩, ⟨13, true, (447617/1000000)⟩, ⟨578, true, (6429/20000)⟩, ⟨459, true, (3533/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [51, 28, 30, 15, 51], ⟨127, false, (6061/20000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [43, 61, 26, 73, 83, 58, 46], ⟨36, false, (295959/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [44, 62, 27, 74, 53, 1], ⟨126, false, (2181/4000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [45, 63, 28, 75, 40, 11], ⟨456, true, (24771/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [46, 64, 29, 76, 77, 32], ⟨156, true, (96027/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [47, 65, 30, 77, 32, 11], ⟨568, true, (59103/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [56, 50, 77, 21, 58, 13], ⟨479, false, (364431/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [4, 66, 32, 37, 89, 63, 5], ⟨37, false, (25643/50000)⟩⟩]
def state39 : List Endpoint := [⟨37, false, (25643/50000)⟩, ⟨479, false, (364431/1000000)⟩, ⟨568, true, (59103/500000)⟩, ⟨156, true, (96027/500000)⟩, ⟨456, true, (24771/250000)⟩, ⟨126, false, (2181/4000)⟩, ⟨36, false, (295959/500000)⟩, ⟨127, false, (6061/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 67, 33, 38, 51, 69, 41], ⟨579, true, (226959/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 37, 76, 20, 14, 26], ⟨17, true, (30899/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [59, 5, 74, 6, 90, 28, 15], ⟨36, true, (71119/200000)⟩⟩, ⟨.polynomial 0, [71, 32], ⟨259, true, (707523/1000000)⟩⟩, ⟨.polynomial 66, [1, 90, 12], ⟨35, true, (278037/500000)⟩⟩, ⟨.polynomial 80, [36, 91, 9], ⟨45, true, (75717/200000)⟩⟩, ⟨.polynomial 40, [40, 4, 77], ⟨14, true, (476439/1000000)⟩⟩, ⟨.polynomial 41, [92, 5, 43], ⟨15, true, (451861/1000000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (451861/1000000)⟩, ⟨14, true, (476439/1000000)⟩, ⟨45, true, (75717/200000)⟩, ⟨35, true, (278037/500000)⟩, ⟨259, true, (707523/1000000)⟩, ⟨36, true, (71119/200000)⟩, ⟨17, true, (30899/200000)⟩, ⟨579, true, (226959/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 3, [66, 87, 7], ⟨257, false, (43303/100000)⟩⟩, ⟨.polynomial 43, [17, 41, 77], ⟨357, true, (344253/1000000)⟩⟩, ⟨.polynomial 44, [14, 82, 13], ⟨145, true, (192069/500000)⟩⟩, ⟨.polynomial 81, [15, 81, 79], ⟨457, true, (71271/250000)⟩⟩, ⟨.polynomial 45, [15, 14, 42], ⟨158, true, (509193/1000000)⟩⟩, ⟨.polynomial 68, [81, 15, 41], ⟨578, true, (64779/200000)⟩⟩, ⟨.polynomial 5, [41, 51, 103, 10, 73], ⟨29, true, (135443/1000000)⟩⟩, ⟨.polynomial 46, [105, 91, 28, 63, 80], ⟨123, true, (5683/40000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (5683/40000)⟩, ⟨29, true, (135443/1000000)⟩, ⟨578, true, (64779/200000)⟩, ⟨158, true, (509193/1000000)⟩, ⟨457, true, (71271/250000)⟩, ⟨145, true, (192069/500000)⟩, ⟨357, true, (344253/1000000)⟩, ⟨257, false, (43303/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨123, true, (5683/40000)⟩, ⟨29, true, (135443/1000000)⟩, ⟨578, true, (64779/200000)⟩, ⟨158, true, (509193/1000000)⟩, ⟨457, true, (71271/250000)⟩, ⟨145, true, (192069/500000)⟩, ⟨357, true, (344253/1000000)⟩, ⟨257, false, (43303/100000)⟩, ⟨15, true, (451861/1000000)⟩, ⟨14, true, (476439/1000000)⟩, ⟨45, true, (75717/200000)⟩, ⟨35, true, (278037/500000)⟩, ⟨259, true, (707523/1000000)⟩, ⟨36, true, (71119/200000)⟩, ⟨579, true, (226959/1000000)⟩, ⟨37, false, (25643/50000)⟩, ⟨479, false, (364431/1000000)⟩, ⟨156, true, (96027/500000)⟩, ⟨346, true, (30291/200000)⟩, ⟨237, true, (54407/500000)⟩, ⟨135, false, (172311/200000)⟩, ⟨134, false, (308461/500000)⟩, ⟨13, true, (447617/1000000)⟩, ⟨136, true, (164887/500000)⟩, ⟨579, false, (13123/40000)⟩, ⟨269, false, (460703/1000000)⟩, ⟨257, true, (165957/500000)⟩, ⟨124, true, (239039/500000)⟩, ⟨25, true, (403679/1000000)⟩, ⟨258, true, (115741/500000)⟩, ⟨157, true, (102183/500000)⟩, ⟨345, true, (27689/200000)⟩, ⟨358, true, (13401/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 25, 26, 27, 28, 29, 34, 37, 38, 39, 40, 43, 51, 52, 56, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 47, [22, 32, 65, 54, 43], ⟨138, true, (71037/500000)⟩⟩, ⟨.polynomial 48, [62, 55, 1, 32, 22], ⟨235, true, (68251/500000)⟩⟩, ⟨.polynomial 49, [33, 1, 57, 56, 23], ⟨358, true, (68251/500000)⟩⟩, ⟨.polynomial 50, [59, 54, 58, 8, 36], ⟨148, true, (247627/1000000)⟩⟩, ⟨.polynomial 10, [2, 21, 62, 58, 41], ⟨356, true, (108131/1000000)⟩⟩, ⟨.polynomial 76, [64, 56, 34, 10, 39], ⟨245, true, (46051/250000)⟩⟩, ⟨.polynomial 77, [0, 52, 64, 10, 13], ⟨456, true, (50393/500000)⟩⟩, ⟨.polynomial 51, [66, 53, 65, 37, 14], ⟨156, true, (96469/500000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (96469/500000)⟩, ⟨456, true, (50393/500000)⟩, ⟨245, true, (46051/250000)⟩, ⟨356, true, (108131/1000000)⟩, ⟨148, true, (247627/1000000)⟩, ⟨358, true, (68251/500000)⟩, ⟨235, true, (68251/500000)⟩, ⟨138, true, (71037/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [66, 10, 37, 54, 15], ⟨568, true, (4771/40000)⟩⟩, ⟨.polynomial 12, [67, 23, 21, 55, 16], ⟨569, true, (100347/500000)⟩⟩, ⟨.polynomial 52, [64, 61, 7, 15, 44], ⟨345, true, (14041/100000)⟩⟩, ⟨.polynomial 78, [33, 41, 19, 64, 31], ⟨17, true, (154953/1000000)⟩⟩, ⟨.polynomial 70, [38, 56, 69, 42, 36], ⟨127, true, (7601/50000)⟩⟩, ⟨.polynomial 15, [14, 60, 75, 25, 52], ⟨129, true, (118783/1000000)⟩⟩, ⟨.polynomial 71, [73, 79, 17, 82, 43, 36, 57], ⟨128, true, (245879/1000000)⟩⟩, ⟨.polynomial 72, [4, 2, 20, 34, 71, 41, 35], ⟨247, true, (239193/1000000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (239193/1000000)⟩, ⟨128, true, (245879/1000000)⟩, ⟨129, true, (118783/1000000)⟩, ⟨127, true, (7601/50000)⟩, ⟨17, true, (154953/1000000)⟩, ⟨345, true, (14041/100000)⟩, ⟨569, true, (100347/500000)⟩, ⟨568, true, (4771/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 17, [8, 73, 61, 28, 62, 2, 41], ⟨157, true, (823/4000)⟩⟩, ⟨.polynomial 57, [76, 72, 20, 78, 2, 6, 38], ⟨258, true, (11867/50000)⟩⟩, ⟨.polynomial 58, [28, 71, 22, 40, 81, 74, 38], ⟨47, true, (29433/125000)⟩⟩, ⟨.polynomial 19, [47, 69, 77, 28, 83, 46, 54], ⟨26, true, (221847/1000000)⟩⟩, ⟨.polynomial 20, [78, 69, 66, 47, 46, 70, 55], ⟨267, true, (73747/500000)⟩⟩, ⟨.polynomial 21, [16, 70, 67, 77, 27, 71, 56], ⟨367, true, (18029/125000)⟩⟩, ⟨.polynomial 59, [33, 72, 30, 40, 44, 15, 42], ⟨46, true, (191821/1000000)⟩⟩, ⟨.polynomial 60, [74, 46, 20, 73, 78, 15, 56], ⟨168, true, (200349/1000000)⟩⟩]
def state44 : List Endpoint := [⟨168, true, (200349/1000000)⟩, ⟨46, true, (191821/1000000)⟩, ⟨367, true, (18029/125000)⟩, ⟨267, true, (73747/500000)⟩, ⟨26, true, (221847/1000000)⟩, ⟨47, true, (29433/125000)⟩, ⟨258, true, (11867/50000)⟩, ⟨157, true, (823/4000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [71, 3, 10, 70, 36, 69, 61], ⟨679, true, (107899/1000000)⟩⟩, ⟨.polynomial 61, [76, 3, 22, 73, 80, 71, 58], ⟨678, true, (22717/200000)⟩⟩, ⟨.polynomial 24, [6, 90, 84], ⟨25, true, (407847/1000000)⟩⟩, ⟨.polynomial 73, [40, 91, 22], ⟨35, true, (278363/500000)⟩⟩, ⟨.polynomial 26, [91, 16, 11], ⟨15, true, (453703/1000000)⟩⟩, ⟨.polynomial 74, [13, 16, 78], ⟨124, true, (484213/1000000)⟩⟩, ⟨.polynomial 28, [88, 9, 76], ⟨257, true, (166747/500000)⟩⟩, ⟨.polynomial 63, [89, 67, 21], ⟨269, false, (91859/200000)⟩⟩]
def state45 : List Endpoint := [⟨269, false, (91859/200000)⟩, ⟨257, true, (166747/500000)⟩, ⟨124, true, (484213/1000000)⟩, ⟨15, true, (453703/1000000)⟩, ⟨35, true, (278363/500000)⟩, ⟨25, true, (407847/1000000)⟩, ⟨678, true, (22717/200000)⟩, ⟨679, true, (107899/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [1, 68, 89], ⟨579, false, (65299/200000)⟩⟩, ⟨.polynomial 30, [20, 12, 78], ⟨126, true, (196257/500000)⟩⟩, ⟨.polynomial 75, [29, 12, 80], ⟨357, true, (345363/1000000)⟩⟩, ⟨.polynomial 32, [88, 13, 80], ⟨136, true, (41279/125000)⟩⟩, ⟨.polynomial 33, [29, 86, 28], ⟨145, true, (96681/250000)⟩⟩, ⟨.polynomial 79, [30, 85, 83], ⟨457, true, (143393/500000)⟩⟩, ⟨.polynomial 64, [0, 54, 52], ⟨459, true, (74657/500000)⟩⟩, ⟨.polynomial 65, [85, 30, 13], ⟨578, true, (16293/50000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (16293/50000)⟩, ⟨459, true, (74657/500000)⟩, ⟨457, true, (143393/500000)⟩, ⟨145, true, (96681/250000)⟩, ⟨136, true, (41279/125000)⟩, ⟨357, true, (345363/1000000)⟩, ⟨126, true, (196257/500000)⟩, ⟨579, false, (65299/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨578, true, (16293/50000)⟩, ⟨459, true, (74657/500000)⟩, ⟨457, true, (143393/500000)⟩, ⟨145, true, (96681/250000)⟩, ⟨136, true, (41279/125000)⟩, ⟨357, true, (345363/1000000)⟩, ⟨126, true, (196257/500000)⟩, ⟨579, false, (65299/200000)⟩, ⟨269, false, (91859/200000)⟩, ⟨257, true, (166747/500000)⟩, ⟨124, true, (484213/1000000)⟩, ⟨15, true, (453703/1000000)⟩, ⟨35, true, (278363/500000)⟩, ⟨25, true, (407847/1000000)⟩, ⟨678, true, (22717/200000)⟩, ⟨679, true, (107899/1000000)⟩, ⟨168, true, (200349/1000000)⟩, ⟨46, true, (191821/1000000)⟩, ⟨267, true, (73747/500000)⟩, ⟨47, true, (29433/125000)⟩, ⟨258, true, (11867/50000)⟩, ⟨157, true, (823/4000)⟩, ⟨129, true, (118783/1000000)⟩, ⟨127, true, (7601/50000)⟩, ⟨17, true, (154953/1000000)⟩, ⟨345, true, (14041/100000)⟩, ⟨569, true, (100347/500000)⟩, ⟨156, true, (96469/500000)⟩, ⟨245, true, (46051/250000)⟩, ⟨148, true, (247627/1000000)⟩, ⟨358, true, (68251/500000)⟩, ⟨235, true, (68251/500000)⟩, ⟨123, true, (5683/40000)⟩, ⟨257, false, (43303/100000)⟩, ⟨259, true, (707523/1000000)⟩, ⟨579, true, (226959/1000000)⟩, ⟨37, false, (25643/50000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 40, 47, 52, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [11], ⟨13, true, (453703/1000000)⟩⟩, ⟨.polynomial 37, [4], ⟨134, false, (153319/250000)⟩⟩, ⟨.polynomial 38, [27], ⟨135, false, (85959/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [47, 24, 27, 70, 75, 34, 35], ⟨237, true, (6883/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [45, 31, 10, 66, 69, 29, 64], ⟨346, true, (76291/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [46, 32, 11, 67, 36, 63], ⟨356, true, (4331/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [47, 27, 29, 15, 47], ⟨127, false, (150043/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [40, 57, 25, 69, 79, 54, 43], ⟨36, false, (73773/125000)⟩⟩]
def state47 : List Endpoint := [⟨36, false, (73773/125000)⟩, ⟨127, false, (150043/500000)⟩, ⟨356, true, (4331/40000)⟩, ⟨346, true, (76291/500000)⟩, ⟨237, true, (6883/62500)⟩, ⟨135, false, (85959/100000)⟩, ⟨134, false, (153319/250000)⟩, ⟨13, true, (453703/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [41, 58, 26, 70, 49, 1], ⟨126, false, (27163/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [42, 59, 27, 71, 37, 11], ⟨456, true, (3161/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [43, 60, 28, 72, 73, 31], ⟨156, true, (38647/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [44, 61, 29, 73, 31, 11], ⟨568, true, (30239/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [52, 47, 73, 21, 54, 13], ⟨479, false, (72321/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [4, 62, 31, 36, 85, 59, 5], ⟨37, false, (511553/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 63, 32, 37, 48, 65, 40], ⟨579, true, (45667/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 36, 72, 20, 14, 26], ⟨17, true, (39421/250000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (39421/250000)⟩, ⟨579, true, (45667/200000)⟩, ⟨37, false, (511553/1000000)⟩, ⟨479, false, (72321/200000)⟩, ⟨568, true, (30239/250000)⟩, ⟨156, true, (38647/200000)⟩, ⟨456, true, (3161/31250)⟩, ⟨126, false, (27163/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [55, 5, 70, 6, 86, 28, 15], ⟨36, true, (89491/250000)⟩⟩, ⟨.polynomial 0, [67, 32], ⟨259, true, (707749/1000000)⟩⟩, ⟨.polynomial 66, [1, 86, 12], ⟨35, true, (559239/1000000)⟩⟩, ⟨.polynomial 80, [36, 87, 9], ⟨45, true, (385973/1000000)⟩⟩, ⟨.polynomial 40, [39, 4, 73], ⟨14, true, (121537/250000)⟩⟩, ⟨.polynomial 41, [88, 5, 42], ⟨15, true, (228217/500000)⟩⟩, ⟨.polynomial 3, [62, 83, 7], ⟨257, false, (215827/500000)⟩⟩, ⟨.polynomial 44, [13, 77, 12], ⟨145, true, (387387/1000000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (387387/1000000)⟩, ⟨257, false, (215827/500000)⟩, ⟨15, true, (228217/500000)⟩, ⟨14, true, (121537/250000)⟩, ⟨45, true, (385973/1000000)⟩, ⟨35, true, (559239/1000000)⟩, ⟨259, true, (707749/1000000)⟩, ⟨36, true, (89491/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 81, [14, 76, 74], ⟨457, true, (17947/62500)⟩⟩, ⟨.polynomial 45, [14, 13, 41], ⟨158, true, (25727/50000)⟩⟩, ⟨.polynomial 68, [76, 14, 40], ⟨578, true, (327541/1000000)⟩⟩, ⟨.polynomial 5, [40, 49, 98, 9, 68], ⟨29, true, (136139/1000000)⟩⟩, ⟨.polynomial 46, [100, 86, 27, 59, 75], ⟨123, true, (72147/500000)⟩⟩, ⟨.polynomial 47, [28, 59, 98, 87, 76], ⟨138, true, (72147/500000)⟩⟩, ⟨.polynomial 48, [95, 88, 1, 55, 28], ⟨235, true, (138277/1000000)⟩⟩, ⟨.polynomial 49, [56, 1, 90, 89, 29], ⟨358, true, (138277/1000000)⟩⟩]
def state50 : List Endpoint := [⟨358, true, (138277/1000000)⟩, ⟨235, true, (138277/1000000)⟩, ⟨138, true, (72147/500000)⟩, ⟨123, true, (72147/500000)⟩, ⟨29, true, (136139/1000000)⟩, ⟨578, true, (327541/1000000)⟩, ⟨158, true, (25727/50000)⟩, ⟨457, true, (17947/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨358, true, (138277/1000000)⟩, ⟨235, true, (138277/1000000)⟩, ⟨123, true, (72147/500000)⟩, ⟨29, true, (136139/1000000)⟩, ⟨578, true, (327541/1000000)⟩, ⟨158, true, (25727/50000)⟩, ⟨457, true, (17947/62500)⟩, ⟨145, true, (387387/1000000)⟩, ⟨257, false, (215827/500000)⟩, ⟨15, true, (228217/500000)⟩, ⟨14, true, (121537/250000)⟩, ⟨45, true, (385973/1000000)⟩, ⟨35, true, (559239/1000000)⟩, ⟨259, true, (707749/1000000)⟩, ⟨36, true, (89491/250000)⟩, ⟨579, true, (45667/200000)⟩, ⟨37, false, (511553/1000000)⟩, ⟨479, false, (72321/200000)⟩, ⟨156, true, (38647/200000)⟩, ⟨346, true, (76291/500000)⟩, ⟨237, true, (6883/62500)⟩, ⟨135, false, (85959/100000)⟩, ⟨134, false, (153319/250000)⟩, ⟨13, true, (453703/1000000)⟩, ⟨136, true, (41279/125000)⟩, ⟨579, false, (65299/200000)⟩, ⟨269, false, (91859/200000)⟩, ⟨257, true, (166747/500000)⟩, ⟨124, true, (484213/1000000)⟩, ⟨25, true, (407847/1000000)⟩, ⟨258, true, (11867/50000)⟩, ⟨157, true, (823/4000)⟩, ⟨148, true, (247627/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 27, 28, 29, 30, 31, 36, 39, 40, 41, 42, 45, 52, 53, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 82, [61, 32, 28, 55, 22], ⟨248, true, (110979/1000000)⟩⟩, ⟨.polynomial 50, [57, 52, 56, 8, 34], ⟨148, true, (124307/500000)⟩⟩, ⟨.polynomial 10, [3, 20, 60, 56, 39], ⟨356, true, (108731/1000000)⟩⟩, ⟨.polynomial 76, [62, 54, 33, 10, 37], ⟨245, true, (187831/1000000)⟩⟩, ⟨.polynomial 77, [0, 50, 62, 10, 12], ⟨456, true, (20467/200000)⟩⟩, ⟨.polynomial 51, [64, 51, 63, 36, 13], ⟨156, true, (193851/1000000)⟩⟩, ⟨.polynomial 69, [64, 10, 36, 52, 14], ⟨568, true, (121703/1000000)⟩⟩, ⟨.polynomial 12, [65, 22, 20, 53, 15], ⟨569, true, (201679/1000000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (201679/1000000)⟩, ⟨568, true, (121703/1000000)⟩, ⟨156, true, (193851/1000000)⟩, ⟨456, true, (20467/200000)⟩, ⟨245, true, (187831/1000000)⟩, ⟨356, true, (108731/1000000)⟩, ⟨148, true, (124307/500000)⟩, ⟨248, true, (110979/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 52, [62, 59, 8, 15, 42], ⟨345, true, (17721/125000)⟩⟩, ⟨.polynomial 78, [32, 40, 18, 62, 30], ⟨17, true, (157979/1000000)⟩⟩, ⟨.polynomial 70, [37, 54, 67, 41, 35], ⟨127, true, (96/625)⟩⟩, ⟨.polynomial 15, [14, 58, 73, 24, 50], ⟨129, true, (118913/1000000)⟩⟩, ⟨.polynomial 71, [71, 77, 17, 80, 42, 35, 55], ⟨128, true, (125543/500000)⟩⟩, ⟨.polynomial 72, [4, 2, 20, 33, 69, 40, 34], ⟨247, true, (60509/250000)⟩⟩, ⟨.polynomial 83, [5, 1, 21, 74, 68, 13, 36], ⟨258, true, (121187/500000)⟩⟩, ⟨.polynomial 17, [9, 72, 60, 28, 61, 3, 41], ⟨157, true, (206637/1000000)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (206637/1000000)⟩, ⟨258, true, (121187/500000)⟩, ⟨247, true, (60509/250000)⟩, ⟨128, true, (125543/500000)⟩, ⟨129, true, (118913/1000000)⟩, ⟨127, true, (96/625)⟩, ⟨17, true, (157979/1000000)⟩, ⟨345, true, (17721/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 58, [27, 69, 22, 39, 79, 72, 37], ⟨47, true, (29989/125000)⟩⟩, ⟨.polynomial 84, [81, 70, 63, 40, 80, 41, 38], ⟨67, true, (23719/250000)⟩⟩, ⟨.polynomial 19, [47, 68, 76, 28, 82, 46, 53], ⟨26, true, (56279/250000)⟩⟩, ⟨.polynomial 20, [77, 68, 65, 47, 46, 69, 54], ⟨267, true, (74377/500000)⟩⟩, ⟨.polynomial 59, [32, 70, 29, 39, 43, 15, 41], ⟨46, true, (97769/500000)⟩⟩, ⟨.polynomial 60, [72, 45, 21, 71, 76, 15, 54], ⟨168, true, (40261/200000)⟩⟩, ⟨.polynomial 85, [88, 67, 78, 4, 45, 70, 63], ⟨367, true, (72617/500000)⟩⟩, ⟨.polynomial 23, [70, 3, 11, 69, 36, 68, 60], ⟨679, true, (54039/500000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (54039/500000)⟩, ⟨367, true, (72617/500000)⟩, ⟨168, true, (40261/200000)⟩, ⟨46, true, (97769/500000)⟩, ⟨267, true, (74377/500000)⟩, ⟨26, true, (56279/250000)⟩, ⟨67, true, (23719/250000)⟩, ⟨47, true, (29989/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [75, 1, 24, 72, 79, 70, 57], ⟨678, true, (114429/1000000)⟩⟩, ⟨.polynomial 24, [6, 89, 83], ⟨25, true, (102779/250000)⟩⟩, ⟨.polynomial 73, [40, 90, 23], ⟨35, true, (111939/200000)⟩⟩, ⟨.polynomial 26, [90, 17, 11], ⟨15, true, (28601/62500)⟩⟩, ⟨.polynomial 74, [14, 17, 77], ⟨124, true, (122159/250000)⟩⟩, ⟨.polynomial 28, [87, 9, 75], ⟨257, true, (167377/500000)⟩⟩, ⟨.polynomial 63, [88, 66, 22], ⟨269, false, (45831/100000)⟩⟩, ⟨.polynomial 29, [1, 67, 88], ⟨579, false, (65047/200000)⟩⟩]
def state54 : List Endpoint := [⟨579, false, (65047/200000)⟩, ⟨269, false, (45831/100000)⟩, ⟨257, true, (167377/500000)⟩, ⟨124, true, (122159/250000)⟩, ⟨15, true, (28601/62500)⟩, ⟨35, true, (111939/200000)⟩, ⟨25, true, (102779/250000)⟩, ⟨678, true, (114429/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 75, [29, 9, 78], ⟨357, true, (69393/200000)⟩⟩, ⟨.polynomial 32, [86, 10, 78], ⟨136, true, (165617/500000)⟩⟩, ⟨.polynomial 33, [29, 84, 28], ⟨145, true, (194593/500000)⟩⟩, ⟨.polynomial 79, [30, 83, 81], ⟨457, true, (57667/200000)⟩⟩, ⟨.polynomial 64, [0, 53, 51], ⟨459, true, (31013/200000)⟩⟩, ⟨.polynomial 65, [83, 30, 12], ⟨578, true, (82283/250000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (28601/62500)⟩⟩, ⟨.polynomial 37, [4], ⟨134, false, (305407/500000)⟩⟩]
def state55 : List Endpoint := [⟨134, false, (305407/500000)⟩, ⟨13, true, (28601/62500)⟩, ⟨578, true, (82283/250000)⟩, ⟨459, true, (31013/200000)⟩, ⟨457, true, (57667/200000)⟩, ⟨145, true, (194593/500000)⟩, ⟨136, true, (165617/500000)⟩, ⟨357, true, (69393/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨134, false, (305407/500000)⟩, ⟨13, true, (28601/62500)⟩, ⟨578, true, (82283/250000)⟩, ⟨459, true, (31013/200000)⟩, ⟨457, true, (57667/200000)⟩, ⟨136, true, (165617/500000)⟩, ⟨357, true, (69393/200000)⟩, ⟨579, false, (65047/200000)⟩, ⟨269, false, (45831/100000)⟩, ⟨257, true, (167377/500000)⟩, ⟨124, true, (122159/250000)⟩, ⟨15, true, (28601/62500)⟩, ⟨35, true, (111939/200000)⟩, ⟨25, true, (102779/250000)⟩, ⟨678, true, (114429/1000000)⟩, ⟨679, true, (54039/500000)⟩, ⟨168, true, (40261/200000)⟩, ⟨46, true, (97769/500000)⟩, ⟨267, true, (74377/500000)⟩, ⟨47, true, (29989/125000)⟩, ⟨157, true, (206637/1000000)⟩, ⟨258, true, (121187/500000)⟩, ⟨129, true, (118913/1000000)⟩, ⟨127, true, (96/625)⟩, ⟨17, true, (157979/1000000)⟩, ⟨345, true, (17721/125000)⟩, ⟨569, true, (201679/1000000)⟩, ⟨245, true, (187831/1000000)⟩, ⟨148, true, (124307/500000)⟩, ⟨358, true, (138277/1000000)⟩, ⟨235, true, (138277/1000000)⟩, ⟨123, true, (72147/500000)⟩, ⟨257, false, (215827/500000)⟩, ⟨259, true, (707749/1000000)⟩, ⟨579, true, (45667/200000)⟩, ⟨37, false, (511553/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 28, 29, 30, 31, 32, 36, 38, 40, 41, 42, 48, 53, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 38, [25], ⟨135, false, (107279/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [44, 21, 25, 67, 72, 31, 32], ⟨237, true, (22213/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [42, 22, 25, 11, 42], ⟨127, false, (297939/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [35, 52, 21, 64, 74, 49, 38], ⟨36, false, (58899/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [36, 53, 22, 65, 44, 1], ⟨126, false, (541853/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [37, 54, 23, 66, 32, 9], ⟨456, true, (10259/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [38, 55, 24, 67, 68, 26], ⟨156, true, (97021/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [39, 56, 25, 68, 28, 9], ⟨568, true, (123131/1000000)⟩⟩]
def state56 : List Endpoint := [⟨568, true, (123131/1000000)⟩, ⟨156, true, (97021/500000)⟩, ⟨456, true, (10259/100000)⟩, ⟨126, false, (541853/1000000)⟩, ⟨36, false, (58899/100000)⟩, ⟨127, false, (297939/1000000)⟩, ⟨237, true, (22213/200000)⟩, ⟨135, false, (107279/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [47, 42, 68, 17, 49, 11], ⟨479, false, (89857/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [4, 57, 27, 32, 80, 54, 5], ⟨37, false, (255313/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 58, 28, 33, 43, 60, 36], ⟨579, true, (114659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [10, 31, 67, 17, 12, 22], ⟨17, true, (19971/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [50, 5, 65, 6, 81, 24, 13], ⟨36, true, (179793/500000)⟩⟩, ⟨.polynomial 0, [62, 28], ⟨259, true, (88491/125000)⟩⟩, ⟨.polynomial 80, [31, 81, 8], ⟨45, true, (48891/125000)⟩⟩, ⟨.polynomial 40, [34, 3, 67], ⟨14, true, (12317/25000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (12317/25000)⟩, ⟨45, true, (48891/125000)⟩, ⟨259, true, (88491/125000)⟩, ⟨36, true, (179793/500000)⟩, ⟨17, true, (19971/125000)⟩, ⟨579, true, (114659/500000)⟩, ⟨37, false, (255313/500000)⟩, ⟨479, false, (89857/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 41, [82, 4, 36], ⟨15, true, (91881/200000)⟩⟩, ⟨.polynomial 86, [26, 40, 37], ⟨125, true, (694991/1000000)⟩⟩, ⟨.polynomial 3, [57, 78, 7], ⟨257, false, (430671/1000000)⟩⟩, ⟨.polynomial 44, [13, 72, 12], ⟨145, true, (6088/15625)⟩⟩, ⟨.polynomial 81, [14, 71, 69], ⟨457, true, (28859/100000)⟩⟩, ⟨.polynomial 45, [14, 13, 37], ⟨158, true, (259239/500000)⟩⟩, ⟨.polynomial 68, [71, 14, 36], ⟨578, true, (1033/3125)⟩⟩, ⟨.polynomial 5, [36, 45, 93, 9, 63], ⟨29, true, (27337/200000)⟩⟩]
def state58 : List Endpoint := [⟨29, true, (27337/200000)⟩, ⟨578, true, (1033/3125)⟩, ⟨158, true, (259239/500000)⟩, ⟨457, true, (28859/100000)⟩, ⟨145, true, (6088/15625)⟩, ⟨257, false, (430671/1000000)⟩, ⟨125, true, (694991/1000000)⟩, ⟨15, true, (91881/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 46, [95, 81, 25, 54, 70], ⟨123, true, (14583/100000)⟩⟩, ⟨.polynomial 47, [26, 54, 93, 82, 71], ⟨138, true, (14583/100000)⟩⟩, ⟨.polynomial 48, [90, 83, 1, 51, 26], ⟨235, true, (17439/125000)⟩⟩, ⟨.polynomial 49, [52, 1, 85, 84, 27], ⟨358, true, (17439/125000)⟩⟩, ⟨.polynomial 82, [92, 56, 38, 86, 28], ⟨248, true, (449/4000)⟩⟩, ⟨.polynomial 50, [88, 83, 87, 9, 65], ⟨148, true, (15581/62500)⟩⟩, ⟨.polynomial 10, [3, 23, 91, 87, 70], ⟨356, true, (2183/20000)⟩⟩, ⟨.polynomial 76, [13, 85, 52, 11, 68], ⟨245, true, (38187/200000)⟩⟩]
def state59 : List Endpoint := [⟨245, true, (38187/200000)⟩, ⟨356, true, (2183/20000)⟩, ⟨148, true, (15581/62500)⟩, ⟨248, true, (449/4000)⟩, ⟨358, true, (17439/125000)⟩, ⟨235, true, (17439/125000)⟩, ⟨138, true, (14583/100000)⟩, ⟨123, true, (14583/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨245, true, (38187/200000)⟩, ⟨356, true, (2183/20000)⟩, ⟨148, true, (15581/62500)⟩, ⟨248, true, (449/4000)⟩, ⟨358, true, (17439/125000)⟩, ⟨235, true, (17439/125000)⟩, ⟨138, true, (14583/100000)⟩, ⟨123, true, (14583/100000)⟩, ⟨29, true, (27337/200000)⟩, ⟨578, true, (1033/3125)⟩, ⟨158, true, (259239/500000)⟩, ⟨457, true, (28859/100000)⟩, ⟨145, true, (6088/15625)⟩, ⟨257, false, (430671/1000000)⟩, ⟨125, true, (694991/1000000)⟩, ⟨15, true, (91881/200000)⟩, ⟨14, true, (12317/25000)⟩, ⟨45, true, (48891/125000)⟩, ⟨259, true, (88491/125000)⟩, ⟨36, true, (179793/500000)⟩, ⟨579, true, (114659/500000)⟩, ⟨37, false, (255313/500000)⟩, ⟨479, false, (89857/250000)⟩, ⟨237, true, (22213/200000)⟩, ⟨135, false, (107279/125000)⟩, ⟨134, false, (305407/500000)⟩, ⟨13, true, (28601/62500)⟩, ⟨136, true, (165617/500000)⟩, ⟨579, false, (65047/200000)⟩, ⟨269, false, (45831/100000)⟩, ⟨257, true, (167377/500000)⟩, ⟨124, true, (122159/250000)⟩, ⟨25, true, (102779/250000)⟩, ⟨157, true, (206637/1000000)⟩, ⟨258, true, (121187/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 30, 31, 32, 33, 37, 39, 40, 41, 42, 45, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 77, [0, 48, 60, 11, 13], ⟨456, true, (103549/1000000)⟩⟩, ⟨.polynomial 51, [15, 49, 61, 34, 14], ⟨156, true, (194699/1000000)⟩⟩, ⟨.polynomial 69, [62, 11, 36, 50, 15], ⟨568, true, (3093/25000)⟩⟩, ⟨.polynomial 12, [63, 23, 21, 51, 16], ⟨569, true, (20239/100000)⟩⟩, ⟨.polynomial 52, [60, 57, 8, 16, 40], ⟨345, true, (71359/500000)⟩⟩, ⟨.polynomial 78, [31, 38, 20, 60, 29], ⟨17, true, (79981/500000)⟩⟩, ⟨.polynomial 70, [36, 52, 65, 39, 34], ⟨127, true, (154809/1000000)⟩⟩, ⟨.polynomial 15, [15, 56, 70, 25, 48], ⟨129, true, (23803/200000)⟩⟩]
def state60 : List Endpoint := [⟨129, true, (23803/200000)⟩, ⟨127, true, (154809/1000000)⟩, ⟨17, true, (79981/500000)⟩, ⟨345, true, (71359/500000)⟩, ⟨569, true, (20239/100000)⟩, ⟨568, true, (3093/25000)⟩, ⟨156, true, (194699/1000000)⟩, ⟨456, true, (103549/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [22, 74, 18, 77, 42, 34, 53], ⟨128, true, (255297/1000000)⟩⟩, ⟨.polynomial 72, [4, 2, 21, 32, 67, 39, 33], ⟨247, true, (30517/125000)⟩⟩, ⟨.polynomial 83, [5, 1, 22, 71, 66, 13, 35], ⟨258, true, (246511/1000000)⟩⟩, ⟨.polynomial 17, [9, 70, 58, 29, 59, 3, 40], ⟨157, true, (207311/1000000)⟩⟩, ⟨.polynomial 58, [29, 67, 23, 38, 76, 70, 36], ⟨47, true, (121463/500000)⟩⟩, ⟨.polynomial 84, [78, 68, 61, 39, 77, 40, 37], ⟨67, true, (95559/1000000)⟩⟩, ⟨.polynomial 19, [46, 66, 74, 30, 79, 45, 51], ⟨26, true, (227439/1000000)⟩⟩, ⟨.polynomial 20, [75, 66, 63, 46, 45, 67, 52], ⟨267, true, (149683/1000000)⟩⟩]
def state61 : List Endpoint := [⟨267, true, (149683/1000000)⟩, ⟨26, true, (227439/1000000)⟩, ⟨67, true, (95559/1000000)⟩, ⟨47, true, (121463/500000)⟩, ⟨157, true, (207311/1000000)⟩, ⟨258, true, (246511/1000000)⟩, ⟨247, true, (30517/125000)⟩, ⟨128, true, (255297/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [69, 43, 20, 68, 73, 14, 51], ⟨168, true, (202243/1000000)⟩⟩, ⟨.polynomial 85, [84, 64, 75, 3, 43, 67, 60], ⟨367, true, (36527/250000)⟩⟩, ⟨.polynomial 23, [67, 2, 10, 66, 36, 65, 57], ⟨679, true, (27053/250000)⟩⟩, ⟨.polynomial 61, [72, 1, 23, 69, 76, 67, 54], ⟨678, true, (11507/100000)⟩⟩, ⟨.polynomial 24, [5, 85, 80], ⟨25, true, (413439/1000000)⟩⟩, ⟨.polynomial 73, [40, 86, 22], ⟨35, true, (70217/125000)⟩⟩, ⟨.polynomial 26, [86, 16, 10], ⟨15, true, (460273/1000000)⟩⟩, ⟨.polynomial 74, [13, 16, 74], ⟨124, true, (98389/200000)⟩⟩]
def state62 : List Endpoint := [⟨124, true, (98389/200000)⟩, ⟨15, true, (460273/1000000)⟩, ⟨35, true, (70217/125000)⟩, ⟨25, true, (413439/1000000)⟩, ⟨678, true, (11507/100000)⟩, ⟨679, true, (27053/250000)⟩, ⟨367, true, (36527/250000)⟩, ⟨168, true, (202243/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 87, [54, 17, 12], ⟨125, true, (348437/500000)⟩⟩, ⟨.polynomial 28, [85, 9, 73], ⟨257, true, (335683/1000000)⟩⟩, ⟨.polynomial 63, [86, 64, 22], ⟨269, false, (457599/1000000)⟩⟩, ⟨.polynomial 29, [1, 65, 86], ⟨579, false, (162153/500000)⟩⟩, ⟨.polynomial 30, [21, 12, 75], ⟨126, true, (99373/250000)⟩⟩, ⟨.polynomial 75, [30, 11, 77], ⟨357, true, (174129/500000)⟩⟩, ⟨.polynomial 32, [85, 12, 77], ⟨136, true, (83027/250000)⟩⟩, ⟨.polynomial 33, [30, 83, 29], ⟨145, true, (24453/62500)⟩⟩]
def state63 : List Endpoint := [⟨145, true, (24453/62500)⟩, ⟨136, true, (83027/250000)⟩, ⟨357, true, (174129/500000)⟩, ⟨126, true, (99373/250000)⟩, ⟨579, false, (162153/500000)⟩, ⟨269, false, (457599/1000000)⟩, ⟨257, true, (335683/1000000)⟩, ⟨125, true, (348437/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 79, [31, 82, 80], ⟨457, true, (289549/1000000)⟩⟩, ⟨.polynomial 64, [0, 55, 53], ⟨459, true, (159439/1000000)⟩⟩, ⟨.polynomial 65, [82, 31, 14], ⟨578, true, (33179/100000)⟩⟩, ⟨.polynomial 36, [12], ⟨13, true, (460273/1000000)⟩⟩, ⟨.polynomial 37, [4], ⟨134, false, (38047/62500)⟩⟩, ⟨.polynomial 38, [32], ⟨135, false, (428641/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [80, 26, 32, 102, 107, 43, 45], ⟨237, true, (111717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [78, 37, 10, 99, 101, 34, 97], ⟨346, true, (38489/250000)⟩⟩]
def state64 : List Endpoint := [⟨346, true, (38489/250000)⟩, ⟨237, true, (111717/1000000)⟩, ⟨135, false, (428641/500000)⟩, ⟨134, false, (38047/62500)⟩, ⟨13, true, (460273/1000000)⟩, ⟨578, true, (33179/100000)⟩, ⟨459, true, (159439/1000000)⟩, ⟨457, true, (289549/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨346, true, (38489/250000)⟩, ⟨237, true, (111717/1000000)⟩, ⟨135, false, (428641/500000)⟩, ⟨134, false, (38047/62500)⟩, ⟨13, true, (460273/1000000)⟩, ⟨578, true, (33179/100000)⟩, ⟨459, true, (159439/1000000)⟩, ⟨457, true, (289549/1000000)⟩, ⟨136, true, (83027/250000)⟩, ⟨357, true, (174129/500000)⟩, ⟨126, true, (99373/250000)⟩, ⟨579, false, (162153/500000)⟩, ⟨269, false, (457599/1000000)⟩, ⟨257, true, (335683/1000000)⟩, ⟨125, true, (348437/500000)⟩, ⟨124, true, (98389/200000)⟩, ⟨15, true, (460273/1000000)⟩, ⟨35, true, (70217/125000)⟩, ⟨25, true, (413439/1000000)⟩, ⟨679, true, (27053/250000)⟩, ⟨168, true, (202243/1000000)⟩, ⟨267, true, (149683/1000000)⟩, ⟨47, true, (121463/500000)⟩, ⟨157, true, (207311/1000000)⟩, ⟨258, true, (246511/1000000)⟩, ⟨129, true, (23803/200000)⟩, ⟨127, true, (154809/1000000)⟩, ⟨345, true, (71359/500000)⟩, ⟨569, true, (20239/100000)⟩, ⟨156, true, (194699/1000000)⟩, ⟨245, true, (38187/200000)⟩, ⟨148, true, (15581/62500)⟩, ⟨358, true, (17439/125000)⟩, ⟨235, true, (17439/125000)⟩, ⟨138, true, (14583/100000)⟩, ⟨257, false, (430671/1000000)⟩, ⟨259, true, (88491/125000)⟩, ⟨579, true, (114659/500000)⟩, ⟨37, false, (255313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 27, 28, 29, 32, 33, 35, 36, 38, 40, 42, 44, 45, 46, 53, 58, 60, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [43, 29, 10, 64, 33, 60], ⟨356, true, (109259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [44, 30, 11, 65, 66, 33, 35], ⟨368, true, (1511/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [45, 25, 28, 15, 45], ⟨127, false, (18521/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [38, 55, 24, 67, 76, 52, 41], ⟨36, false, (294067/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [39, 56, 25, 68, 47, 1], ⟨126, false, (135207/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [40, 57, 26, 69, 35, 12], ⟨456, true, (25939/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [41, 58, 27, 70, 20, 29], ⟨156, true, (195251/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,8, true⟩, [42, 59, 28, 71, 31, 12], ⟨568, true, (124879/1000000)⟩⟩]
def state65 : List Endpoint := [⟨568, true, (124879/1000000)⟩, ⟨156, true, (195251/1000000)⟩, ⟨456, true, (25939/250000)⟩, ⟨126, false, (135207/250000)⟩, ⟨36, false, (294067/500000)⟩, ⟨127, false, (18521/62500)⟩, ⟨368, true, (1511/12500)⟩, ⟨356, true, (109259/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,9, true⟩, [50, 45, 71, 21, 52, 14], ⟨479, false, (178903/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [4, 60, 30, 35, 82, 57, 5], ⟨37, false, (509939/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 61, 31, 36, 46, 63, 38], ⟨579, true, (115027/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 34, 70, 20, 15, 27], ⟨17, true, (40309/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [53, 5, 68, 6, 83, 29, 16], ⟨36, true, (360761/1000000)⟩⟩, ⟨.polynomial 0, [65, 32], ⟨259, true, (354031/500000)⟩⟩, ⟨.polynomial 66, [1, 83, 13], ⟨35, true, (28151/50000)⟩⟩, ⟨.polynomial 40, [37, 3, 70], ⟨14, true, (248581/500000)⟩⟩]
def state66 : List Endpoint := [⟨14, true, (248581/500000)⟩, ⟨35, true, (28151/50000)⟩, ⟨259, true, (354031/500000)⟩, ⟨36, true, (360761/1000000)⟩, ⟨17, true, (40309/250000)⟩, ⟨579, true, (115027/500000)⟩, ⟨37, false, (509939/1000000)⟩, ⟨479, false, (178903/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [84, 4, 39], ⟨15, true, (461547/1000000)⟩⟩, ⟨.polynomial 86, [30, 43, 40], ⟨125, true, (697803/1000000)⟩⟩, ⟨.polynomial 3, [60, 81, 7], ⟨257, false, (85987/200000)⟩⟩, ⟨.polynomial 44, [13, 75, 12], ⟨145, true, (392007/1000000)⟩⟩, ⟨.polynomial 81, [14, 74, 72], ⟨457, true, (72439/250000)⟩⟩, ⟨.polynomial 45, [14, 13, 41], ⟨158, true, (522373/1000000)⟩⟩, ⟨.polynomial 5, [40, 47, 94, 8, 65], ⟨29, true, (137079/1000000)⟩⟩, ⟨.polynomial 46, [96, 83, 27, 56, 72], ⟨123, true, (73449/500000)⟩⟩]
def state67 : List Endpoint := [⟨123, true, (73449/500000)⟩, ⟨29, true, (137079/1000000)⟩, ⟨158, true, (522373/1000000)⟩, ⟨457, true, (72439/250000)⟩, ⟨145, true, (392007/1000000)⟩, ⟨257, false, (85987/200000)⟩, ⟨125, true, (697803/1000000)⟩, ⟨15, true, (461547/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨123, true, (73449/500000)⟩, ⟨29, true, (137079/1000000)⟩, ⟨158, true, (522373/1000000)⟩, ⟨457, true, (72439/250000)⟩, ⟨145, true, (392007/1000000)⟩, ⟨257, false, (85987/200000)⟩, ⟨125, true, (697803/1000000)⟩, ⟨15, true, (461547/1000000)⟩, ⟨14, true, (248581/500000)⟩, ⟨35, true, (28151/50000)⟩, ⟨259, true, (354031/500000)⟩, ⟨579, true, (115027/500000)⟩, ⟨37, false, (509939/1000000)⟩, ⟨479, false, (178903/500000)⟩, ⟨156, true, (195251/1000000)⟩, ⟨36, false, (294067/500000)⟩, ⟨368, true, (1511/12500)⟩, ⟨346, true, (38489/250000)⟩, ⟨237, true, (111717/1000000)⟩, ⟨135, false, (428641/500000)⟩, ⟨134, false, (38047/62500)⟩, ⟨13, true, (460273/1000000)⟩, ⟨136, true, (83027/250000)⟩, ⟨579, false, (162153/500000)⟩, ⟨269, false, (457599/1000000)⟩, ⟨257, true, (335683/1000000)⟩, ⟨124, true, (98389/200000)⟩, ⟨25, true, (413439/1000000)⟩, ⟨157, true, (207311/1000000)⟩, ⟨258, true, (246511/1000000)⟩, ⟨345, true, (71359/500000)⟩, ⟨148, true, (15581/62500)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 20, 22, 24, 25, 26, 27, 28, 32, 35, 36, 37, 39, 42, 47, 48, 51, 55, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 88, [21, 16, 61, 22, 15], ⟨138, true, (29423/200000)⟩⟩, ⟨.polynomial 48, [58, 52, 1, 31, 21], ⟨235, true, (70231/500000)⟩⟩, ⟨.polynomial 49, [32, 1, 54, 53, 22], ⟨358, true, (140513/1000000)⟩⟩, ⟨.polynomial 82, [60, 34, 29, 55, 23], ⟨248, true, (2831/25000)⟩⟩, ⟨.polynomial 10, [2, 18, 59, 55, 40], ⟨356, true, (27393/250000)⟩⟩, ⟨.polynomial 76, [11, 53, 34, 9, 38], ⟨245, true, (193887/1000000)⟩⟩, ⟨.polynomial 77, [0, 49, 61, 9, 11], ⟨456, true, (104617/1000000)⟩⟩, ⟨.polynomial 51, [13, 50, 62, 35, 12], ⟨156, true, (97893/500000)⟩⟩]
def state68 : List Endpoint := [⟨156, true, (97893/500000)⟩, ⟨456, true, (104617/1000000)⟩, ⟨245, true, (193887/1000000)⟩, ⟨356, true, (27393/250000)⟩, ⟨248, true, (2831/25000)⟩, ⟨358, true, (140513/1000000)⟩, ⟨235, true, (70231/500000)⟩, ⟨138, true, (29423/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 12, [63, 19, 18, 51, 13], ⟨569, true, (8117/40000)⟩⟩, ⟨.polynomial 52, [60, 57, 6, 13, 42], ⟨345, true, (71793/500000)⟩⟩, ⟨.polynomial 78, [31, 38, 17, 60, 29], ⟨17, true, (80687/500000)⟩⟩, ⟨.polynomial 89, [32, 55, 69, 62, 49], ⟨139, true, (3253/20000)⟩⟩, ⟨.polynomial 70, [37, 53, 66, 40, 35], ⟨127, true, (2433/15625)⟩⟩, ⟨.polynomial 15, [14, 57, 71, 23, 50], ⟨129, true, (119089/1000000)⟩⟩, ⟨.polynomial 71, [20, 75, 16, 78, 43, 35, 54], ⟨128, true, (64729/250000)⟩⟩, ⟨.polynomial 72, [5, 2, 19, 33, 68, 40, 34], ⟨247, true, (245787/1000000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (245787/1000000)⟩, ⟨128, true, (64729/250000)⟩, ⟨129, true, (119089/1000000)⟩, ⟨127, true, (2433/15625)⟩, ⟨139, true, (3253/20000)⟩, ⟨17, true, (80687/500000)⟩, ⟨345, true, (71793/500000)⟩, ⟨569, true, (8117/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 83, [6, 1, 20, 72, 67, 12, 36], ⟨258, true, (50011/200000)⟩⟩, ⟨.polynomial 17, [9, 71, 59, 27, 60, 3, 41], ⟨157, true, (25987/125000)⟩⟩, ⟨.polynomial 84, [78, 68, 61, 39, 77, 40, 37], ⟨67, true, (6003/62500)⟩⟩, ⟨.polynomial 19, [46, 66, 74, 27, 79, 45, 53], ⟨26, true, (229091/1000000)⟩⟩, ⟨.polynomial 20, [75, 66, 63, 46, 45, 67, 54], ⟨267, true, (1203/8000)⟩⟩, ⟨.polynomial 59, [30, 68, 28, 38, 42, 14, 40], ⟨46, true, (200133/1000000)⟩⟩, ⟨.polynomial 85, [84, 64, 75, 3, 43, 67, 61], ⟨367, true, (36679/250000)⟩⟩, ⟨.polynomial 23, [67, 2, 9, 66, 33, 65, 59], ⟨679, true, (13539/125000)⟩⟩]
def state70 : List Endpoint := [⟨679, true, (13539/125000)⟩, ⟨367, true, (36679/250000)⟩, ⟨46, true, (200133/1000000)⟩, ⟨267, true, (1203/8000)⟩, ⟨26, true, (229091/1000000)⟩, ⟨67, true, (6003/62500)⟩, ⟨157, true, (25987/125000)⟩, ⟨258, true, (50011/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 24, [4, 84, 79], ⟨25, true, (415091/1000000)⟩⟩, ⟨.polynomial 26, [84, 14, 7], ⟨15, true, (46227/100000)⟩⟩, ⟨.polynomial 74, [10, 13, 72], ⟨124, true, (494499/1000000)⟩⟩, ⟨.polynomial 87, [52, 14, 9], ⟨125, true, (699291/1000000)⟩⟩, ⟨.polynomial 28, [83, 7, 71], ⟨257, true, (2691/8000)⟩⟩, ⟨.polynomial 63, [84, 64, 20], ⟨269, false, (57133/125000)⟩⟩, ⟨.polynomial 29, [1, 65, 84], ⟨579, false, (161807/500000)⟩⟩, ⟨.polynomial 30, [18, 10, 73], ⟨126, true, (399087/1000000)⟩⟩]
def state71 : List Endpoint := [⟨126, true, (399087/1000000)⟩, ⟨579, false, (161807/500000)⟩, ⟨269, false, (57133/125000)⟩, ⟨257, true, (2691/8000)⟩, ⟨125, true, (699291/1000000)⟩, ⟨124, true, (494499/1000000)⟩, ⟨15, true, (46227/100000)⟩, ⟨25, true, (415091/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨126, true, (399087/1000000)⟩, ⟨579, false, (161807/500000)⟩, ⟨269, false, (57133/125000)⟩, ⟨257, true, (2691/8000)⟩, ⟨125, true, (699291/1000000)⟩, ⟨124, true, (494499/1000000)⟩, ⟨15, true, (46227/100000)⟩, ⟨25, true, (415091/1000000)⟩, ⟨679, true, (13539/125000)⟩, ⟨367, true, (36679/250000)⟩, ⟨46, true, (200133/1000000)⟩, ⟨267, true, (1203/8000)⟩, ⟨157, true, (25987/125000)⟩, ⟨258, true, (50011/200000)⟩, ⟨129, true, (119089/1000000)⟩, ⟨127, true, (2433/15625)⟩, ⟨139, true, (3253/20000)⟩, ⟨345, true, (71793/500000)⟩, ⟨569, true, (8117/40000)⟩, ⟨156, true, (97893/500000)⟩, ⟨456, true, (104617/1000000)⟩, ⟨245, true, (193887/1000000)⟩, ⟨356, true, (27393/250000)⟩, ⟨358, true, (140513/1000000)⟩, ⟨235, true, (70231/500000)⟩, ⟨138, true, (29423/200000)⟩, ⟨257, false, (85987/200000)⟩, ⟨259, true, (354031/500000)⟩, ⟨579, true, (115027/500000)⟩, ⟨37, false, (509939/1000000)⟩, ⟨479, false, (178903/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 37, 42, 43, 44, 45, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 75, [22, 9, 41], ⟨357, true, (43661/125000)⟩⟩, ⟨.polynomial 32, [49, 10, 41], ⟨136, true, (83179/250000)⟩⟩, ⟨.polynomial 33, [22, 47, 21], ⟨145, true, (393403/1000000)⟩⟩, ⟨.polynomial 79, [23, 46, 44], ⟨457, true, (290617/1000000)⟩⟩, ⟨.polynomial 64, [0, 34, 32], ⟨459, true, (32573/200000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (46227/100000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (606597/1000000)⟩⟩, ⟨.polynomial 38, [24], ⟨135, false, (428207/500000)⟩⟩]
def state72 : List Endpoint := [⟨135, false, (428207/500000)⟩, ⟨134, false, (606597/1000000)⟩, ⟨13, true, (46227/100000)⟩, ⟨459, true, (32573/200000)⟩, ⟨457, true, (290617/1000000)⟩, ⟨145, true, (393403/1000000)⟩, ⟨136, true, (83179/250000)⟩, ⟨357, true, (43661/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [43, 27, 8, 61, 32, 57], ⟨356, true, (109661/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [44, 28, 9, 62, 63, 32, 34], ⟨368, true, (121587/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [45, 22, 25, 13, 45], ⟨127, false, (295059/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,3, true⟩, [37, 52, 22, 64, 73, 49, 40], ⟨36, false, (587491/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [38, 53, 23, 65, 47, 1], ⟨126, false, (540041/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [39, 54, 24, 66, 34, 9], ⟨456, true, (104803/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, false⟩, [40, 55, 25, 67, 18, 26], ⟨156, true, (39247/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 5,1, true⟩, [49, 43, 67, 18, 50, 57], ⟨157, false, (39897/125000)⟩⟩]
def state73 : List Endpoint := [⟨157, false, (39897/125000)⟩, ⟨156, true, (39247/200000)⟩, ⟨456, true, (104803/1000000)⟩, ⟨126, false, (540041/1000000)⟩, ⟨36, false, (587491/1000000)⟩, ⟨127, false, (295059/1000000)⟩, ⟨368, true, (121587/1000000)⟩, ⟨356, true, (109661/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [3, 56, 27, 31, 43, 58, 34], ⟨579, true, (115307/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [9, 29, 65, 16, 11, 23], ⟨17, true, (32483/200000)⟩⟩, ⟨.polynomial 0, [59, 26], ⟨259, true, (354081/500000)⟩⟩, ⟨.polynomial 80, [29, 77, 5], ⟨45, true, (24871/62500)⟩⟩, ⟨.polynomial 41, [77, 2, 32], ⟨15, true, (463311/1000000)⟩⟩, ⟨.polynomial 86, [24, 36, 33], ⟨125, true, (699983/1000000)⟩⟩, ⟨.polynomial 3, [56, 74, 5], ⟨257, false, (687/1600)⟩⟩, ⟨.polynomial 90, [14, 70, 41], ⟨359, true, (202793/500000)⟩⟩]
def state74 : List Endpoint := [⟨359, true, (202793/500000)⟩, ⟨257, false, (687/1600)⟩, ⟨125, true, (699983/1000000)⟩, ⟨15, true, (463311/1000000)⟩, ⟨45, true, (24871/62500)⟩, ⟨259, true, (354081/500000)⟩, ⟨17, true, (32483/200000)⟩, ⟨579, true, (115307/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 44, [10, 69, 9], ⟨145, true, (197019/500000)⟩⟩, ⟨.polynomial 81, [11, 68, 66], ⟨457, true, (290803/1000000)⟩⟩, ⟨.polynomial 5, [33, 40, 87, 7, 61], ⟨29, true, (137361/1000000)⟩⟩, ⟨.polynomial 46, [89, 76, 21, 51, 65], ⟨123, true, (147717/1000000)⟩⟩, ⟨.polynomial 88, [22, 18, 87, 26, 16], ⟨138, true, (7417/50000)⟩⟩, ⟨.polynomial 48, [84, 78, 1, 46, 22], ⟨235, true, (28273/200000)⟩⟩, ⟨.polynomial 49, [47, 1, 80, 79, 23], ⟨358, true, (141513/1000000)⟩⟩, ⟨.polynomial 91, [48, 47, 82, 7, 23], ⟨349, true, (57803/250000)⟩⟩]
def state75 : List Endpoint := [⟨349, true, (57803/250000)⟩, ⟨358, true, (141513/1000000)⟩, ⟨235, true, (28273/200000)⟩, ⟨138, true, (7417/50000)⟩, ⟨123, true, (147717/1000000)⟩, ⟨29, true, (137361/1000000)⟩, ⟨457, true, (290803/1000000)⟩, ⟨145, true, (197019/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨349, true, (57803/250000)⟩, ⟨358, true, (141513/1000000)⟩, ⟨235, true, (28273/200000)⟩, ⟨29, true, (137361/1000000)⟩, ⟨457, true, (290803/1000000)⟩, ⟨145, true, (197019/500000)⟩, ⟨257, false, (687/1600)⟩, ⟨125, true, (699983/1000000)⟩, ⟨15, true, (463311/1000000)⟩, ⟨45, true, (24871/62500)⟩, ⟨259, true, (354081/500000)⟩, ⟨579, true, (115307/500000)⟩, ⟨157, false, (39897/125000)⟩, ⟨156, true, (39247/200000)⟩, ⟨135, false, (428207/500000)⟩, ⟨13, true, (46227/100000)⟩, ⟨459, true, (32573/200000)⟩, ⟨136, true, (83179/250000)⟩, ⟨579, false, (161807/500000)⟩, ⟨269, false, (57133/125000)⟩, ⟨257, true, (2691/8000)⟩, ⟨124, true, (494499/1000000)⟩, ⟨25, true, (415091/1000000)⟩, ⟨157, true, (25987/125000)⟩, ⟨258, true, (50011/200000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13121730891/15750250000)⟩, ⟨145, false, (35727641/62750000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27022359/62750000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 24, 26, 27, 30, 33, 34, 35, 37, 39, 44, 45, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 88, 89, 90, 92, 93] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 50, [43, 39, 42, 5, 25], ⟨148, true, (50127/200000)⟩⟩, ⟨.polynomial 92, [43, 17, 1, 40, 26], ⟨489, true, (14971/125000)⟩⟩, ⟨.polynomial 10, [4, 15, 47, 43, 31], ⟨356, true, (27487/250000)⟩⟩, ⟨.polynomial 76, [10, 42, 27, 8, 29], ⟨245, true, (196407/1000000)⟩⟩, ⟨.polynomial 77, [0, 38, 49, 8, 10], ⟨456, true, (52763/500000)⟩⟩, ⟨.polynomial 51, [12, 39, 50, 28, 11], ⟨156, true, (196641/1000000)⟩⟩, ⟨.polynomial 12, [51, 17, 16, 40, 12], ⟨569, true, (203333/1000000)⟩⟩, ⟨.polynomial 52, [48, 46, 8, 12, 33], ⟨345, true, (72201/500000)⟩⟩]
def state76 : List Endpoint := [⟨345, true, (72201/500000)⟩, ⟨569, true, (203333/1000000)⟩, ⟨156, true, (196641/1000000)⟩, ⟨456, true, (52763/500000)⟩, ⟨245, true, (196407/1000000)⟩, ⟨356, true, (27487/250000)⟩, ⟨489, true, (14971/125000)⟩, ⟨148, true, (50127/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [23, 31, 16, 48, 22], ⟨17, true, (5079/31250)⟩⟩, ⟨.polynomial 93, [14, 41, 46, 44, 21], ⟨149, true, (14191/100000)⟩⟩, ⟨.polynomial 70, [30, 42, 54, 33, 28], ⟨127, true, (39103/250000)⟩⟩, ⟨.polynomial 15, [14, 46, 57, 21, 41], ⟨129, true, (119143/1000000)⟩⟩, ⟨.polynomial 94, [49, 22, 44, 8, 2, 32, 41], ⟨479, true, (157101/1000000)⟩⟩, ⟨.polynomial 17, [7, 57, 46, 23, 47, 1, 32], ⟨157, true, (26043/125000)⟩⟩, ⟨.polynomial 58, [23, 54, 18, 29, 61, 57, 28], ⟨47, true, (7717/31250)⟩⟩, ⟨.polynomial 84, [63, 55, 49, 30, 62, 32, 29], ⟨67, true, (24107/250000)⟩⟩]
def state77 : List Endpoint := [⟨67, true, (24107/250000)⟩, ⟨47, true, (7717/31250)⟩, ⟨157, true, (26043/125000)⟩, ⟨479, true, (157101/1000000)⟩, ⟨129, true, (119143/1000000)⟩, ⟨127, true, (39103/250000)⟩, ⟨149, true, (14191/100000)⟩, ⟨17, true, (5079/31250)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 20, [61, 53, 50, 37, 36, 54, 43], ⟨267, true, (30181/200000)⟩⟩, ⟨.polynomial 85, [66, 50, 60, 1, 32, 53, 48], ⟨367, true, (7359/50000)⟩⟩, ⟨.polynomial 23, [53, 1, 6, 52, 28, 51, 47], ⟨679, true, (27097/250000)⟩⟩, ⟨.polynomial 95, [41, 51, 27, 63, 69, 30, 48], ⟨79, true, (122881/1000000)⟩⟩, ⟨.polynomial 96, [5, 0, 7], ⟨49, true, (263463/500000)⟩⟩, ⟨.polynomial 26, [68, 12, 7], ⟨15, true, (7248/15625)⟩⟩, ⟨.polynomial 97, [69, 2, 33], ⟨59, true, (89299/200000)⟩⟩, ⟨.polynomial 27, [14, 7, 56], ⟨16, true, (87989/250000)⟩⟩]
def state78 : List Endpoint := [⟨16, true, (87989/250000)⟩, ⟨59, true, (89299/200000)⟩, ⟨15, true, (7248/15625)⟩, ⟨49, true, (263463/500000)⟩, ⟨79, true, (122881/1000000)⟩, ⟨679, true, (27097/250000)⟩, ⟨367, true, (7359/50000)⟩, ⟨267, true, (30181/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨16, true, (87989/250000)⟩, ⟨59, true, (89299/200000)⟩, ⟨15, true, (7248/15625)⟩, ⟨49, true, (263463/500000)⟩, ⟨679, true, (27097/250000)⟩, ⟨367, true, (7359/50000)⟩, ⟨267, true, (30181/200000)⟩, ⟨47, true, (7717/31250)⟩, ⟨157, true, (26043/125000)⟩, ⟨127, true, (39103/250000)⟩, ⟨345, true, (72201/500000)⟩, ⟨569, true, (203333/1000000)⟩, ⟨156, true, (196641/1000000)⟩, ⟨456, true, (52763/500000)⟩, ⟨245, true, (196407/1000000)⟩, ⟨356, true, (27487/250000)⟩, ⟨489, true, (14971/125000)⟩, ⟨148, true, (50127/200000)⟩, ⟨358, true, (141513/1000000)⟩, ⟨257, false, (687/1600)⟩, ⟨259, true, (354081/500000)⟩, ⟨579, true, (115307/500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 5, 6, 7, 9, 10, 13, 16, 17, 18, 19, 20, 21, 22, 23, 25, 30, 34, 35, 52, 53, 57, 58, 59, 60, 62, 63, 64, 66, 68, 69, 71] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 28, [33, 6, 25], ⟨257, true, (67381/200000)⟩⟩, ⟨.polynomial 29, [0, 23, 33], ⟨579, false, (80771/250000)⟩⟩, ⟨.polynomial 30, [11, 8, 26], ⟨126, true, (400317/1000000)⟩⟩, ⟨.polynomial 31, [9, 35, 7], ⟨269, true, (352293/1000000)⟩⟩, ⟨.polynomial 75, [19, 9, 29], ⟨357, true, (21883/62500)⟩⟩, ⟨.polynomial 33, [18, 33, 17], ⟨145, true, (395167/1000000)⟩⟩, ⟨.polynomial 79, [19, 33, 31], ⟨457, true, (145763/500000)⟩⟩, ⟨.polynomial 36, [9], ⟨13, true, (7248/15625)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (7248/15625)⟩, ⟨457, true, (145763/500000)⟩, ⟨145, true, (395167/1000000)⟩, ⟨357, true, (21883/62500)⟩, ⟨269, true, (352293/1000000)⟩, ⟨126, true, (400317/1000000)⟩, ⟨579, false, (80771/250000)⟩, ⟨257, true, (67381/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 37, [2], ⟨134, false, (604833/1000000)⟩⟩, ⟨.polynomial 38, [19], ⟨135, false, (427799/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [33, 18, 19, 9, 33], ⟨127, false, (294081/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, false⟩, [30, 36, 17, 44, 34, 0], ⟨126, false, (539439/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,5, false⟩, [31, 37, 18, 45, 26, 5], ⟨456, true, (105683/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [35, 24, 9, 46, 36, 39], ⟨156, false, (331491/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [36, 25, 10, 47, 36], ⟨569, false, (19231/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 5,1, true⟩, [37, 36, 47, 14, 38, 41], ⟨157, false, (318519/1000000)⟩⟩]
def state80 : List Endpoint := [⟨157, false, (318519/1000000)⟩, ⟨569, false, (19231/62500)⟩, ⟨156, false, (331491/1000000)⟩, ⟨456, true, (105683/1000000)⟩, ⟨126, false, (539439/1000000)⟩, ⟨127, false, (294081/1000000)⟩, ⟨135, false, (427799/500000)⟩, ⟨134, false, (604833/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [4, 40, 22, 25, 36, 42, 27], ⟨579, true, (115523/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [7, 25, 47, 12, 9, 19], ⟨17, true, (163377/1000000)⟩⟩]
def state81 : List Endpoint := [⟨17, true, (163377/1000000)⟩, ⟨579, true, (115523/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-7248/15625),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-263463/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-89299/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-354081/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-141513/1000000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((604833/1000000),[])]
def factor7 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor8 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-14971/125000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-50127/200000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((894317/1000000),[]), (1,[3, 6])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-203333/1000000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12]), ((19231/62500),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-87989/250000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((331491/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((354237/500000),[]), (1,[3, 8])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-115523/500000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12]), ((80771/250000),[])]
def factor18 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-163377/1000000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((318519/1000000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-7717/31250),[])]
def factor22 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-400317/1000000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-67381/200000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (7248/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((7248/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (263463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((263463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (89299/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((89299/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (354081/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((354081/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (141513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((141513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (604833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((604833/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (14971/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((14971/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (50127/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((50127/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (105683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((105683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (203333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((203333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, false, (19231/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,6,9)) ≤ (((19231/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (87989/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((87989/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (331491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((331491/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (145763/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((145763/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (115523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((115523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, false, (80771/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,7,9)) ≤ (((80771/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (163377/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((163377/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (318519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((318519/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (7717/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((7717/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (400317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((400317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (67381/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((67381/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(347259/1000000)), ((31/251),(31657/55000)), ((831667/1000000),(220/251)), ((23343/55000),(598083/1000000)), ((831667/1000000),(220/251)), ((652741/1000000),(220/251)), ((119343/250000),(351119/500000)), ((553393/1000000),(364983/500000)), ((216971/1000000),(223629/500000)), ((446581/1000000),(346581/500000)), ((156837/200000),(483687/500000)), ((31/251),(203767/500000)), ((31/251),(168333/1000000)), ((106379/125000),1)]

def box0 : Box := [((31/251),(347259/1000000)), ((31/251),(31657/55000)), ((616041/1000000),(220/251)), ((23343/55000),(220/251)), ((831667/1000000),(220/251)), ((652741/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(91771/250000)), ((378211/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(347259/1000000)⟩, ⟨0,2,true,(616041/1000000)⟩, ⟨0,5,true,(652741/1000000)⟩, ⟨1,13,true,(171899/250000)⟩, ⟨2,4,true,(158229/250000)⟩, ⟨2,12,false,(91771/250000)⟩, ⟨2,13,true,(378211/500000)⟩, ⟨3,4,true,(831667/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(347259/1000000)), ((31/251),(31657/55000)), ((616041/1000000),(220/251)), ((23343/55000),(598083/1000000)), ((831667/1000000),(220/251)), ((652741/1000000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((156837/200000),(483687/500000)), ((31/251),(203767/500000)), ((31/251),(168333/1000000)), ((106379/125000),1)]
def cutGroup1 : List Cut := [⟨3,12,false,(168333/1000000)⟩, ⟨3,13,true,(106379/125000)⟩, ⟨4,10,true,(97031/125000)⟩, ⟨5,10,true,(156837/200000)⟩, ⟨6,3,false,(598083/1000000)⟩, ⟨7,10,false,(483687/500000)⟩, ⟨8,11,false,(560401/1000000)⟩, ⟨9,11,false,(203767/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(347259/1000000)), ((31/251),(31657/55000)), ((616041/1000000),(220/251)), ((23343/55000),(598083/1000000)), ((831667/1000000),(220/251)), ((652741/1000000),(220/251)), ((116853/250000),(421219/500000)), ((11233/25000),(364983/500000)), ((31/251),(128591/250000)), ((22119/62500),(346581/500000)), ((156837/200000),(483687/500000)), ((31/251),(203767/500000)), ((31/251),(168333/1000000)), ((106379/125000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(421219/500000)⟩, ⟨11,7,false,(364983/500000)⟩, ⟨12,7,true,(17303/40000)⟩, ⟨13,6,true,(116853/250000)⟩, ⟨14,7,true,(11233/25000)⟩, ⟨15,8,false,(128591/250000)⟩, ⟨16,9,false,(346581/500000)⟩, ⟨17,9,true,(22119/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(347259/1000000)), ((31/251),(31657/55000)), ((616041/1000000),(220/251)), ((23343/55000),(598083/1000000)), ((831667/1000000),(220/251)), ((652741/1000000),(220/251)), ((119343/250000),(351119/500000)), ((553393/1000000),(364983/500000)), ((216971/1000000),(7243/15625)), ((435739/1000000),(346581/500000)), ((156837/200000),(483687/500000)), ((31/251),(203767/500000)), ((31/251),(168333/1000000)), ((106379/125000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(216971/1000000)⟩, ⟨19,9,true,(360347/1000000)⟩, ⟨20,7,true,(62451/125000)⟩, ⟨21,9,true,(435739/1000000)⟩, ⟨22,7,true,(553393/1000000)⟩, ⟨23,6,false,(351119/500000)⟩, ⟨24,6,true,(119343/250000)⟩, ⟨25,8,false,(7243/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨25,9,true,(446581/1000000)⟩, ⟨26,8,false,(223629/500000)⟩, ⟨27,2,true,(831667/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor28.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor28 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsR.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCPS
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_false p hbox hs hstate81


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpppp
