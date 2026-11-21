module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmppmmmp

/-! The scalar contradiction of the AB/EF route Rpmmppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmmpm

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

open UpperSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7320800734209/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((10704738911883/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2571934988893/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-732025572419/3137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((12128847911883/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((7596980693/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((31555044707/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1766651781433/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb10 := (Bracket.fact (6,0,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,0,3) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,0,4) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb13 := (Bracket.fact (3,6,5) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb14 := (Bracket.fact (6,2,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb15 := (Bracket.fact (7,2,5) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,3) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 9) (W 1) := ⟨Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨489, false, (4335150027/6300100000)⟩, ⟨149, false, (71667/125000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14026145579/25000000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨28, false, (143350113/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (19006732741/122558593750)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (53333/125000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (53369/125000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (6607640927/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((6607640927/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (4335150027/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((4335150027/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (71667/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((71667/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (71667/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((71667/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (71631/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((71631/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (6607360811/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((6607360811/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (71631/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((71631/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (14026145579/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((14026145579/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (6607360811/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((6607360811/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (6607640927/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((6607640927/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52615224473/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52615224473/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (143385683/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143385683/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (143350113/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((143350113/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53369/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53369/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (53333/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-53333/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (19006732741/122558593750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-19006732741/122558593750))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (53333/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-53333/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (53369/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-53369/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,6,8⟩
def clause : Clause := [[(-1,[15, 568]), (-1,[56, 158]), (1,[58, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (-1,[18, 568]), (1,[68, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 5 1 6 8
def clause : Clause := [[(-1,[156, 38]), (-1,[168, 35]), (-1,[568, 13]), (1,[158, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 5 1 6 8
def clause : Clause := [[(1,[156, 48]), (-1,[168, 45]), (-1,[568, 14]), (-1,[158, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(-1,[567, 148]), (1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 6 0 5 1 8
def clause : Clause := [[(-1,[15, 468]), (-1,[158, 46]), (-1,[18, 456]), (1,[58, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(-1,[35, 168]), (-1,[358, 16]), (1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 4 5 6
def clause : Clause := [[(-1,[45, 168]), (-1,[456, 18]), (1,[56, 148]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 5 1 8
def clause : Clause := [[(-1,[15, 678]), (-1,[158, 67]), (-1,[18, 567]), (1,[58, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (1,7,8) 6
def clause : Clause := [[(1,[178]), (-1,[167]), (-1,[678]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(-1,[147, 489]), (-1,[148, 479]), (1,[149, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [[(-1,[236, 568]), (-1,[256, 368]), (1,[268, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (-1,[137, 578]), (1,[378, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 7 2 1 6 8
def clause : Clause := [[(1,[126, 78]), (-1,[168, 27]), (-1,[268, 17]), (-1,[128, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(1,[136, 78]), (-1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 7 5 1 6 8
def clause : Clause := [[(1,[156, 78]), (-1,[168, 57]), (-1,[568, 17]), (-1,[158, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(1,[58, 379]), (-1,[589, 37]), (-1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(-1,[25, 168]), (-1,[258, 16]), (1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 9 2 3 5 8
def clause : Clause := [[(1,[235, 689]), (-1,[358, 269]), (-1,[258, 369]), (-1,[238, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [[(-1,[235, 158]), (-1,[125, 358]), (1,[258, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,2,3,8,9⟩
def clause : Clause := [[(-1,[235, 589]), (1,[258, 359]), (-1,[259, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,0,3,5,9⟩
def clause : Clause := [[(-1,[38, 589]), (1,[58, 389]), (-1,[89, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (1,[356, 24]), (-1,[256, 34]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 5 4 1 6 8
def clause : Clause := [[(-1,[146, 358]), (-1,[168, 345]), (1,[468, 135]), (-1,[148, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (1,[678, 135]), (-1,[178, 356]), (-1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 5 6 2 3 8 9
def clause : Clause := [[(-1,[238, 569]), (-1,[389, 256]), (1,[289, 356]), (-1,[239, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 5 8 0 3 4 1
def clause : Clause := [[(-1,[34, 158]), (1,[134, 58]), (-1,[14, 358]), (-1,[13, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(-1,[36, 168]), (-1,[16, 368]), (1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 4 1 3 6 7 8
def clause : Clause := [[(-1,[367, 148]), (1,[678, 134]), (-1,[378, 146]), (-1,[368, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 5 6 2 3 1 8
def clause : Clause := [[(-1,[123, 568]), (-1,[138, 256]), (1,[128, 356]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 1 8 0 3 6 7
def clause : Clause := [[(1,[36, 178]), (-1,[367, 18]), (-1,[67, 138]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C63.terms (by simpa [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C64.terms (by simpa [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 57, 34], ⟨378, false, (48381/125000)⟩⟩, ⟨.polynomial 1, [98, 84, 96, 90, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [96, 85, 0, 86, 28], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 3, [91, 81, 90, 86, 24], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [100, 69, 98, 75, 20], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [81, 76, 80, 77, 16], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [80, 69, 77, 76, 19], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [1, 55, 78, 68, 24], ⟨349, true, (73633/250000)⟩⟩]
def state0 : List Endpoint := [⟨349, true, (73633/250000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨378, false, (48381/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 47, 79, 67, 17], ⟨248, true, (13907/125000)⟩⟩, ⟨.polynomial 9, [82, 49, 80, 55, 12], ⟨247, true, (181781/1000000)⟩⟩, ⟨.polynomial 10, [70, 50, 2, 56, 13], ⟨347, true, (14623/125000)⟩⟩, ⟨.polynomial 11, [102, 45, 94, 68, 19], ⟨57, true, (181919/1000000)⟩⟩, ⟨.polynomial 12, [96, 47, 8, 50, 31], ⟨156, true, (24951/200000)⟩⟩, ⟨.polynomial 13, [97, 45, 96, 50, 14], ⟨59, true, (53923/500000)⟩⟩, ⟨.polynomial 14, [72, 48, 71, 52, 22], ⟨157, true, (181919/1000000)⟩⟩, ⟨.polynomial 15, [73, 47, 71, 52, 16], ⟨359, true, (172893/1000000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (172893/1000000)⟩, ⟨157, true, (181919/1000000)⟩, ⟨59, true, (53923/500000)⟩, ⟨156, true, (24951/200000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨347, true, (14623/125000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨248, true, (13907/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [110, 60, 96, 89, 28], ⟨14, true, (29243/250000)⟩⟩, ⟨.polynomial 17, [14, 54, 97, 55, 17], ⟨15, true, (108021/1000000)⟩⟩, ⟨.polynomial 18, [16, 74, 101, 94, 32], ⟨38, true, (13907/125000)⟩⟩, ⟨.polynomial 19, [102, 50, 16, 54, 20], ⟨68, true, (28163/250000)⟩⟩, ⟨.polynomial 20, [96, 58, 86, 76, 34], ⟨138, true, (25699/200000)⟩⟩, ⟨.polynomial 21, [16, 65, 101, 92, 41], ⟨129, true, (111251/1000000)⟩⟩, ⟨.polynomial 22, [9, 3, 53, 113, 57, 112, 23], ⟨36, true, (94789/1000000)⟩⟩, ⟨.polynomial 23, [93, 108, 86, 111, 91, 110, 50], ⟨569, true, (112813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (112813/1000000)⟩, ⟨36, true, (94789/1000000)⟩, ⟨129, true, (111251/1000000)⟩, ⟨138, true, (25699/200000)⟩, ⟨68, true, (28163/250000)⟩, ⟨38, true, (13907/125000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (29243/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [55, 112, 59, 7, 62, 111, 45], ⟨156, true, (81757/500000)⟩⟩, ⟨.polynomial 25, [69, 118, 3, 112, 96, 107, 41], ⟨69, true, (115043/1000000)⟩⟩, ⟨.polynomial 26, [113, 95, 6, 100, 112, 96, 52], ⟨468, true, (120759/1000000)⟩⟩, ⟨.polynomial 27, [73, 11, 67, 85, 71, 84, 37], ⟨179, true, (142627/1000000)⟩⟩, ⟨.polynomial 28, [66, 80, 60, 83, 65, 81, 28], ⟨356, true, (71839/500000)⟩⟩, ⟨.polynomial 29, [77, 106, 97, 18, 100, 86, 46], ⟨379, true, (4793/31250)⟩⟩, ⟨.polynomial 30, [87, 75, 64, 90, 86, 76, 35], ⟨378, true, (3993/25000)⟩⟩, ⟨.polynomial 31, [67, 76, 65, 78, 66, 77, 36], ⟨678, true, (105597/1000000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (105597/1000000)⟩, ⟨378, true, (3993/25000)⟩, ⟨379, true, (4793/31250)⟩, ⟨356, true, (71839/500000)⟩, ⟨179, true, (142627/1000000)⟩, ⟨468, true, (120759/1000000)⟩, ⟨69, true, (115043/1000000)⟩, ⟨156, true, (81757/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [14, 5, 70, 119, 29, 83, 51], ⟨146, true, (61361/500000)⟩⟩, ⟨.polynomial 33, [15, 74, 30, 83, 116, 79, 34], ⟨47, true, (20161/200000)⟩⟩, ⟨.polynomial 34, [28, 67, 105, 91, 109, 84, 43], ⟨257, true, (59647/500000)⟩⟩, ⟨.polynomial 35, [126, 66, 91, 117, 16, 10, 54], ⟨136, true, (4783/50000)⟩⟩, ⟨.polynomial 36, [124, 67, 87, 33, 123, 74, 40], ⟨56, true, (159987/1000000)⟩⟩, ⟨.polynomial 37, [19, 5, 75, 116, 34, 73, 56], ⟨167, true, (98051/1000000)⟩⟩, ⟨.polynomial 38, [94, 12, 121, 90, 19, 14, 61], ⟨689, true, (3893/31250)⟩⟩, ⟨.polynomial 39, [33, 67, 110, 8, 114, 80, 48], ⟨278, true, (87241/500000)⟩⟩]
def state4 : List Endpoint := [⟨278, true, (87241/500000)⟩, ⟨689, true, (3893/31250)⟩, ⟨167, true, (98051/1000000)⟩, ⟨56, true, (159987/1000000)⟩, ⟨136, true, (4783/50000)⟩, ⟨257, true, (59647/500000)⟩, ⟨47, true, (20161/200000)⟩, ⟨146, true, (61361/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨278, true, (87241/500000)⟩, ⟨689, true, (3893/31250)⟩, ⟨167, true, (98051/1000000)⟩, ⟨56, true, (159987/1000000)⟩, ⟨136, true, (4783/50000)⟩, ⟨257, true, (59647/500000)⟩, ⟨47, true, (20161/200000)⟩, ⟨146, true, (61361/500000)⟩, ⟨678, true, (105597/1000000)⟩, ⟨378, true, (3993/25000)⟩, ⟨379, true, (4793/31250)⟩, ⟨356, true, (71839/500000)⟩, ⟨179, true, (142627/1000000)⟩, ⟨468, true, (120759/1000000)⟩, ⟨69, true, (115043/1000000)⟩, ⟨156, true, (81757/500000)⟩, ⟨569, true, (112813/1000000)⟩, ⟨36, true, (94789/1000000)⟩, ⟨129, true, (111251/1000000)⟩, ⟨138, true, (25699/200000)⟩, ⟨68, true, (28163/250000)⟩, ⟨38, true, (13907/125000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (29243/250000)⟩, ⟨359, true, (172893/1000000)⟩, ⟨157, true, (181919/1000000)⟩, ⟨59, true, (53923/500000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨347, true, (14623/125000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨248, true, (13907/125000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨489, false, (4335150027/6300100000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14026145579/25000000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨28, false, (143350113/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (53333/125000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53369/125000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 82, 83, 86, 88, 89, 90, 92, 94, 97, 99, 100, 102, 103, 104, 107, 110, 111, 113, 115, 116, 119, 120, 121, 123, 127, 131, 132, 133, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 89, 76], ⟨37, true, (280789/1000000)⟩⟩, ⟨.polynomial 41, [18, 15, 76], ⟨39, true, (18927/62500)⟩⟩, ⟨.polynomial 42, [8, 29, 76], ⟨45, true, (93931/250000)⟩⟩, ⟨.polynomial 43, [96, 23, 16], ⟨48, true, (326411/1000000)⟩⟩, ⟨.polynomial 44, [31, 54, 68], ⟨78, false, (75197/125000)⟩⟩, ⟨.polynomial 45, [25, 19, 6], ⟨89, true, (352271/1000000)⟩⟩, ⟨.polynomial 46, [35, 53, 74], ⟨279, false, (300857/500000)⟩⟩, ⟨.polynomial 47, [91, 88, 23], ⟨259, true, (298813/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (298813/1000000)⟩, ⟨279, false, (300857/500000)⟩, ⟨89, true, (352271/1000000)⟩, ⟨78, false, (75197/125000)⟩, ⟨48, true, (326411/1000000)⟩, ⟨45, true, (93931/250000)⟩, ⟨39, true, (18927/62500)⟩, ⟨37, true, (280789/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [13, 8, 72], ⟨258, true, (48347/125000)⟩⟩, ⟨.polynomial 49, [92, 91, 11], ⟨127, true, (284051/1000000)⟩⟩, ⟨.polynomial 50, [38, 87, 84], ⟨345, true, (37873/125000)⟩⟩, ⟨.polynomial 51, [39, 21, 79], ⟨349, true, (2271/6250)⟩⟩, ⟨.polynomial 52, [89, 21, 76], ⟨358, true, (8643/25000)⟩⟩, ⟨.polynomial 53, [17, 88, 73], ⟨139, true, (14083/50000)⟩⟩, ⟨.polynomial 54, [88, 85, 39], ⟨145, true, (367919/1000000)⟩⟩, ⟨.polynomial 55, [22, 28, 76], ⟨148, true, (336481/1000000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (336481/1000000)⟩, ⟨145, true, (367919/1000000)⟩, ⟨139, true, (14083/50000)⟩, ⟨358, true, (8643/25000)⟩, ⟨349, true, (2271/6250)⟩, ⟨345, true, (37873/125000)⟩, ⟨127, true, (284051/1000000)⟩, ⟨258, true, (48347/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [87, 84, 28], ⟨149, true, (328627/1000000)⟩⟩, ⟨.polynomial 57, [32, 53, 78], ⟨568, false, (582539/1000000)⟩⟩, ⟨.polynomial 58, [20, 79, 26], ⟨178, true, (37081/125000)⟩⟩, ⟨.polynomial 59, [80, 79, 20], ⟨189, true, (19411/62500)⟩⟩, ⟨.polynomial 60, [115, 15], ⟨28, true, (114933/1000000)⟩⟩, ⟨.polynomial 61, [8, 3], ⟨368, true, (37213/250000)⟩⟩, ⟨.polynomial 62, [109, 15], ⟨237, true, (7181/62500)⟩⟩, ⟨.polynomial 63, [55], ⟨123, true, (103239/1000000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (103239/1000000)⟩, ⟨237, true, (7181/62500)⟩, ⟨368, true, (37213/250000)⟩, ⟨28, true, (114933/1000000)⟩, ⟨189, true, (19411/62500)⟩, ⟨178, true, (37081/125000)⟩, ⟨568, false, (582539/1000000)⟩, ⟨149, true, (328627/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [46], ⟨13, true, (108021/1000000)⟩⟩, ⟨.polynomial 65, [10], ⟨134, false, (632081/1000000)⟩⟩, ⟨.polynomial 66, [15], ⟨135, false, (87127/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [84, 58, 120, 123, 118, 17, 98], ⟨167, true, (19/160)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [84, 112, 31, 124, 27, 5, 105], ⟨367, true, (123387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 104, 43, 46, 25, 107, 96], ⟨468, true, (70051/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [81, 0, 50, 123, 52, 15, 96], ⟨156, true, (54819/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [82, 1, 51, 124, 121, 14, 11], ⟨169, true, (155123/1000000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (155123/1000000)⟩, ⟨156, true, (54819/250000)⟩, ⟨468, true, (70051/500000)⟩, ⟨367, true, (123387/1000000)⟩, ⟨167, true, (19/160)⟩, ⟨135, false, (87127/125000)⟩, ⟨134, false, (632081/1000000)⟩, ⟨13, true, (108021/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [81, 33, 46, 52, 130, 120, 119], ⟨236, true, (23381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 102, 114, 64, 130, 56, 123], ⟨16, true, (95543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [81, 102, 114, 63, 82, 79], ⟨127, false, (89759/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [0, 7, 117, 118, 27, 100, 98], ⟨569, true, (25407/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [29, 95, 117, 118, 65, 121], ⟨246, true, (135359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [80, 111, 114, 65, 12, 60, 59], ⟨17, true, (109473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [81, 112, 115, 66, 5, 1, 122], ⟨267, true, (103753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [82, 113, 116, 67, 25, 22, 104], ⟨179, true, (161857/1000000)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (161857/1000000)⟩, ⟨267, true, (103753/1000000)⟩, ⟨17, true, (109473/1000000)⟩, ⟨246, true, (135359/1000000)⟩, ⟨569, true, (25407/200000)⟩, ⟨127, false, (89759/125000)⟩, ⟨16, true, (95543/1000000)⟩, ⟨236, true, (23381/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨179, true, (161857/1000000)⟩, ⟨267, true, (103753/1000000)⟩, ⟨17, true, (109473/1000000)⟩, ⟨569, true, (25407/200000)⟩, ⟨16, true, (95543/1000000)⟩, ⟨169, true, (155123/1000000)⟩, ⟨156, true, (54819/250000)⟩, ⟨367, true, (123387/1000000)⟩, ⟨167, true, (19/160)⟩, ⟨135, false, (87127/125000)⟩, ⟨134, false, (632081/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨123, true, (103239/1000000)⟩, ⟨368, true, (37213/250000)⟩, ⟨28, true, (114933/1000000)⟩, ⟨178, true, (37081/125000)⟩, ⟨148, true, (336481/1000000)⟩, ⟨145, true, (367919/1000000)⟩, ⟨358, true, (8643/25000)⟩, ⟨349, true, (2271/6250)⟩, ⟨258, true, (48347/125000)⟩, ⟨89, true, (352271/1000000)⟩, ⟨45, true, (93931/250000)⟩, ⟨39, true, (18927/62500)⟩, ⟨689, true, (3893/31250)⟩, ⟨56, true, (159987/1000000)⟩, ⟨136, true, (4783/50000)⟩, ⟨47, true, (20161/200000)⟩, ⟨146, true, (61361/500000)⟩, ⟨378, true, (3993/25000)⟩, ⟨379, true, (4793/31250)⟩, ⟨356, true, (71839/500000)⟩, ⟨69, true, (115043/1000000)⟩, ⟨129, true, (111251/1000000)⟩, ⟨138, true, (25699/200000)⟩, ⟨38, true, (13907/125000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨359, true, (172893/1000000)⟩, ⟨157, true, (181919/1000000)⟩, ⟨59, true, (53923/500000)⟩, ⟨347, true, (14623/125000)⟩, ⟨248, true, (13907/125000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨489, false, (4335150027/6300100000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14026145579/25000000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨28, false, (143350113/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (53333/125000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53369/125000)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 4, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 25, 27, 28, 31, 34, 37, 38, 41, 43, 44, 46, 47, 49, 50, 51, 54, 58, 59, 61, 62, 64, 65, 66, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 121, 123, 124, 125, 126, 127, 128, 130, 132, 133, 134, 135, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [52, 79, 81, 40, 80, 74, 3], ⟨679, true, (130133/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [52, 70, 30, 82, 36, 59], ⟨78, false, (286973/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [53, 71, 31, 83, 25, 41, 23], ⟨79, true, (89579/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,8, true⟩, [54, 72, 32, 84, 93, 58], ⟨278, false, (137899/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,8, true⟩, [55, 73, 33, 85, 38, 49], ⟨178, false, (27293/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [55, 10, 85, 31, 87, 21, 77], ⟨468, true, (151603/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [56, 11, 86, 32, 87, 44, 74], ⟨567, true, (13123/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [57, 12, 87, 33, 25, 78, 74], ⟨568, true, (174967/500000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (174967/500000)⟩, ⟨567, true, (13123/125000)⟩, ⟨468, true, (151603/1000000)⟩, ⟨178, false, (27293/50000)⟩, ⟨278, false, (137899/250000)⟩, ⟨79, true, (89579/500000)⟩, ⟨78, false, (286973/500000)⟩, ⟨679, true, (130133/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [58, 13, 88, 34, 37, 23, 73], ⟨678, true, (135447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 47, 85, 88, 102, 34, 13], ⟨67, true, (52139/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [57, 10, 83, 86, 66, 43], ⟨279, false, (574099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [58, 11, 84, 87, 94, 30], ⟨347, true, (32037/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [59, 12, 85, 88, 28, 84], ⟨478, true, (24959/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [60, 13, 86, 89, 61, 83], ⟨157, false, (372251/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [59, 80, 6, 20, 108, 25, 49], ⟨36, true, (18027/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [60, 81, 7, 21, 51, 73], ⟨56, false, (46093/125000)⟩⟩]
def state11 : List Endpoint := [⟨56, false, (46093/125000)⟩, ⟨36, true, (18027/125000)⟩, ⟨157, false, (372251/1000000)⟩, ⟨478, true, (24959/250000)⟩, ⟨347, true, (32037/250000)⟩, ⟨279, false, (574099/1000000)⟩, ⟨67, true, (52139/500000)⟩, ⟨678, true, (135447/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,8, false⟩, [61, 82, 8, 22, 108, 58], ⟨68, true, (15217/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 4,9, true⟩, [62, 83, 9, 23, 94, 64, 63], ⟨469, false, (8651/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [63, 84, 10, 24, 85, 62], ⟨689, false, (201137/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,2, false⟩, [14, 10, 85, 27, 115, 114, 33], ⟨26, true, (6473/50000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 3,5, true⟩, [15, 11, 86, 28, 29, 101, 38], ⟨356, false, (13423/40000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 5,9, false⟩, [16, 12, 87, 29, 91, 89, 88], ⟨569, true, (133463/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 2,3, false⟩, [66, 46, 27, 88, 34, 112, 111], ⟨236, true, (59959/500000)⟩⟩, ⟨.polynomial 67, [3, 48, 109], ⟨25, true, (382447/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (382447/1000000)⟩, ⟨236, true, (59959/500000)⟩, ⟨569, true, (133463/1000000)⟩, ⟨356, false, (13423/40000)⟩, ⟨26, true, (6473/50000)⟩, ⟨689, false, (201137/500000)⟩, ⟨469, false, (8651/15625)⟩, ⟨68, true, (15217/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [4, 14, 25], ⟨27, true, (337491/1000000)⟩⟩, ⟨.polynomial 69, [10, 50, 56], ⟨35, true, (447881/1000000)⟩⟩, ⟨.polynomial 70, [11, 16, 33], ⟨37, true, (371881/1000000)⟩⟩, ⟨.polynomial 71, [12, 59, 107], ⟨39, true, (352259/1000000)⟩⟩, ⟨.polynomial 72, [55, 25, 101], ⟨49, true, (372963/1000000)⟩⟩, ⟨.polynomial 73, [6, 113, 109], ⟨239, true, (152959/500000)⟩⟩, ⟨.polynomial 74, [116, 115, 36], ⟨125, true, (101319/250000)⟩⟩, ⟨.polynomial 75, [117, 115, 9], ⟨259, true, (319463/1000000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (319463/1000000)⟩, ⟨125, true, (101319/250000)⟩, ⟨239, true, (152959/500000)⟩, ⟨49, true, (372963/1000000)⟩, ⟨39, true, (352259/1000000)⟩, ⟨37, true, (371881/1000000)⟩, ⟨35, true, (447881/1000000)⟩, ⟨27, true, (337491/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [20, 113, 111], ⟨345, true, (78537/250000)⟩⟩, ⟨.polynomial 77, [21, 63, 106], ⟨349, true, (93631/250000)⟩⟩, ⟨.polynomial 78, [65, 60, 40], ⟨135, true, (229307/500000)⟩⟩, ⟨.polynomial 79, [61, 42, 43], ⟨137, true, (337797/1000000)⟩⟩, ⟨.polynomial 80, [62, 116, 41], ⟨139, true, (343783/1000000)⟩⟩, ⟨.polynomial 81, [116, 112, 30], ⟨456, true, (36373/125000)⟩⟩, ⟨.polynomial 82, [66, 32, 104], ⟨148, true, (14693/40000)⟩⟩, ⟨.polynomial 83, [115, 112, 39], ⟨149, true, (347857/1000000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (347857/1000000)⟩, ⟨148, true, (14693/40000)⟩, ⟨456, true, (36373/125000)⟩, ⟨139, true, (343783/1000000)⟩, ⟨137, true, (337797/1000000)⟩, ⟨135, true, (229307/500000)⟩, ⟨349, true, (93631/250000)⟩, ⟨345, true, (78537/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨149, true, (347857/1000000)⟩, ⟨148, true, (14693/40000)⟩, ⟨456, true, (36373/125000)⟩, ⟨139, true, (343783/1000000)⟩, ⟨137, true, (337797/1000000)⟩, ⟨135, true, (229307/500000)⟩, ⟨349, true, (93631/250000)⟩, ⟨345, true, (78537/250000)⟩, ⟨259, true, (319463/1000000)⟩, ⟨125, true, (101319/250000)⟩, ⟨239, true, (152959/500000)⟩, ⟨49, true, (372963/1000000)⟩, ⟨39, true, (352259/1000000)⟩, ⟨37, true, (371881/1000000)⟩, ⟨35, true, (447881/1000000)⟩, ⟨27, true, (337491/1000000)⟩, ⟨25, true, (382447/1000000)⟩, ⟨236, true, (59959/500000)⟩, ⟨356, false, (13423/40000)⟩, ⟨26, true, (6473/50000)⟩, ⟨689, false, (201137/500000)⟩, ⟨469, false, (8651/15625)⟩, ⟨68, true, (15217/125000)⟩, ⟨56, false, (46093/125000)⟩, ⟨36, true, (18027/125000)⟩, ⟨157, false, (372251/1000000)⟩, ⟨478, true, (24959/250000)⟩, ⟨279, false, (574099/1000000)⟩, ⟨67, true, (52139/500000)⟩, ⟨678, true, (135447/1000000)⟩, ⟨568, true, (174967/500000)⟩, ⟨567, true, (13123/125000)⟩, ⟨278, false, (137899/250000)⟩, ⟨78, false, (286973/500000)⟩, ⟨679, true, (130133/1000000)⟩, ⟨267, true, (103753/1000000)⟩, ⟨17, true, (109473/1000000)⟩, ⟨16, true, (95543/1000000)⟩, ⟨169, true, (155123/1000000)⟩, ⟨156, true, (54819/250000)⟩, ⟨167, true, (19/160)⟩, ⟨135, false, (87127/125000)⟩, ⟨134, false, (632081/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨368, true, (37213/250000)⟩, ⟨145, true, (367919/1000000)⟩, ⟨358, true, (8643/25000)⟩, ⟨258, true, (48347/125000)⟩, ⟨45, true, (93931/250000)⟩, ⟨138, true, (25699/200000)⟩, ⟨38, true, (13907/125000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨359, true, (172893/1000000)⟩, ⟨248, true, (13907/125000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14026145579/25000000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨28, false, (143350113/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (53333/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 42, 44, 45, 46, 48, 49, 50, 51, 53, 57, 58, 60, 62, 74, 75, 76, 77, 81, 83, 84, 85, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 130, 131, 132, 133, 136, 137] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [81, 80, 34], ⟨469, true, (316133/1000000)⟩⟩, ⟨.polynomial 85, [27, 81, 74], ⟨489, true, (71459/250000)⟩⟩, ⟨.polynomial 86, [42, 76, 31], ⟨178, true, (347197/1000000)⟩⟩, ⟨.polynomial 1, [101, 98, 19, 53, 71], ⟨28, true, (122181/1000000)⟩⟩, ⟨.polynomial 5, [97, 95, 14, 57, 65], ⟨234, true, (112467/1000000)⟩⟩, ⟨.polynomial 87, [98, 57, 15, 51, 64], ⟨235, true, (176581/1000000)⟩⟩, ⟨.polynomial 88, [1, 7, 98, 93, 48], ⟨248, true, (64067/500000)⟩⟩, ⟨.polynomial 10, [95, 87, 13, 89, 64], ⟨347, true, (129959/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (129959/1000000)⟩, ⟨248, true, (64067/500000)⟩, ⟨235, true, (176581/1000000)⟩, ⟨234, true, (112467/1000000)⟩, ⟨28, true, (122181/1000000)⟩, ⟨178, true, (347197/1000000)⟩, ⟨489, true, (71459/250000)⟩, ⟨469, true, (316133/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 89, [90, 6, 9, 88, 65], ⟨478, true, (26487/250000)⟩⟩, ⟨.polynomial 90, [75, 50, 60, 55, 88], ⟨35, false, (206623/250000)⟩⟩, ⟨.polynomial 11, [24, 87, 105, 96, 70], ⟨57, true, (37063/200000)⟩⟩, ⟨.polynomial 13, [62, 86, 106, 89, 67], ⟨59, true, (112841/1000000)⟩⟩, ⟨.polynomial 14, [17, 89, 98, 91, 72], ⟨157, true, (187057/1000000)⟩⟩, ⟨.polynomial 16, [110, 13, 107, 105, 75], ⟨14, true, (64193/500000)⟩⟩, ⟨.polynomial 91, [57, 93, 65, 63, 55], ⟨18, true, (127467/1000000)⟩⟩, ⟨.polynomial 17, [0, 93, 109, 94, 70], ⟨15, true, (110719/1000000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (110719/1000000)⟩, ⟨18, true, (127467/1000000)⟩, ⟨14, true, (64193/500000)⟩, ⟨157, true, (187057/1000000)⟩, ⟨59, true, (112841/1000000)⟩, ⟨57, true, (37063/200000)⟩, ⟨35, false, (206623/250000)⟩, ⟨478, true, (26487/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [57, 71, 65, 94, 95], ⟨139, false, (33789/50000)⟩⟩, ⟨.polynomial 93, [113, 56, 54, 19, 40], ⟨146, true, (65349/500000)⟩⟩, ⟨.polynomial 94, [114, 48, 40, 20, 41], ⟨468, true, (576/3125)⟩⟩, ⟨.polynomial 95, [36, 49, 109, 63, 37], ⟨268, true, (166301/1000000)⟩⟩, ⟨.polynomial 96, [106, 17, 24, 97, 45], ⟨378, true, (171133/1000000)⟩⟩, ⟨.polynomial 18, [17, 67, 116, 114, 84], ⟨38, true, (12727/100000)⟩⟩, ⟨.polynomial 97, [0, 101, 7, 68, 88], ⟨138, true, (18881/125000)⟩⟩, ⟨.polynomial 98, [32, 1, 102, 121, 70, 66, 13], ⟨128, true, (3821/20000)⟩⟩]
def state17 : List Endpoint := [⟨128, true, (3821/20000)⟩, ⟨138, true, (18881/125000)⟩, ⟨38, true, (12727/100000)⟩, ⟨378, true, (171133/1000000)⟩, ⟨268, true, (166301/1000000)⟩, ⟨468, true, (576/3125)⟩, ⟨146, true, (65349/500000)⟩, ⟨139, false, (33789/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [114, 35, 113, 72, 32, 120, 96], ⟨569, true, (4499/31250)⟩⟩, ⟨.polynomial 99, [32, 62, 70, 49, 30, 121, 67], ⟨56, true, (198907/1000000)⟩⟩, ⟨.polynomial 100, [26, 50, 29, 122, 32, 63, 68], ⟨69, true, (583/3125)⟩⟩, ⟨.polynomial 101, [101, 42, 7, 63, 3, 55, 60], ⟨126, true, (30279/250000)⟩⟩, ⟨.polynomial 102, [102, 41, 72, 64, 5, 56, 61], ⟨136, true, (116093/1000000)⟩⟩, ⟨.polynomial 103, [103, 18, 59, 65, 108, 57, 62], ⟨156, true, (222863/1000000)⟩⟩, ⟨.polynomial 104, [109, 42, 7, 18, 76, 124, 71], ⟨89, true, (105329/250000)⟩⟩, ⟨.polynomial 104, [72, 96, 8, 19, 77, 125, 110], ⟨39, false, (161883/200000)⟩⟩]
def state18 : List Endpoint := [⟨39, false, (161883/200000)⟩, ⟨89, true, (105329/250000)⟩, ⟨156, true, (222863/1000000)⟩, ⟨136, true, (116093/1000000)⟩, ⟨126, true, (30279/250000)⟩, ⟨69, true, (583/3125)⟩, ⟨56, true, (198907/1000000)⟩, ⟨569, true, (4499/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨39, false, (161883/200000)⟩, ⟨89, true, (105329/250000)⟩, ⟨156, true, (222863/1000000)⟩, ⟨136, true, (116093/1000000)⟩, ⟨126, true, (30279/250000)⟩, ⟨69, true, (583/3125)⟩, ⟨56, true, (198907/1000000)⟩, ⟨569, true, (4499/31250)⟩, ⟨138, true, (18881/125000)⟩, ⟨38, true, (12727/100000)⟩, ⟨378, true, (171133/1000000)⟩, ⟨468, true, (576/3125)⟩, ⟨146, true, (65349/500000)⟩, ⟨139, false, (33789/50000)⟩, ⟨15, true, (110719/1000000)⟩, ⟨18, true, (127467/1000000)⟩, ⟨14, true, (64193/500000)⟩, ⟨157, true, (187057/1000000)⟩, ⟨59, true, (112841/1000000)⟩, ⟨478, true, (26487/250000)⟩, ⟨347, true, (129959/1000000)⟩, ⟨248, true, (64067/500000)⟩, ⟨235, true, (176581/1000000)⟩, ⟨489, true, (71459/250000)⟩, ⟨469, true, (316133/1000000)⟩, ⟨149, true, (347857/1000000)⟩, ⟨148, true, (14693/40000)⟩, ⟨456, true, (36373/125000)⟩, ⟨345, true, (78537/250000)⟩, ⟨239, true, (152959/500000)⟩, ⟨37, true, (371881/1000000)⟩, ⟨35, true, (447881/1000000)⟩, ⟨27, true, (337491/1000000)⟩, ⟨25, true, (382447/1000000)⟩, ⟨236, true, (59959/500000)⟩, ⟨356, false, (13423/40000)⟩, ⟨26, true, (6473/50000)⟩, ⟨689, false, (201137/500000)⟩, ⟨469, false, (8651/15625)⟩, ⟨36, true, (18027/125000)⟩, ⟨279, false, (574099/1000000)⟩, ⟨67, true, (52139/500000)⟩, ⟨568, true, (174967/500000)⟩, ⟨567, true, (13123/125000)⟩, ⟨278, false, (137899/250000)⟩, ⟨78, false, (286973/500000)⟩, ⟨267, true, (103753/1000000)⟩, ⟨17, true, (109473/1000000)⟩, ⟨16, true, (95543/1000000)⟩, ⟨169, true, (155123/1000000)⟩, ⟨167, true, (19/160)⟩, ⟨135, false, (87127/125000)⟩, ⟨134, false, (632081/1000000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨368, true, (37213/250000)⟩, ⟨145, true, (367919/1000000)⟩, ⟨358, true, (8643/25000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨28, false, (143350113/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (53333/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 30, 31, 32, 33, 34, 39, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 105, [28, 4, 55, 34, 88, 90, 51], ⟨246, true, (87407/500000)⟩⟩, ⟨.polynomial 106, [80, 35, 9, 91, 57, 5, 52], ⟨268, true, (99813/500000)⟩⟩, ⟨.polynomial 107, [28, 87, 25, 5, 27, 56, 60], ⟨346, true, (172643/1000000)⟩⟩, ⟨.polynomial 28, [82, 88, 78, 6, 81, 57, 61], ⟨356, true, (160543/1000000)⟩⟩, ⟨.polynomial 108, [79, 34, 5, 90, 22, 14, 71], ⟨379, true, (18511/100000)⟩⟩, ⟨.polynomial 109, [27, 31, 61, 96, 97, 60, 57], ⟨258, true, (97529/250000)⟩⟩, ⟨.polynomial 30, [92, 32, 83, 94, 62, 88, 67], ⟨378, true, (18487/100000)⟩⟩, ⟨.polynomial 31, [50, 33, 84, 19, 49, 89, 68], ⟨678, true, (145223/1000000)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (145223/1000000)⟩, ⟨378, true, (18487/100000)⟩, ⟨258, true, (97529/250000)⟩, ⟨379, true, (18511/100000)⟩, ⟨356, true, (160543/1000000)⟩, ⟨346, true, (172643/1000000)⟩, ⟨268, true, (99813/500000)⟩, ⟨246, true, (87407/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [22, 19, 87, 103, 23, 35, 75], ⟨146, true, (139237/1000000)⟩⟩, ⟨.polynomial 33, [23, 28, 24, 93, 103, 91, 68], ⟨47, true, (105031/1000000)⟩⟩, ⟨.polynomial 110, [107, 52, 102, 16, 19, 100, 45], ⟨28, true, (93687/500000)⟩⟩, ⟨.polynomial 111, [44, 85, 5, 59, 0, 13, 78], ⟨126, true, (130747/1000000)⟩⟩, ⟨.polynomial 35, [43, 86, 68, 60, 21, 14, 79], ⟨136, true, (1837/15625)⟩⟩, ⟨.polynomial 112, [44, 87, 27, 67, 66, 55, 64], ⟨68, true, (27527/200000)⟩⟩, ⟨.polynomial 113, [101, 103, 35, 99, 106, 38, 51], ⟨234, true, (7763/62500)⟩⟩, ⟨.polynomial 114, [71, 104, 9, 100, 107, 22, 52], ⟨235, true, (101699/500000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (101699/500000)⟩, ⟨234, true, (7763/62500)⟩, ⟨68, true, (27527/200000)⟩, ⟨136, true, (1837/15625)⟩, ⟨126, true, (130747/1000000)⟩, ⟨28, true, (93687/500000)⟩, ⟨47, true, (105031/1000000)⟩, ⟨146, true, (139237/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 115, [95, 101, 24, 23, 72, 65, 67], ⟨689, true, (200737/1000000)⟩⟩, ⟨.polynomial 116, [56, 112, 14], ⟨34, true, (409859/1000000)⟩⟩, ⟨.polynomial 117, [57, 24, 14], ⟨35, true, (251833/500000)⟩⟩, ⟨.polynomial 41, [58, 24, 104], ⟨39, true, (13243/31250)⟩⟩, ⟨.polynomial 118, [61, 6, 12], ⟨78, true, (6049/15625)⟩⟩, ⟨.polynomial 45, [7, 26, 4], ⟨89, true, (131233/250000)⟩⟩, ⟨.polynomial 119, [21, 10, 13], ⟨124, true, (222399/500000)⟩⟩, ⟨.polynomial 47, [113, 112, 30], ⟨259, true, (20623/62500)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (20623/62500)⟩, ⟨124, true, (222399/500000)⟩, ⟨89, true, (131233/250000)⟩, ⟨78, true, (6049/15625)⟩, ⟨39, true, (13243/31250)⟩, ⟨35, true, (251833/500000)⟩, ⟨34, true, (409859/1000000)⟩, ⟨689, true, (200737/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [12, 70, 74], ⟨127, true, (1413/4000)⟩⟩, ⟨.polynomial 50, [45, 111, 109], ⟨345, true, (315959/1000000)⟩⟩, ⟨.polynomial 120, [23, 13, 17], ⟨134, true, (53681/125000)⟩⟩, ⟨.polynomial 51, [47, 22, 107], ⟨349, true, (408069/1000000)⟩⟩, ⟨.polynomial 121, [24, 15, 30], ⟨135, true, (250487/500000)⟩⟩, ⟨.polynomial 52, [115, 22, 106], ⟨358, true, (37087/100000)⟩⟩, ⟨.polynomial 53, [17, 115, 79], ⟨139, true, (365691/1000000)⟩⟩, ⟨.polynomial 54, [115, 113, 48], ⟨145, true, (373057/1000000)⟩⟩]
def state22 : List Endpoint := [⟨145, true, (373057/1000000)⟩, ⟨139, true, (365691/1000000)⟩, ⟨358, true, (37087/100000)⟩, ⟨135, true, (250487/500000)⟩, ⟨349, true, (408069/1000000)⟩, ⟨134, true, (53681/125000)⟩, ⟨345, true, (315959/1000000)⟩, ⟨127, true, (1413/4000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨145, true, (373057/1000000)⟩, ⟨139, true, (365691/1000000)⟩, ⟨358, true, (37087/100000)⟩, ⟨135, true, (250487/500000)⟩, ⟨349, true, (408069/1000000)⟩, ⟨134, true, (53681/125000)⟩, ⟨345, true, (315959/1000000)⟩, ⟨127, true, (1413/4000)⟩, ⟨259, true, (20623/62500)⟩, ⟨124, true, (222399/500000)⟩, ⟨89, true, (131233/250000)⟩, ⟨78, true, (6049/15625)⟩, ⟨39, true, (13243/31250)⟩, ⟨35, true, (251833/500000)⟩, ⟨34, true, (409859/1000000)⟩, ⟨689, true, (200737/1000000)⟩, ⟨235, true, (101699/500000)⟩, ⟨234, true, (7763/62500)⟩, ⟨68, true, (27527/200000)⟩, ⟨136, true, (1837/15625)⟩, ⟨126, true, (130747/1000000)⟩, ⟨28, true, (93687/500000)⟩, ⟨47, true, (105031/1000000)⟩, ⟨146, true, (139237/1000000)⟩, ⟨678, true, (145223/1000000)⟩, ⟨378, true, (18487/100000)⟩, ⟨379, true, (18511/100000)⟩, ⟨356, true, (160543/1000000)⟩, ⟨268, true, (99813/500000)⟩, ⟨246, true, (87407/500000)⟩, ⟨39, false, (161883/200000)⟩, ⟨156, true, (222863/1000000)⟩, ⟨69, true, (583/3125)⟩, ⟨56, true, (198907/1000000)⟩, ⟨569, true, (4499/31250)⟩, ⟨138, true, (18881/125000)⟩, ⟨38, true, (12727/100000)⟩, ⟨468, true, (576/3125)⟩, ⟨139, false, (33789/50000)⟩, ⟨15, true, (110719/1000000)⟩, ⟨14, true, (64193/500000)⟩, ⟨157, true, (187057/1000000)⟩, ⟨59, true, (112841/1000000)⟩, ⟨478, true, (26487/250000)⟩, ⟨347, true, (129959/1000000)⟩, ⟨469, true, (316133/1000000)⟩, ⟨149, true, (347857/1000000)⟩, ⟨239, true, (152959/500000)⟩, ⟨37, true, (371881/1000000)⟩, ⟨27, true, (337491/1000000)⟩, ⟨26, true, (6473/50000)⟩, ⟨469, false, (8651/15625)⟩, ⟨36, true, (18027/125000)⟩, ⟨279, false, (574099/1000000)⟩, ⟨67, true, (52139/500000)⟩, ⟨278, false, (137899/250000)⟩, ⟨78, false, (286973/500000)⟩, ⟨17, true, (109473/1000000)⟩, ⟨169, true, (155123/1000000)⟩, ⟨167, true, (19/160)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨28, false, (143350113/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 34, 37, 38, 39, 40, 41, 43, 45, 46, 48, 49, 50, 51, 52, 56, 57, 61, 62, 64, 68, 70, 71, 72, 73, 76, 77, 79, 81, 82, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 124, 125, 126, 127, 128, 129] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 55, [23, 37, 76], ⟨148, true, (416557/1000000)⟩⟩, ⟨.polynomial 122, [44, 83, 76], ⟨489, true, (72987/250000)⟩⟩, ⟨.polynomial 57, [33, 64, 78], ⟨568, false, (52319/100000)⟩⟩, ⟨.polynomial 58, [62, 79, 27], ⟨178, true, (356973/1000000)⟩⟩, ⟨.polynomial 59, [80, 62, 19], ⟨189, true, (22443/50000)⟩⟩, ⟨.polynomial 61, [7, 2], ⟨368, true, (181197/1000000)⟩⟩, ⟨.polynomial 62, [53, 59], ⟨237, true, (134239/1000000)⟩⟩, ⟨.polynomial 63, [24], ⟨123, true, (7763/62500)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (7763/62500)⟩, ⟨237, true, (134239/1000000)⟩, ⟨368, true, (181197/1000000)⟩, ⟨189, true, (22443/50000)⟩, ⟨178, true, (356973/1000000)⟩, ⟨568, false, (52319/100000)⟩, ⟨489, true, (72987/250000)⟩, ⟨148, true, (416557/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [47], ⟨13, true, (110719/1000000)⟩⟩, ⟨.polynomial 65, [9], ⟨134, false, (626943/1000000)⟩⟩, ⟨.polynomial 65, [15], ⟨145, false, (71319/125000)⟩⟩, ⟨.polynomial 66, [17], ⟨135, false, (684041/1000000)⟩⟩, ⟨.polynomial 66, [15], ⟨345, false, (249513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [87, 42, 108, 63, 70, 20, 97], ⟨167, true, (529/4000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [87, 105, 47, 64, 28, 31, 20], ⟨346, true, (39737/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [88, 106, 48, 65, 63, 8, 103], ⟨367, true, (35619/250000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (35619/250000)⟩, ⟨346, true, (39737/200000)⟩, ⟨167, true, (529/4000)⟩, ⟨345, false, (249513/500000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨145, false, (71319/125000)⟩, ⟨134, false, (626943/1000000)⟩, ⟨13, true, (110719/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [46, 103, 48, 68, 27, 41, 91], ⟨678, true, (14797/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [87, 54, 35, 112, 110, 63, 12], ⟨169, true, (36707/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,8, true⟩, [74, 1, 36, 72, 90, 73], ⟨268, false, (28917/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [75, 2, 37, 73, 58, 60, 100], ⟨156, true, (234999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [88, 35, 52, 38, 117, 112, 67], ⟨236, true, (63217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [88, 66, 111, 50, 117, 61, 114], ⟨16, true, (48377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [9, 108, 110, 66, 13, 62, 61], ⟨17, true, (114011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [10, 109, 111, 67, 110, 68, 57], ⟨679, true, (147857/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (147857/1000000)⟩, ⟨17, true, (114011/1000000)⟩, ⟨16, true, (48377/500000)⟩, ⟨236, true, (63217/500000)⟩, ⟨156, true, (234999/1000000)⟩, ⟨268, false, (28917/62500)⟩, ⟨169, true, (36707/200000)⟩, ⟨678, true, (14797/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [88, 103, 49, 112, 37, 118], ⟨57, true, (194369/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [89, 104, 50, 113, 61, 94], ⟨78, false, (571347/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [90, 105, 51, 114, 38, 68, 36], ⟨79, true, (11509/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [91, 106, 52, 115, 6, 118, 55], ⟨267, true, (11573/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [92, 107, 53, 116, 31, 109], ⟨157, true, (48483/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,8, true⟩, [93, 108, 54, 117, 64, 91], ⟨178, false, (542199/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [94, 109, 55, 118, 31, 110, 25], ⟨179, true, (195007/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [69, 13, 118, 50, 119, 2, 109], ⟨567, true, (10689/100000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (10689/100000)⟩, ⟨179, true, (195007/1000000)⟩, ⟨178, false, (542199/1000000)⟩, ⟨157, true, (48483/250000)⟩, ⟨267, true, (11573/100000)⟩, ⟨79, true, (11509/50000)⟩, ⟨78, false, (571347/1000000)⟩, ⟨57, true, (194369/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨567, true, (10689/100000)⟩, ⟨179, true, (195007/1000000)⟩, ⟨178, false, (542199/1000000)⟩, ⟨157, true, (48483/250000)⟩, ⟨267, true, (11573/100000)⟩, ⟨79, true, (11509/50000)⟩, ⟨78, false, (571347/1000000)⟩, ⟨57, true, (194369/1000000)⟩, ⟨679, true, (147857/1000000)⟩, ⟨17, true, (114011/1000000)⟩, ⟨16, true, (48377/500000)⟩, ⟨236, true, (63217/500000)⟩, ⟨156, true, (234999/1000000)⟩, ⟨268, false, (28917/62500)⟩, ⟨169, true, (36707/200000)⟩, ⟨367, true, (35619/250000)⟩, ⟨346, true, (39737/200000)⟩, ⟨167, true, (529/4000)⟩, ⟨345, false, (249513/500000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨145, false, (71319/125000)⟩, ⟨134, false, (626943/1000000)⟩, ⟨13, true, (110719/1000000)⟩, ⟨123, true, (7763/62500)⟩, ⟨368, true, (181197/1000000)⟩, ⟨178, true, (356973/1000000)⟩, ⟨489, true, (72987/250000)⟩, ⟨148, true, (416557/1000000)⟩, ⟨358, true, (37087/100000)⟩, ⟨349, true, (408069/1000000)⟩, ⟨134, true, (53681/125000)⟩, ⟨259, true, (20623/62500)⟩, ⟨124, true, (222399/500000)⟩, ⟨89, true, (131233/250000)⟩, ⟨689, true, (200737/1000000)⟩, ⟨235, true, (101699/500000)⟩, ⟨234, true, (7763/62500)⟩, ⟨68, true, (27527/200000)⟩, ⟨136, true, (1837/15625)⟩, ⟨126, true, (130747/1000000)⟩, ⟨28, true, (93687/500000)⟩, ⟨47, true, (105031/1000000)⟩, ⟨146, true, (139237/1000000)⟩, ⟨378, true, (18487/100000)⟩, ⟨379, true, (18511/100000)⟩, ⟨356, true, (160543/1000000)⟩, ⟨246, true, (87407/500000)⟩, ⟨56, true, (198907/1000000)⟩, ⟨138, true, (18881/125000)⟩, ⟨38, true, (12727/100000)⟩, ⟨139, false, (33789/50000)⟩, ⟨15, true, (110719/1000000)⟩, ⟨239, true, (152959/500000)⟩, ⟨37, true, (371881/1000000)⟩, ⟨27, true, (337491/1000000)⟩, ⟨469, false, (8651/15625)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 34, 36, 37, 40, 41, 42, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 65, 67, 68, 70, 71, 79, 80, 81, 83, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [50, 14, 81, 38, 28, 75, 71], ⟨568, true, (180531/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [51, 15, 82, 39, 44, 26, 70], ⟨678, true, (77139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 5, 80, 82, 90, 49, 12], ⟨67, true, (55437/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [62, 4, 79, 81, 33, 32], ⟨347, true, (33963/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [63, 5, 80, 82, 31, 30], ⟨478, true, (4597/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [60, 13, 81, 82, 41, 16, 57], ⟨237, true, (4847/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [64, 76, 5, 18, 57, 70], ⟨56, false, (177263/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 4,8, true⟩, [65, 77, 6, 19, 86, 34], ⟨468, true, (189561/1000000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (189561/1000000)⟩, ⟨56, false, (177263/500000)⟩, ⟨237, true, (4847/31250)⟩, ⟨478, true, (4597/40000)⟩, ⟨347, true, (33963/250000)⟩, ⟨67, true, (55437/500000)⟩, ⟨678, true, (77139/500000)⟩, ⟨568, true, (180531/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 0,2, false⟩, [10, 6, 78, 25, 97, 62, 48], ⟨26, true, (31591/200000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [11, 7, 79, 26, 31, 62, 58], ⟨36, true, (159551/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 3,5, true⟩, [12, 8, 80, 27, 29, 92, 38], ⟨356, false, (293453/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 8,9, true⟩, [13, 9, 81, 28, 68, 80], ⟨689, false, (387397/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 2,3, false⟩, [69, 46, 26, 82, 35, 98, 64], ⟨236, true, (16347/125000)⟩⟩, ⟨.polynomial 123, [4, 101, 59], ⟨24, true, (425769/1000000)⟩⟩, ⟨.polynomial 68, [5, 11, 18], ⟨27, true, (384559/1000000)⟩⟩, ⟨.polynomial 124, [5, 103, 31], ⟨34, true, (112809/250000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (112809/250000)⟩, ⟨27, true, (384559/1000000)⟩, ⟨24, true, (425769/1000000)⟩, ⟨236, true, (16347/125000)⟩, ⟨689, false, (387397/1000000)⟩, ⟨356, false, (293453/1000000)⟩, ⟨36, true, (159551/1000000)⟩, ⟨26, true, (31591/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 69, [6, 63, 61], ⟨35, true, (519001/1000000)⟩⟩, ⟨.polynomial 70, [7, 14, 32], ⟨37, true, (412901/1000000)⟩⟩, ⟨.polynomial 125, [59, 25, 98], ⟨45, true, (981/2500)⟩⟩, ⟨.polynomial 72, [60, 24, 95], ⟨49, true, (428211/1000000)⟩⟩, ⟨.polynomial 126, [67, 57, 19], ⟨58, true, (174401/250000)⟩⟩, ⟨.polynomial 73, [8, 105, 102], ⟨239, true, (39597/125000)⟩⟩, ⟨.polynomial 74, [107, 61, 34], ⟨125, true, (229373/500000)⟩⟩, ⟨.polynomial 76, [19, 105, 103], ⟨345, true, (80463/250000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (80463/250000)⟩, ⟨125, true, (229373/500000)⟩, ⟨239, true, (39597/125000)⟩, ⟨58, true, (174401/250000)⟩, ⟨49, true, (428211/1000000)⟩, ⟨45, true, (981/2500)⟩, ⟨37, true, (412901/1000000)⟩, ⟨35, true, (519001/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 127, [40, 62, 66], ⟨134, true, (45549/100000)⟩⟩, ⟨.polynomial 77, [21, 69, 101], ⟨349, true, (206981/500000)⟩⟩, ⟨.polynomial 78, [71, 64, 38], ⟨135, true, (51311/100000)⟩⟩, ⟨.polynomial 80, [65, 108, 41], ⟨139, true, (394103/1000000)⟩⟩, ⟨.polynomial 128, [108, 106, 31], ⟨145, true, (94983/250000)⟩⟩, ⟨.polynomial 81, [109, 106, 29], ⟨456, true, (29289/100000)⟩⟩, ⟨.polynomial 82, [72, 22, 100], ⟨148, true, (210899/500000)⟩⟩, ⟨.polynomial 83, [109, 107, 32], ⟨149, true, (381007/1000000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (381007/1000000)⟩, ⟨148, true, (210899/500000)⟩, ⟨456, true, (29289/100000)⟩, ⟨145, true, (94983/250000)⟩, ⟨139, true, (394103/1000000)⟩, ⟨135, true, (51311/100000)⟩, ⟨349, true, (206981/500000)⟩, ⟨134, true, (45549/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨149, true, (381007/1000000)⟩, ⟨148, true, (210899/500000)⟩, ⟨456, true, (29289/100000)⟩, ⟨145, true, (94983/250000)⟩, ⟨139, true, (394103/1000000)⟩, ⟨135, true, (51311/100000)⟩, ⟨349, true, (206981/500000)⟩, ⟨134, true, (45549/100000)⟩, ⟨345, true, (80463/250000)⟩, ⟨125, true, (229373/500000)⟩, ⟨239, true, (39597/125000)⟩, ⟨58, true, (174401/250000)⟩, ⟨49, true, (428211/1000000)⟩, ⟨45, true, (981/2500)⟩, ⟨37, true, (412901/1000000)⟩, ⟨35, true, (519001/1000000)⟩, ⟨34, true, (112809/250000)⟩, ⟨27, true, (384559/1000000)⟩, ⟨24, true, (425769/1000000)⟩, ⟨236, true, (16347/125000)⟩, ⟨689, false, (387397/1000000)⟩, ⟨356, false, (293453/1000000)⟩, ⟨36, true, (159551/1000000)⟩, ⟨26, true, (31591/200000)⟩, ⟨56, false, (177263/500000)⟩, ⟨237, true, (4847/31250)⟩, ⟨478, true, (4597/40000)⟩, ⟨67, true, (55437/500000)⟩, ⟨678, true, (77139/500000)⟩, ⟨568, true, (180531/500000)⟩, ⟨567, true, (10689/100000)⟩, ⟨79, true, (11509/50000)⟩, ⟨78, false, (571347/1000000)⟩, ⟨679, true, (147857/1000000)⟩, ⟨17, true, (114011/1000000)⟩, ⟨16, true, (48377/500000)⟩, ⟨156, true, (234999/1000000)⟩, ⟨268, false, (28917/62500)⟩, ⟨169, true, (36707/200000)⟩, ⟨367, true, (35619/250000)⟩, ⟨167, true, (529/4000)⟩, ⟨345, false, (249513/500000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨145, false, (71319/125000)⟩, ⟨134, false, (626943/1000000)⟩, ⟨13, true, (110719/1000000)⟩, ⟨368, true, (181197/1000000)⟩, ⟨358, true, (37087/100000)⟩, ⟨259, true, (20623/62500)⟩, ⟨124, true, (222399/500000)⟩, ⟨89, true, (131233/250000)⟩, ⟨235, true, (101699/500000)⟩, ⟨234, true, (7763/62500)⟩, ⟨28, true, (93687/500000)⟩, ⟨138, true, (18881/125000)⟩, ⟨15, true, (110719/1000000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨29, false, (143385683/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 37, 38, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 60, 63, 64, 65, 67, 68, 72, 80, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 84, [77, 76, 33], ⟨469, true, (333857/1000000)⟩⟩, ⟨.polynomial 85, [27, 77, 70], ⟨489, true, (12037/40000)⟩⟩, ⟨.polynomial 86, [42, 72, 30], ⟨178, true, (47441/125000)⟩⟩, ⟨.polynomial 129, [21, 90, 92, 15, 69], ⟨14, true, (69513/500000)⟩⟩, ⟨.polynomial 88, [56, 5, 53, 87, 48], ⟨248, true, (74773/500000)⟩⟩, ⟨.polynomial 10, [12, 81, 11, 83, 64], ⟨347, true, (17629/125000)⟩⟩, ⟨.polynomial 90, [70, 48, 61, 53, 81], ⟨35, false, (804749/1000000)⟩⟩, ⟨.polynomial 11, [22, 80, 18, 89, 67], ⟨57, true, (98721/500000)⟩⟩]
def state31 : List Endpoint := [⟨57, true, (98721/500000)⟩, ⟨35, false, (804749/1000000)⟩, ⟨347, true, (17629/125000)⟩, ⟨248, true, (74773/500000)⟩, ⟨14, true, (69513/500000)⟩, ⟨178, true, (47441/125000)⟩, ⟨489, true, (12037/40000)⟩, ⟨469, true, (333857/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [63, 79, 19, 82, 66], ⟨59, true, (57069/500000)⟩⟩, ⟨.polynomial 130, [60, 84, 18, 56, 51], ⟨258, true, (455079/1000000)⟩⟩, ⟨.polynomial 131, [61, 81, 58, 57, 72], ⟨359, true, (213491/1000000)⟩⟩, ⟨.polynomial 14, [16, 84, 93, 86, 71], ⟨157, true, (195901/1000000)⟩⟩, ⟨.polynomial 91, [57, 87, 67, 66, 54], ⟨18, true, (136779/1000000)⟩⟩, ⟨.polynomial 17, [0, 87, 100, 88, 70], ⟨15, true, (55987/500000)⟩⟩, ⟨.polynomial 92, [56, 71, 68, 88, 89], ⟨139, false, (329929/500000)⟩⟩, ⟨.polynomial 93, [103, 51, 50, 17, 39], ⟨146, true, (70789/500000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (70789/500000)⟩, ⟨139, false, (329929/500000)⟩, ⟨15, true, (55987/500000)⟩, ⟨18, true, (136779/1000000)⟩, ⟨157, true, (195901/1000000)⟩, ⟨359, true, (213491/1000000)⟩, ⟨258, true, (455079/1000000)⟩, ⟨59, true, (57069/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 95, [35, 45, 101, 62, 37], ⟨268, true, (218329/1000000)⟩⟩, ⟨.polynomial 95, [54, 38, 102, 63, 46], ⟨236, false, (65873/200000)⟩⟩, ⟨.polynomial 18, [71, 65, 29, 104, 80], ⟨38, true, (3203/20000)⟩⟩, ⟨.polynomial 97, [0, 94, 6, 66, 83], ⟨138, true, (4617/25000)⟩⟩, ⟨.polynomial 132, [1, 91, 70, 67, 84], ⟨389, true, (273091/1000000)⟩⟩, ⟨.polynomial 98, [30, 2, 96, 111, 11, 66, 14], ⟨128, true, (46821/200000)⟩⟩, ⟨.polynomial 133, [73, 110, 107, 38, 41, 35, 90], ⟨356, true, (32521/200000)⟩⟩, ⟨.polynomial 23, [108, 35, 107, 36, 71, 111, 91], ⟨569, true, (77539/500000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (77539/500000)⟩, ⟨356, true, (32521/200000)⟩, ⟨128, true, (46821/200000)⟩, ⟨389, true, (273091/1000000)⟩, ⟨138, true, (4617/25000)⟩, ⟨38, true, (3203/20000)⟩, ⟨236, false, (65873/200000)⟩, ⟨268, true, (218329/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 99, [32, 59, 27, 46, 29, 112, 68], ⟨56, true, (222473/1000000)⟩⟩, ⟨.polynomial 100, [25, 47, 29, 113, 31, 60, 69], ⟨69, true, (54827/250000)⟩⟩, ⟨.polynomial 101, [96, 43, 9, 60, 4, 53, 58], ⟨126, true, (18949/125000)⟩⟩, ⟨.polynomial 102, [97, 41, 73, 61, 7, 54, 59], ⟨136, true, (27841/200000)⟩⟩, ⟨.polynomial 103, [98, 20, 57, 62, 103, 55, 60], ⟨156, true, (238863/1000000)⟩⟩, ⟨.polynomial 105, [37, 2, 32, 48, 36, 114, 71], ⟨246, true, (205889/1000000)⟩⟩, ⟨.polynomial 134, [14, 77, 100, 38, 31, 7, 72], ⟨468, true, (13799/62500)⟩⟩, ⟨.polynomial 27, [109, 20, 107, 36, 31, 113, 72], ⟨179, true, (206417/1000000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (206417/1000000)⟩, ⟨468, true, (13799/62500)⟩, ⟨246, true, (205889/1000000)⟩, ⟨156, true, (238863/1000000)⟩, ⟨136, true, (27841/200000)⟩, ⟨126, true, (18949/125000)⟩, ⟨69, true, (54827/250000)⟩, ⟨56, true, (222473/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨179, true, (206417/1000000)⟩, ⟨468, true, (13799/62500)⟩, ⟨246, true, (205889/1000000)⟩, ⟨156, true, (238863/1000000)⟩, ⟨136, true, (27841/200000)⟩, ⟨69, true, (54827/250000)⟩, ⟨56, true, (222473/1000000)⟩, ⟨569, true, (77539/500000)⟩, ⟨356, true, (32521/200000)⟩, ⟨389, true, (273091/1000000)⟩, ⟨138, true, (4617/25000)⟩, ⟨38, true, (3203/20000)⟩, ⟨236, false, (65873/200000)⟩, ⟨139, false, (329929/500000)⟩, ⟨15, true, (55987/500000)⟩, ⟨18, true, (136779/1000000)⟩, ⟨157, true, (195901/1000000)⟩, ⟨59, true, (57069/500000)⟩, ⟨57, true, (98721/500000)⟩, ⟨347, true, (17629/125000)⟩, ⟨248, true, (74773/500000)⟩, ⟨14, true, (69513/500000)⟩, ⟨178, true, (47441/125000)⟩, ⟨489, true, (12037/40000)⟩, ⟨469, true, (333857/1000000)⟩, ⟨149, true, (381007/1000000)⟩, ⟨148, true, (210899/500000)⟩, ⟨456, true, (29289/100000)⟩, ⟨145, true, (94983/250000)⟩, ⟨134, true, (45549/100000)⟩, ⟨239, true, (39597/125000)⟩, ⟨37, true, (412901/1000000)⟩, ⟨35, true, (519001/1000000)⟩, ⟨689, false, (387397/1000000)⟩, ⟨356, false, (293453/1000000)⟩, ⟨36, true, (159551/1000000)⟩, ⟨26, true, (31591/200000)⟩, ⟨237, true, (4847/31250)⟩, ⟨67, true, (55437/500000)⟩, ⟨568, true, (180531/500000)⟩, ⟨567, true, (10689/100000)⟩, ⟨79, true, (11509/50000)⟩, ⟨78, false, (571347/1000000)⟩, ⟨17, true, (114011/1000000)⟩, ⟨16, true, (48377/500000)⟩, ⟨169, true, (36707/200000)⟩, ⟨367, true, (35619/250000)⟩, ⟨167, true, (529/4000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨145, false, (71319/125000)⟩, ⟨134, false, (626943/1000000)⟩, ⟨13, true, (110719/1000000)⟩, ⟨368, true, (181197/1000000)⟩, ⟨358, true, (37087/100000)⟩, ⟨124, true, (222399/500000)⟩, ⟨235, true, (101699/500000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 42, 46, 47, 52, 53, 54, 55, 57, 59, 61, 62, 63, 64, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 83, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 135, [47, 53, 22, 8, 68, 79, 48], ⟨678, true, (34913/200000)⟩⟩, ⟨.polynomial 107, [27, 79, 24, 5, 26, 53, 58], ⟨346, true, (43523/200000)⟩⟩, ⟨.polynomial 109, [57, 28, 55, 56, 85, 30, 52], ⟨258, true, (456323/1000000)⟩⟩, ⟨.polynomial 30, [82, 29, 74, 32, 56, 78, 52], ⟨378, true, (203449/1000000)⟩⟩, ⟨.polynomial 32, [18, 5, 76, 89, 19, 31, 67], ⟨146, true, (36887/250000)⟩⟩, ⟨.polynomial 136, [37, 80, 19, 24, 56, 82, 53], ⟨47, true, (1087/10000)⟩⟩, ⟨.polynomial 110, [93, 45, 89, 12, 17, 88, 40], ⟨28, true, (47137/200000)⟩⟩, ⟨.polynomial 137, [90, 14, 16, 89, 37, 46, 67], ⟨356, true, (175923/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (175923/1000000)⟩, ⟨28, true, (47137/200000)⟩, ⟨47, true, (1087/10000)⟩, ⟨146, true, (36887/250000)⟩, ⟨378, true, (203449/1000000)⟩, ⟨258, true, (456323/1000000)⟩, ⟨346, true, (43523/200000)⟩, ⟨678, true, (34913/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 138, [58, 71, 29, 61, 59, 84, 80], ⟨34, false, (43917/62500)⟩⟩, ⟨.polynomial 35, [41, 77, 62, 53, 20, 12, 72], ⟨136, true, (34913/250000)⟩⟩, ⟨.polynomial 112, [42, 78, 24, 62, 61, 49, 58], ⟨68, true, (19833/125000)⟩⟩, ⟨.polynomial 113, [91, 92, 31, 89, 94, 35, 44], ⟨234, true, (138373/1000000)⟩⟩, ⟨.polynomial 114, [65, 93, 9, 90, 95, 19, 45], ⟨235, true, (235807/1000000)⟩⟩, ⟨.polynomial 115, [85, 91, 23, 20, 66, 58, 61], ⟨689, true, (23573/100000)⟩⟩, ⟨.polynomial 139, [50, 20, 96], ⟨25, true, (118357/250000)⟩⟩, ⟨.polynomial 116, [50, 100, 13], ⟨34, true, (235083/500000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (235083/500000)⟩, ⟨25, true, (118357/250000)⟩, ⟨689, true, (23573/100000)⟩, ⟨235, true, (235807/1000000)⟩, ⟨234, true, (138373/1000000)⟩, ⟨68, true, (19833/125000)⟩, ⟨136, true, (34913/250000)⟩, ⟨34, false, (43917/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 117, [51, 22, 8], ⟨35, true, (557947/1000000)⟩⟩, ⟨.polynomial 41, [52, 22, 95], ⟨39, true, (471859/1000000)⟩⟩, ⟨.polynomial 140, [12, 59, 91], ⟨49, true, (10797/25000)⟩⟩, ⟨.polynomial 141, [25, 8, 58], ⟨58, true, (742199/1000000)⟩⟩, ⟨.polynomial 141, [26, 83, 9], ⟨568, false, (247679/500000)⟩⟩, ⟨.polynomial 118, [59, 10, 20], ⟨78, true, (444103/1000000)⟩⟩, ⟨.polynomial 45, [11, 27, 8], ⟨89, true, (306851/500000)⟩⟩, ⟨.polynomial 142, [35, 105, 57], ⟨235, false, (264909/500000)⟩⟩]
def state37 : List Endpoint := [⟨235, false, (264909/500000)⟩, ⟨89, true, (306851/500000)⟩, ⟨78, true, (444103/1000000)⟩, ⟨568, false, (247679/500000)⟩, ⟨58, true, (742199/1000000)⟩, ⟨49, true, (10797/25000)⟩, ⟨39, true, (471859/1000000)⟩, ⟨35, true, (557947/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨235, false, (264909/500000)⟩, ⟨89, true, (306851/500000)⟩, ⟨78, true, (444103/1000000)⟩, ⟨568, false, (247679/500000)⟩, ⟨58, true, (742199/1000000)⟩, ⟨49, true, (10797/25000)⟩, ⟨39, true, (471859/1000000)⟩, ⟨35, true, (557947/1000000)⟩, ⟨34, true, (235083/500000)⟩, ⟨25, true, (118357/250000)⟩, ⟨689, true, (23573/100000)⟩, ⟨235, true, (235807/1000000)⟩, ⟨234, true, (138373/1000000)⟩, ⟨68, true, (19833/125000)⟩, ⟨136, true, (34913/250000)⟩, ⟨34, false, (43917/62500)⟩, ⟨356, true, (175923/1000000)⟩, ⟨28, true, (47137/200000)⟩, ⟨47, true, (1087/10000)⟩, ⟨146, true, (36887/250000)⟩, ⟨378, true, (203449/1000000)⟩, ⟨346, true, (43523/200000)⟩, ⟨678, true, (34913/200000)⟩, ⟨179, true, (206417/1000000)⟩, ⟨468, true, (13799/62500)⟩, ⟨246, true, (205889/1000000)⟩, ⟨156, true, (238863/1000000)⟩, ⟨56, true, (222473/1000000)⟩, ⟨569, true, (77539/500000)⟩, ⟨138, true, (4617/25000)⟩, ⟨38, true, (3203/20000)⟩, ⟨139, false, (329929/500000)⟩, ⟨15, true, (55987/500000)⟩, ⟨157, true, (195901/1000000)⟩, ⟨59, true, (57069/500000)⟩, ⟨57, true, (98721/500000)⟩, ⟨347, true, (17629/125000)⟩, ⟨14, true, (69513/500000)⟩, ⟨469, true, (333857/1000000)⟩, ⟨239, true, (39597/125000)⟩, ⟨37, true, (412901/1000000)⟩, ⟨36, true, (159551/1000000)⟩, ⟨26, true, (31591/200000)⟩, ⟨237, true, (4847/31250)⟩, ⟨67, true, (55437/500000)⟩, ⟨567, true, (10689/100000)⟩, ⟨78, false, (571347/1000000)⟩, ⟨17, true, (114011/1000000)⟩, ⟨169, true, (36707/200000)⟩, ⟨367, true, (35619/250000)⟩, ⟨167, true, (529/4000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 34, 35, 37, 38, 40, 41, 42, 43, 45, 48, 54, 55, 59, 60, 61, 62, 64, 66, 67, 69, 70, 71, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [75, 74, 28], ⟨259, true, (170539/500000)⟩⟩, ⟨.polynomial 50, [37, 74, 72], ⟨345, true, (40879/125000)⟩⟩, ⟨.polynomial 120, [23, 16, 21], ⟨134, true, (100963/200000)⟩⟩, ⟨.polynomial 121, [19, 17, 29], ⟨135, true, (277219/500000)⟩⟩, ⟨.polynomial 52, [77, 24, 70], ⟨358, true, (389449/1000000)⟩⟩, ⟨.polynomial 143, [19, 54, 55], ⟨137, true, (207189/500000)⟩⟩, ⟨.polynomial 54, [77, 76, 39], ⟨145, true, (381901/1000000)⟩⟩, ⟨.polynomial 55, [26, 31, 70], ⟨148, true, (115333/250000)⟩⟩]
def state38 : List Endpoint := [⟨148, true, (115333/250000)⟩, ⟨145, true, (381901/1000000)⟩, ⟨137, true, (207189/500000)⟩, ⟨358, true, (389449/1000000)⟩, ⟨135, true, (277219/500000)⟩, ⟨134, true, (100963/200000)⟩, ⟨345, true, (40879/125000)⟩, ⟨259, true, (170539/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [78, 76, 31], ⟨149, true, (392417/1000000)⟩⟩, ⟨.polynomial 144, [54, 75, 31], ⟨568, true, (74891/200000)⟩⟩, ⟨.polynomial 58, [60, 73, 32], ⟨178, true, (79963/200000)⟩⟩, ⟨.polynomial 59, [74, 59, 21], ⟨189, true, (102453/200000)⟩⟩, ⟨.polynomial 61, [7, 15], ⟨368, true, (200869/1000000)⟩⟩, ⟨.polynomial 63, [25], ⟨123, true, (138373/1000000)⟩⟩, ⟨.polynomial 64, [46], ⟨13, true, (55987/500000)⟩⟩, ⟨.polynomial 65, [8], ⟨134, false, (618099/1000000)⟩⟩]
def state39 : List Endpoint := [⟨134, false, (618099/1000000)⟩, ⟨13, true, (55987/500000)⟩, ⟨123, true, (138373/1000000)⟩, ⟨368, true, (200869/1000000)⟩, ⟨189, true, (102453/200000)⟩, ⟨178, true, (79963/200000)⟩, ⟨568, true, (74891/200000)⟩, ⟨149, true, (392417/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [13], ⟨145, false, (99037/200000)⟩⟩, ⟨.polynomial 66, [15], ⟨135, false, (84121/125000)⟩⟩, ⟨.polynomial 66, [14], ⟨345, false, (222781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [79, 94, 46, 61, 27, 31, 17], ⟨346, true, (5657/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [80, 95, 47, 62, 60, 63, 93], ⟨367, true, (7807/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [36, 1, 99, 62, 68, 15, 91], ⟨167, true, (142301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [81, 46, 35, 100, 99, 13, 10], ⟨169, true, (207873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [81, 89, 25, 58, 32, 79], ⟨257, false, (274647/1000000)⟩⟩]
def state40 : List Endpoint := [⟨257, false, (274647/1000000)⟩, ⟨169, true, (207873/1000000)⟩, ⟨167, true, (142301/1000000)⟩, ⟨367, true, (7807/50000)⟩, ⟨346, true, (5657/25000)⟩, ⟨345, false, (222781/500000)⟩, ⟨135, false, (84121/125000)⟩, ⟨145, false, (99037/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [82, 90, 26, 59, 54, 19], ⟨378, true, (214319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [71, 47, 38, 69, 57, 58, 92], ⟨156, true, (248227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [83, 64, 100, 51, 105, 63, 103], ⟨16, true, (97883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [8, 98, 100, 63, 12, 64, 59], ⟨17, true, (5881/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [9, 99, 101, 64, 34, 33, 62], ⟨79, true, (63781/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 100, 102, 65, 13, 11], ⟨137, false, (521051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 101, 103, 66, 102, 68, 58], ⟨679, true, (81461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 50, 45, 11, 15], ⟨346, false, (330899/1000000)⟩⟩]
def state41 : List Endpoint := [⟨346, false, (330899/1000000)⟩, ⟨679, true, (81461/500000)⟩, ⟨137, false, (521051/1000000)⟩, ⟨79, true, (63781/250000)⟩, ⟨17, true, (5881/50000)⟩, ⟨16, true, (97883/1000000)⟩, ⟨156, true, (248227/1000000)⟩, ⟨378, true, (214319/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨346, false, (330899/1000000)⟩, ⟨679, true, (81461/500000)⟩, ⟨137, false, (521051/1000000)⟩, ⟨79, true, (63781/250000)⟩, ⟨17, true, (5881/50000)⟩, ⟨16, true, (97883/1000000)⟩, ⟨156, true, (248227/1000000)⟩, ⟨378, true, (214319/1000000)⟩, ⟨257, false, (274647/1000000)⟩, ⟨169, true, (207873/1000000)⟩, ⟨167, true, (142301/1000000)⟩, ⟨367, true, (7807/50000)⟩, ⟨346, true, (5657/25000)⟩, ⟨135, false, (84121/125000)⟩, ⟨145, false, (99037/200000)⟩, ⟨134, false, (618099/1000000)⟩, ⟨13, true, (55987/500000)⟩, ⟨123, true, (138373/1000000)⟩, ⟨368, true, (200869/1000000)⟩, ⟨178, true, (79963/200000)⟩, ⟨568, true, (74891/200000)⟩, ⟨148, true, (115333/250000)⟩, ⟨358, true, (389449/1000000)⟩, ⟨135, true, (277219/500000)⟩, ⟨134, true, (100963/200000)⟩, ⟨345, true, (40879/125000)⟩, ⟨259, true, (170539/500000)⟩, ⟨235, false, (264909/500000)⟩, ⟨89, true, (306851/500000)⟩, ⟨568, false, (247679/500000)⟩, ⟨58, true, (742199/1000000)⟩, ⟨35, true, (557947/1000000)⟩, ⟨689, true, (23573/100000)⟩, ⟨235, true, (235807/1000000)⟩, ⟨68, true, (19833/125000)⟩, ⟨136, true, (34913/250000)⟩, ⟨356, true, (175923/1000000)⟩, ⟨28, true, (47137/200000)⟩, ⟨47, true, (1087/10000)⟩, ⟨146, true, (36887/250000)⟩, ⟨56, true, (222473/1000000)⟩, ⟨138, true, (4617/25000)⟩, ⟨38, true, (3203/20000)⟩, ⟨139, false, (329929/500000)⟩, ⟨15, true, (55987/500000)⟩, ⟨239, true, (39597/125000)⟩, ⟨37, true, (412901/1000000)⟩, ⟨378, false, (48381/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨58, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 42, 43, 45, 46, 48, 49, 50, 51, 59, 61, 62, 63, 64, 71, 72, 83, 84, 85, 86, 87, 88, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [50, 59, 7, 66, 31, 30], ⟨57, true, (211/1000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [51, 60, 8, 67, 43, 54], ⟨78, false, (566011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [52, 61, 9, 68, 25, 62], ⟨157, true, (202609/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,8, true⟩, [53, 62, 10, 69, 44, 52], ⟨178, false, (536741/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,1, false⟩, [6, 14, 15, 39, 6], ⟨136, false, (22261/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, true⟩, [7, 15, 16, 40, 46, 1], ⟨168, false, (178877/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 7,8, true⟩, [8, 16, 17, 41, 13, 25], ⟨678, true, (178341/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [50, 16, 72, 42, 73, 4, 65], ⟨567, true, (3389/31250)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (3389/31250)⟩, ⟨678, true, (178341/1000000)⟩, ⟨168, false, (178877/1000000)⟩, ⟨136, false, (22261/100000)⟩, ⟨178, false, (536741/1000000)⟩, ⟨157, true, (202609/1000000)⟩, ⟨78, false, (566011/1000000)⟩, ⟨57, true, (211/1000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 5, 71, 72, 78, 48, 13], ⟨67, true, (118233/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [23, 6, 72, 73, 34, 33], ⟨347, true, (39057/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [59, 66, 30, 16, 54, 63], ⟨56, false, (10569/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,8, true⟩, [40, 4, 70, 3, 60, 5], ⟨178, false, (531417/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [0, 5, 68, 22, 28, 58, 54], ⟨36, true, (177537/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 3,5, true⟩, [1, 6, 69, 23, 26, 79, 35], ⟨356, false, (254431/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 8,9, true⟩, [2, 7, 70, 24, 62, 69], ⟨689, false, (368207/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 2,3, false⟩, [63, 47, 24, 71, 32, 84, 60], ⟨236, true, (69331/500000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (69331/500000)⟩, ⟨689, false, (368207/1000000)⟩, ⟨356, false, (254431/1000000)⟩, ⟨36, true, (177537/1000000)⟩, ⟨178, false, (531417/1000000)⟩, ⟨56, false, (10569/31250)⟩, ⟨347, true, (39057/250000)⟩, ⟨67, true, (118233/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 124, [3, 86, 28], ⟨34, true, (496817/1000000)⟩⟩, ⟨.polynomial 69, [4, 57, 53], ⟨35, true, (575933/1000000)⟩⟩, ⟨.polynomial 70, [5, 9, 29], ⟨37, true, (45191/100000)⟩⟩, ⟨.polynomial 125, [57, 18, 83], ⟨45, true, (4127/10000)⟩⟩, ⟨.polynomial 72, [58, 23, 81], ⟨49, true, (57103/125000)⟩⟩, ⟨.polynomial 126, [61, 55, 41], ⟨58, true, (94449/125000)⟩⟩, ⟨.polynomial 145, [13, 56, 15], ⟨78, true, (227619/500000)⟩⟩, ⟨.polynomial 73, [7, 90, 88], ⟨239, true, (162331/500000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (162331/500000)⟩, ⟨78, true, (227619/500000)⟩, ⟨58, true, (94449/125000)⟩, ⟨49, true, (57103/125000)⟩, ⟨45, true, (4127/10000)⟩, ⟨37, true, (45191/100000)⟩, ⟨35, true, (575933/1000000)⟩, ⟨34, true, (496817/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 76, [14, 90, 88], ⟨345, true, (85557/250000)⟩⟩, ⟨.polynomial 127, [37, 60, 64], ⟨134, true, (12837/25000)⟩⟩, ⟨.polynomial 78, [62, 61, 32], ⟨135, true, (281901/500000)⟩⟩, ⟨.polynomial 0, [93, 34, 86], ⟨358, true, (400319/1000000)⟩⟩, ⟨.polynomial 128, [92, 91, 25], ⟨145, true, (388609/1000000)⟩⟩, ⟨.polynomial 81, [93, 91, 21], ⟨456, true, (18403/62500)⟩⟩, ⟨.polynomial 84, [92, 91, 31], ⟨469, true, (174461/500000)⟩⟩, ⟨.polynomial 146, [37, 51, 87], ⟨158, true, (357841/500000)⟩⟩]
def state45 : List Endpoint := [⟨158, true, (357841/500000)⟩, ⟨469, true, (174461/500000)⟩, ⟨456, true, (18403/62500)⟩, ⟨145, true, (388609/1000000)⟩, ⟨358, true, (400319/1000000)⟩, ⟨135, true, (281901/500000)⟩, ⟨134, true, (12837/25000)⟩, ⟨345, true, (85557/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨158, true, (357841/500000)⟩, ⟨469, true, (174461/500000)⟩, ⟨456, true, (18403/62500)⟩, ⟨145, true, (388609/1000000)⟩, ⟨358, true, (400319/1000000)⟩, ⟨135, true, (281901/500000)⟩, ⟨134, true, (12837/25000)⟩, ⟨345, true, (85557/250000)⟩, ⟨239, true, (162331/500000)⟩, ⟨78, true, (227619/500000)⟩, ⟨58, true, (94449/125000)⟩, ⟨49, true, (57103/125000)⟩, ⟨45, true, (4127/10000)⟩, ⟨37, true, (45191/100000)⟩, ⟨35, true, (575933/1000000)⟩, ⟨34, true, (496817/1000000)⟩, ⟨236, true, (69331/500000)⟩, ⟨689, false, (368207/1000000)⟩, ⟨356, false, (254431/1000000)⟩, ⟨36, true, (177537/1000000)⟩, ⟨178, false, (531417/1000000)⟩, ⟨56, false, (10569/31250)⟩, ⟨67, true, (118233/1000000)⟩, ⟨567, true, (3389/31250)⟩, ⟨678, true, (178341/1000000)⟩, ⟨136, false, (22261/100000)⟩, ⟨78, false, (566011/1000000)⟩, ⟨346, false, (330899/1000000)⟩, ⟨17, true, (5881/50000)⟩, ⟨16, true, (97883/1000000)⟩, ⟨156, true, (248227/1000000)⟩, ⟨257, false, (274647/1000000)⟩, ⟨367, true, (7807/50000)⟩, ⟨135, false, (84121/125000)⟩, ⟨145, false, (99037/200000)⟩, ⟨134, false, (618099/1000000)⟩, ⟨13, true, (55987/500000)⟩, ⟨123, true, (138373/1000000)⟩, ⟨368, true, (200869/1000000)⟩, ⟨148, true, (115333/250000)⟩, ⟨259, true, (170539/500000)⟩, ⟨235, false, (264909/500000)⟩, ⟨89, true, (306851/500000)⟩, ⟨235, true, (235807/1000000)⟩, ⟨28, true, (47137/200000)⟩, ⟨15, true, (55987/500000)⟩, ⟨378, false, (48381/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨58, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 30, 32, 36, 37, 38, 40, 43, 45, 46, 47, 48, 49, 50, 53, 58, 59, 60, 65, 69, 76, 79, 82, 83, 84, 85, 86, 88, 89, 91, 95, 97, 98, 99, 100, 101, 102] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 147, [23, 54, 24], ⟨568, true, (379789/1000000)⟩⟩, ⟨.polynomial 148, [38, 5, 61, 6, 42], ⟨138, true, (50879/250000)⟩⟩, ⟨.polynomial 14, [7, 56, 59, 2, 49], ⟨157, true, (207647/1000000)⟩⟩, ⟨.polynomial 91, [39, 3, 48, 1, 36], ⟨18, true, (152943/1000000)⟩⟩, ⟨.polynomial 149, [23, 56, 33, 42, 29], ⟨68, true, (162493/1000000)⟩⟩, ⟨.polynomial 93, [66, 35, 34, 7, 26], ⟨146, true, (6139/40000)⟩⟩, ⟨.polynomial 94, [67, 5, 1, 8, 27], ⟨468, true, (122951/500000)⟩⟩, ⟨.polynomial 150, [34, 24, 63, 0, 8], ⟨368, false, (283647/1000000)⟩⟩]
def state46 : List Endpoint := [⟨368, false, (283647/1000000)⟩, ⟨468, true, (122951/500000)⟩, ⟨146, true, (6139/40000)⟩, ⟨68, true, (162493/1000000)⟩, ⟨18, true, (152943/1000000)⟩, ⟨157, true, (207647/1000000)⟩, ⟨138, true, (50879/250000)⟩, ⟨568, true, (379789/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 151, [21, 62, 17, 65, 54], ⟨57, true, (217969/1000000)⟩⟩, ⟨.polynomial 18, [53, 13, 19, 69, 58], ⟨38, true, (49051/250000)⟩⟩, ⟨.polynomial 97, [0, 10, 6, 14, 60], ⟨138, true, (230059/1000000)⟩⟩, ⟨.polynomial 132, [1, 64, 53, 15, 61], ⟨389, true, (342749/1000000)⟩⟩, ⟨.polynomial 133, [55, 73, 71, 27, 28, 24, 63], ⟨356, true, (2271/12500)⟩⟩, ⟨.polynomial 23, [72, 24, 71, 25, 53, 74, 64], ⟨569, true, (5099/31250)⟩⟩, ⟨.polynomial 99, [21, 43, 17, 33, 19, 75, 49], ⟨56, true, (125323/500000)⟩⟩, ⟨.polynomial 103, [67, 6, 14, 43, 15, 37, 41], ⟨156, true, (264233/1000000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (264233/1000000)⟩, ⟨56, true, (125323/500000)⟩, ⟨569, true, (5099/31250)⟩, ⟨356, true, (2271/12500)⟩, ⟨389, true, (342749/1000000)⟩, ⟨138, true, (230059/1000000)⟩, ⟨38, true, (49051/250000)⟩, ⟨57, true, (217969/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨156, true, (264233/1000000)⟩, ⟨56, true, (125323/500000)⟩, ⟨569, true, (5099/31250)⟩, ⟨356, true, (2271/12500)⟩, ⟨389, true, (342749/1000000)⟩, ⟨138, true, (230059/1000000)⟩, ⟨57, true, (217969/1000000)⟩, ⟨368, false, (283647/1000000)⟩, ⟨146, true, (6139/40000)⟩, ⟨18, true, (152943/1000000)⟩, ⟨157, true, (207647/1000000)⟩, ⟨568, true, (379789/1000000)⟩, ⟨358, true, (400319/1000000)⟩, ⟨134, true, (12837/25000)⟩, ⟨239, true, (162331/500000)⟩, ⟨37, true, (45191/100000)⟩, ⟨35, true, (575933/1000000)⟩, ⟨356, false, (254431/1000000)⟩, ⟨178, false, (531417/1000000)⟩, ⟨67, true, (118233/1000000)⟩, ⟨16, true, (97883/1000000)⟩, ⟨257, false, (274647/1000000)⟩, ⟨367, true, (7807/50000)⟩, ⟨135, false, (84121/125000)⟩, ⟨145, false, (99037/200000)⟩, ⟨134, false, (618099/1000000)⟩, ⟨123, true, (138373/1000000)⟩, ⟨368, true, (200869/1000000)⟩, ⟨148, true, (115333/250000)⟩, ⟨289, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 15, 20, 22, 24, 29, 30, 34, 36, 38, 45, 47, 48, 49, 50, 51, 53, 54, 55, 64, 66, 68, 70, 71, 73, 75, 76] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 152, [20, 12, 31, 16, 9, 3, 23], ⟨68, true, (89553/500000)⟩⟩, ⟨.polynomial 30, [35, 29, 33, 14, 13, 34, 25], ⟨378, true, (258261/1000000)⟩⟩, ⟨.polynomial 153, [24, 30, 0, 10, 29, 35, 27], ⟨678, true, (26361/125000)⟩⟩, ⟨.polynomial 154, [29, 14, 8, 38, 39, 3, 20], ⟨128, true, (387223/1000000)⟩⟩, ⟨.polynomial 137, [40, 6, 8, 39, 18, 15, 33], ⟨356, true, (194357/1000000)⟩⟩, ⟨.polynomial 155, [31, 37, 1, 39, 41, 15, 26], ⟨138, true, (7759/31250)⟩⟩, ⟨.polynomial 156, [28, 15, 25, 0, 21, 37, 24], ⟨36, true, (2801/15625)⟩⟩, ⟨.polynomial 117, [0, 8, 2], ⟨35, true, (624267/1000000)⟩⟩]
def state48 : List Endpoint := [⟨35, true, (624267/1000000)⟩, ⟨36, true, (2801/15625)⟩, ⟨138, true, (7759/31250)⟩, ⟨356, true, (194357/1000000)⟩, ⟨128, true, (387223/1000000)⟩, ⟨678, true, (26361/125000)⟩, ⟨378, true, (258261/1000000)⟩, ⟨68, true, (89553/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨35, true, (624267/1000000)⟩, ⟨678, true, (26361/125000)⟩, ⟨68, true, (89553/500000)⟩, ⟨56, true, (125323/500000)⟩, ⟨57, true, (217969/1000000)⟩, ⟨368, false, (283647/1000000)⟩, ⟨67, true, (118233/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 5, 7, 9, 14, 15, 27, 38, 40, 42] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 141, [3, 7, 2], ⟨568, false, (446743/1000000)⟩⟩, ⟨.polynomial 118, [7, 3, 2], ⟨78, true, (508227/1000000)⟩⟩, ⟨.polynomial 61, [7, 1], ⟨358, false, (100709/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, false⟩, [10, 11, 1, 7, 3, 0], ⟨357, false, (1436/15625)⟩⟩]
def state49 : List Endpoint := [⟨357, false, (1436/15625)⟩, ⟨358, false, (100709/200000)⟩, ⟨78, true, (508227/1000000)⟩, ⟨568, false, (446743/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR hHPR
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  exact false_of_endpoints (index := areaIndex (3,5,7))
    (l := 13) (u := 0) (low := (93/1000)) (high := (1436/15625))
    hstate49 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRpmmppmmmp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmmpm
