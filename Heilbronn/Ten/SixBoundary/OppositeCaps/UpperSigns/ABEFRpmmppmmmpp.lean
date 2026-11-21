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

/-! The scalar contradiction of the AB/EF route Rpmmppmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmmpp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true, Bracket.fact (1,6,8) true] ++ base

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14026145579/25000000000)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨125, false, (26438663729/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨37, false, (45977897941/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (53333/125000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (53369/125000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,9) false (71667/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((71667/125000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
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
    cap_seed hs (2,1,8) false (52597250363/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52597250363/63001000000))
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
    cap_seed hs (2,5,1) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26438663729/31500500000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52615224473/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52615224473/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (45977897941/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((45977897941/63001000000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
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
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 5 1 8
def clause : Clause := [[(-1,[15, 468]), (-1,[158, 46]), (-1,[18, 456]), (1,[58, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [[(1,[135, 689]), (-1,[159, 368]), (-1,[139, 568]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C85

namespace C86
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C85.terms (by simpa [C85.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C86.terms (by simpa [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.1
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [99, 83, 97, 90, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [90, 80, 87, 85, 20], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 2, [91, 78, 90, 85, 23], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [86, 81, 85, 82, 21], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [102, 65, 100, 72, 20], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [78, 73, 77, 74, 14], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [77, 65, 74, 73, 18], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [80, 58, 79, 59, 11], ⟨235, true, (125347/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (125347/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨14, true, (29603/250000)⟩, ⟨28, true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 50, 94, 53, 30], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 9, [3, 50, 77, 66, 26], ⟨349, true, (73633/250000)⟩⟩, ⟨.polynomial 10, [80, 46, 78, 50, 12], ⟨247, true, (181781/1000000)⟩⟩, ⟨.polynomial 11, [67, 47, 1, 51, 13], ⟨347, true, (14623/125000)⟩⟩, ⟨.polynomial 12, [105, 45, 95, 65, 18], ⟨57, true, (181919/1000000)⟩⟩, ⟨.polynomial 13, [9, 55, 96, 58, 35], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 14, [6, 55, 78, 71, 31], ⟨359, true, (129707/1000000)⟩⟩, ⟨.polynomial 15, [69, 48, 68, 1, 21], ⟨157, true, (117089/1000000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (117089/1000000)⟩, ⟨359, true, (129707/1000000)⟩, ⟨158, true, (73633/250000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨347, true, (14623/125000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨349, true, (73633/250000)⟩, ⟨148, true, (32193/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 68, 99, 89, 29], ⟨38, true, (13907/125000)⟩⟩, ⟨.polynomial 17, [12, 56, 95, 85, 37], ⟨129, true, (111251/1000000)⟩⟩, ⟨.polynomial 18, [85, 103, 77, 107, 82, 106, 46], ⟨569, true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [58, 114, 1, 107, 87, 100, 35], ⟨69, true, (115043/1000000)⟩⟩, ⟨.polynomial 20, [58, 3, 66, 106, 10, 96, 38], ⟨346, true, (24067/250000)⟩⟩, ⟨.polynomial 21, [109, 86, 97, 92, 107, 88, 48], ⟨468, true, (112813/1000000)⟩⟩, ⟨.polynomial 22, [74, 117, 105, 97, 5, 89, 47], ⟨268, true, (28761/250000)⟩⟩, ⟨.polynomial 23, [110, 8, 59, 116, 108, 76, 31], ⟨79, true, (135619/1000000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (135619/1000000)⟩, ⟨268, true, (28761/250000)⟩, ⟨468, true, (112813/1000000)⟩, ⟨346, true, (24067/250000)⟩, ⟨69, true, (115043/1000000)⟩, ⟨569, true, (112813/1000000)⟩, ⟨129, true, (111251/1000000)⟩, ⟨38, true, (13907/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [64, 9, 60, 78, 63, 77, 32], ⟨179, true, (135619/1000000)⟩⟩, ⟨.polynomial 25, [66, 99, 89, 13, 93, 78, 42], ⟨379, true, (4793/31250)⟩⟩, ⟨.polynomial 26, [92, 17, 59, 96, 91, 66, 29], ⟨278, true, (16919/125000)⟩⟩, ⟨.polynomial 27, [80, 18, 60, 83, 79, 67, 30], ⟨378, true, (16919/125000)⟩⟩, ⟨.polynomial 28, [24, 6, 14, 116, 107, 72, 47], ⟨146, true, (33337/250000)⟩⟩, ⟨.polynomial 29, [25, 66, 108, 72, 112, 69, 30], ⟨47, true, (119289/1000000)⟩⟩, ⟨.polynomial 30, [24, 62, 98, 83, 102, 73, 37], ⟨257, true, (59647/500000)⟩⟩, ⟨.polynomial 31, [73, 111, 114, 71, 117, 15, 53], ⟨178, true, (76709/500000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (76709/500000)⟩, ⟨257, true, (59647/500000)⟩, ⟨47, true, (119289/1000000)⟩, ⟨146, true, (33337/250000)⟩, ⟨378, true, (16919/125000)⟩, ⟨278, true, (16919/125000)⟩, ⟨379, true, (4793/31250)⟩, ⟨179, true, (135619/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨178, true, (76709/500000)⟩, ⟨257, true, (59647/500000)⟩, ⟨47, true, (119289/1000000)⟩, ⟨146, true, (33337/250000)⟩, ⟨378, true, (16919/125000)⟩, ⟨278, true, (16919/125000)⟩, ⟨379, true, (4793/31250)⟩, ⟨179, true, (135619/1000000)⟩, ⟨79, true, (135619/1000000)⟩, ⟨268, true, (28761/250000)⟩, ⟨468, true, (112813/1000000)⟩, ⟨346, true, (24067/250000)⟩, ⟨69, true, (115043/1000000)⟩, ⟨569, true, (112813/1000000)⟩, ⟨129, true, (111251/1000000)⟩, ⟨38, true, (13907/125000)⟩, ⟨157, true, (117089/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨347, true, (14623/125000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14026145579/25000000000)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨125, false, (26438663729/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨37, false, (45977897941/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 99, 100, 104, 105, 106, 108, 109, 110, 111, 112, 115, 120, 123, 124, 126, 127, 128, 131] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [72, 12, 92, 67, 15, 13, 49], ⟨689, true, (3893/31250)⟩⟩, ⟨.polynomial 33, [96, 94, 12], ⟨34, true, (70567/250000)⟩⟩, ⟨.polynomial 34, [97, 14, 69], ⟨39, true, (301043/1000000)⟩⟩, ⟨.polynomial 35, [5, 20, 69], ⟨45, true, (12319/31250)⟩⟩, ⟨.polynomial 36, [97, 91, 14], ⟨48, true, (298813/1000000)⟩⟩, ⟨.polynomial 37, [7, 13, 65], ⟨49, true, (86977/250000)⟩⟩, ⟨.polynomial 38, [23, 49, 63], ⟨78, false, (75197/125000)⟩⟩, ⟨.polynomial 39, [26, 8, 73], ⟨245, true, (15763/40000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (15763/40000)⟩, ⟨78, false, (75197/125000)⟩, ⟨49, true, (86977/250000)⟩, ⟨48, true, (298813/1000000)⟩, ⟨45, true, (12319/31250)⟩, ⟨39, true, (301043/1000000)⟩, ⟨34, true, (70567/250000)⟩, ⟨689, true, (3893/31250)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [27, 47, 68], ⟨279, false, (300857/500000)⟩⟩, ⟨.polynomial 41, [91, 87, 22], ⟨259, true, (298813/1000000)⟩⟩, ⟨.polynomial 42, [11, 15, 67], ⟨258, true, (173823/500000)⟩⟩, ⟨.polynomial 43, [92, 20, 66], ⟨128, true, (75261/250000)⟩⟩, ⟨.polynomial 44, [30, 85, 78], ⟨345, true, (37873/125000)⟩⟩, ⟨.polynomial 45, [31, 19, 73], ⟨349, true, (2271/6250)⟩⟩, ⟨.polynomial 46, [87, 18, 71], ⟨358, true, (40169/125000)⟩⟩, ⟨.polynomial 47, [81, 78, 31], ⟨145, true, (303089/1000000)⟩⟩]
def state5 : List Endpoint := [⟨145, true, (303089/1000000)⟩, ⟨358, true, (40169/125000)⟩, ⟨349, true, (2271/6250)⟩, ⟨345, true, (37873/125000)⟩, ⟨128, true, (75261/250000)⟩, ⟨258, true, (173823/500000)⟩, ⟨259, true, (298813/1000000)⟩, ⟨279, false, (300857/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [79, 76, 23], ⟨149, true, (321619/1000000)⟩⟩, ⟨.polynomial 49, [33, 74, 17], ⟨158, true, (363507/1000000)⟩⟩, ⟨.polynomial 50, [13, 70], ⟨248, true, (97267/1000000)⟩⟩, ⟨.polynomial 51, [9, 70], ⟨59, true, (97267/1000000)⟩⟩, ⟨.polynomial 52, [7], ⟨135, false, (87127/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [73, 41, 114, 118, 112, 101, 84], ⟨167, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [73, 104, 45, 119, 20, 43, 9], ⟨346, true, (154291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [74, 105, 46, 120, 117, 109, 96], ⟨367, true, (118069/1000000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (118069/1000000)⟩, ⟨346, true, (154291/1000000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨135, false, (87127/125000)⟩, ⟨59, true, (97267/1000000)⟩, ⟨248, true, (97267/1000000)⟩, ⟨158, true, (363507/1000000)⟩, ⟨149, true, (321619/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [74, 1, 117, 119, 46, 98, 8], ⟨156, true, (161251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [75, 2, 118, 120, 114, 93, 8], ⟨169, true, (6947/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [74, 2, 114, 121, 21, 101, 87], ⟨468, true, (126297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [74, 94, 39, 122, 44, 100, 83], ⟨567, true, (102901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [73, 1, 115, 121, 71, 93], ⟨568, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [73, 89, 37, 31, 128, 50, 113], ⟨237, true, (60549/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [23, 84, 117, 118, 47, 122], ⟨56, true, (135411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 30, 43, 118, 130, 116, 115], ⟨236, true, (22547/200000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (22547/200000)⟩, ⟨56, true, (135411/1000000)⟩, ⟨237, true, (60549/500000)⟩, ⟨568, false, (1297/2000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨468, true, (126297/1000000)⟩, ⟨169, true, (6947/50000)⟩, ⟨156, true, (161251/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [73, 98, 33, 51, 117, 107, 17], ⟨378, true, (153159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [73, 36, 114, 53, 23, 97, 92], ⟨569, true, (124311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [73, 94, 111, 53, 74, 68], ⟨127, false, (89759/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [73, 10, 116, 117, 56, 22, 111], ⟨346, true, (161209/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [74, 11, 117, 118, 6, 109, 106], ⟨367, true, (3719/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [75, 12, 118, 119, 122, 22, 106], ⟨368, true, (4341/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [74, 4, 116, 120, 77, 102], ⟨469, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [4, 17, 118, 120, 29, 98, 95], ⟨569, true, (3171/25000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (3171/25000)⟩, ⟨469, false, (1297/2000)⟩, ⟨368, true, (4341/31250)⟩, ⟨367, true, (3719/31250)⟩, ⟨346, true, (161209/1000000)⟩, ⟨127, false, (89759/125000)⟩, ⟨569, true, (124311/1000000)⟩, ⟨378, true, (153159/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, true, (3171/25000)⟩, ⟨469, false, (1297/2000)⟩, ⟨368, true, (4341/31250)⟩, ⟨367, true, (3719/31250)⟩, ⟨346, true, (161209/1000000)⟩, ⟨378, true, (153159/1000000)⟩, ⟨236, true, (22547/200000)⟩, ⟨56, true, (135411/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨468, true, (126297/1000000)⟩, ⟨169, true, (6947/50000)⟩, ⟨156, true, (161251/1000000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨135, false, (87127/125000)⟩, ⟨59, true, (97267/1000000)⟩, ⟨248, true, (97267/1000000)⟩, ⟨158, true, (363507/1000000)⟩, ⟨149, true, (321619/1000000)⟩, ⟨358, true, (40169/125000)⟩, ⟨349, true, (2271/6250)⟩, ⟨128, true, (75261/250000)⟩, ⟨258, true, (173823/500000)⟩, ⟨279, false, (300857/500000)⟩, ⟨245, true, (15763/40000)⟩, ⟨49, true, (86977/250000)⟩, ⟨45, true, (12319/31250)⟩, ⟨39, true, (301043/1000000)⟩, ⟨689, true, (3893/31250)⟩, ⟨178, true, (76709/500000)⟩, ⟨257, true, (59647/500000)⟩, ⟨47, true, (119289/1000000)⟩, ⟨379, true, (4793/31250)⟩, ⟨268, true, (28761/250000)⟩, ⟨129, true, (111251/1000000)⟩, ⟨38, true, (13907/125000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨347, true, (14623/125000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨125, false, (26438663729/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 34, 36, 37, 39, 40, 41, 42, 46, 49, 54, 55, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 127, 129, 130, 132, 133, 135, 136, 138, 139] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 67, 33, 89, 38, 75, 73], ⟨467, true, (102889/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [24, 67, 88, 89, 39, 92], ⟨246, true, (135359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [52, 30, 89, 35, 103, 98, 97], ⟨16, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [52, 81, 86, 40, 30, 28, 18], ⟨79, true, (85507/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [53, 82, 87, 41, 10, 2, 94], ⟨267, true, (103077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [54, 83, 88, 42, 85, 23, 76], ⟨179, true, (5009/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [55, 84, 89, 43, 85, 80, 6], ⟨679, true, (65047/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [54, 76, 12, 90, 42, 65], ⟨78, false, (286973/500000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (286973/500000)⟩, ⟨679, true, (65047/500000)⟩, ⟨179, true, (5009/31250)⟩, ⟨267, true, (103077/1000000)⟩, ⟨79, true, (85507/500000)⟩, ⟨16, true, (22547/200000)⟩, ⟨246, true, (135359/1000000)⟩, ⟨467, true, (102889/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [55, 77, 13, 91, 22, 54], ⟨137, false, (582759/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [56, 78, 14, 92, 93, 26], ⟨157, true, (128283/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 23, 13, 92, 112, 111, 110], ⟨26, true, (61341/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 1, 86, 89, 109, 18, 8], ⟨67, true, (2577/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [56, 2, 87, 90, 28, 34, 33], ⟨278, true, (85467/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [57, 3, 88, 91, 98, 32, 94], ⟨378, true, (160211/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 4, 89, 92, 24, 84, 81], ⟨678, true, (6531/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [58, 9, 87, 90, 69, 49], ⟨279, false, (574099/1000000)⟩⟩]
def state10 : List Endpoint := [⟨279, false, (574099/1000000)⟩, ⟨678, true, (6531/50000)⟩, ⟨378, true, (160211/1000000)⟩, ⟨278, true, (85467/500000)⟩, ⟨67, true, (2577/25000)⟩, ⟨26, true, (61341/500000)⟩, ⟨157, true, (128283/1000000)⟩, ⟨137, false, (582759/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [59, 10, 88, 91, 102, 36], ⟨347, true, (32037/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [60, 11, 89, 92, 60], ⟨479, false, (20003/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [19, 11, 90, 17, 57, 24, 110], ⟨237, true, (66243/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [27, 4, 88, 28, 59, 16, 115], ⟨17, true, (132489/1000000)⟩⟩, ⟨.polynomial 53, [9, 118, 18], ⟨24, true, (351041/1000000)⟩⟩, ⟨.polynomial 54, [10, 28, 111], ⟨25, true, (351093/1000000)⟩⟩, ⟨.polynomial 55, [11, 10, 17], ⟨27, true, (328839/1000000)⟩⟩, ⟨.polynomial 56, [122, 121, 27], ⟨34, true, (347209/1000000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (347209/1000000)⟩, ⟨27, true, (328839/1000000)⟩, ⟨25, true, (351093/1000000)⟩, ⟨24, true, (351041/1000000)⟩, ⟨17, true, (132489/1000000)⟩, ⟨237, true, (66243/500000)⟩, ⟨479, false, (20003/62500)⟩, ⟨347, true, (32037/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [123, 12, 27], ⟨37, true, (19693/62500)⟩⟩, ⟨.polynomial 58, [123, 119, 35], ⟨48, true, (312297/1000000)⟩⟩, ⟨.polynomial 59, [57, 22, 98], ⟨49, true, (383303/1000000)⟩⟩, ⟨.polynomial 60, [24, 121, 94], ⟨18, true, (59747/200000)⟩⟩, ⟨.polynomial 61, [34, 115, 107], ⟨239, true, (59747/200000)⟩⟩, ⟨.polynomial 62, [119, 118, 41], ⟨125, true, (347251/1000000)⟩⟩, ⟨.polynomial 63, [60, 17, 99], ⟨258, true, (95807/250000)⟩⟩, ⟨.polynomial 64, [121, 118, 31], ⟨259, true, (7821/25000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (7821/25000)⟩, ⟨258, true, (95807/250000)⟩, ⟨125, true, (347251/1000000)⟩, ⟨239, true, (59747/200000)⟩, ⟨18, true, (59747/200000)⟩, ⟨49, true, (383303/1000000)⟩, ⟨48, true, (312297/1000000)⟩, ⟨37, true, (19693/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (7821/25000)⟩, ⟨258, true, (95807/250000)⟩, ⟨125, true, (347251/1000000)⟩, ⟨239, true, (59747/200000)⟩, ⟨18, true, (59747/200000)⟩, ⟨49, true, (383303/1000000)⟩, ⟨48, true, (312297/1000000)⟩, ⟨37, true, (19693/62500)⟩, ⟨34, true, (347209/1000000)⟩, ⟨27, true, (328839/1000000)⟩, ⟨25, true, (351093/1000000)⟩, ⟨24, true, (351041/1000000)⟩, ⟨17, true, (132489/1000000)⟩, ⟨237, true, (66243/500000)⟩, ⟨479, false, (20003/62500)⟩, ⟨347, true, (32037/250000)⟩, ⟨279, false, (574099/1000000)⟩, ⟨678, true, (6531/50000)⟩, ⟨378, true, (160211/1000000)⟩, ⟨67, true, (2577/25000)⟩, ⟨26, true, (61341/500000)⟩, ⟨157, true, (128283/1000000)⟩, ⟨78, false, (286973/500000)⟩, ⟨679, true, (65047/500000)⟩, ⟨179, true, (5009/31250)⟩, ⟨267, true, (103077/1000000)⟩, ⟨16, true, (22547/200000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨368, true, (4341/31250)⟩, ⟨236, true, (22547/200000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨169, true, (6947/50000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨135, false, (87127/125000)⟩, ⟨59, true, (97267/1000000)⟩, ⟨248, true, (97267/1000000)⟩, ⟨245, true, (15763/40000)⟩, ⟨45, true, (12319/31250)⟩, ⟨178, true, (76709/500000)⟩, ⟨379, true, (4793/31250)⟩, ⟨129, true, (111251/1000000)⟩, ⟨38, true, (13907/125000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨125, false, (26438663729/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 31, 34, 38, 41, 43, 45, 46, 47, 48, 56, 58, 61, 64, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 127, 129, 130, 131, 133, 134] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [86, 25, 32], ⟨127, true, (157073/500000)⟩⟩, ⟨.polynomial 66, [16, 82, 79], ⟨345, true, (78537/250000)⟩⟩, ⟨.polynomial 67, [17, 41, 75], ⟨349, true, (93631/250000)⟩⟩, ⟨.polynomial 68, [84, 21, 74], ⟨358, true, (346211/1000000)⟩⟩, ⟨.polynomial 68, [54, 85, 22], ⟨578, false, (319837/1000000)⟩⟩, ⟨.polynomial 69, [85, 33, 74], ⟨138, true, (20307/62500)⟩⟩, ⟨.polynomial 70, [86, 85, 37], ⟨139, true, (16247/50000)⟩⟩, ⟨.polynomial 71, [85, 34, 37], ⟨456, true, (29879/100000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (29879/100000)⟩, ⟨139, true, (16247/50000)⟩, ⟨138, true, (20307/62500)⟩, ⟨578, false, (319837/1000000)⟩, ⟨358, true, (346211/1000000)⟩, ⟨349, true, (93631/250000)⟩, ⟨345, true, (78537/250000)⟩, ⟨127, true, (157073/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [83, 81, 32], ⟨149, true, (21643/62500)⟩⟩, ⟨.polynomial 73, [36, 82, 32], ⟨469, true, (325983/1000000)⟩⟩, ⟨.polynomial 74, [31, 81, 48], ⟨158, true, (374701/1000000)⟩⟩, ⟨.polynomial 75, [41, 82, 28], ⟨568, true, (326521/1000000)⟩⟩, ⟨.polynomial 0, [108, 104, 22, 53, 77], ⟨28, true, (118201/1000000)⟩⟩, ⟨.polynomial 3, [105, 104, 47, 17, 73], ⟨15, true, (26697/250000)⟩⟩, ⟨.polynomial 76, [56, 104, 106, 33, 36], ⟨56, true, (154119/1000000)⟩⟩, ⟨.polynomial 4, [26, 55, 110, 103, 73], ⟨29, true, (118193/1000000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (118193/1000000)⟩, ⟨56, true, (154119/1000000)⟩, ⟨15, true, (26697/250000)⟩, ⟨28, true, (118201/1000000)⟩, ⟨568, true, (326521/1000000)⟩, ⟨158, true, (374701/1000000)⟩, ⟨469, true, (325983/1000000)⟩, ⟨149, true, (21643/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [60, 16, 19, 52, 73], ⟨235, true, (4279/25000)⟩⟩, ⟨.polynomial 5, [106, 105, 20, 52, 70], ⟨234, true, (26697/250000)⟩⟩, ⟨.polynomial 78, [61, 103, 106, 43, 34], ⟨246, true, (154051/1000000)⟩⟩, ⟨.polynomial 11, [103, 92, 16, 94, 66], ⟨347, true, (129959/1000000)⟩⟩, ⟨.polynomial 14, [3, 96, 20, 18, 79], ⟨359, true, (165501/1000000)⟩⟩, ⟨.polynomial 15, [103, 92, 102, 10, 71], ⟨157, true, (1301/10000)⟩⟩, ⟨.polynomial 16, [9, 18, 114, 111, 77], ⟨38, true, (1257/10000)⟩⟩, ⟨.polynomial 17, [7, 14, 114, 111, 85], ⟨129, true, (62851/500000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (62851/500000)⟩, ⟨38, true, (1257/10000)⟩, ⟨157, true, (1301/10000)⟩, ⟨359, true, (165501/1000000)⟩, ⟨347, true, (129959/1000000)⟩, ⟨246, true, (154051/1000000)⟩, ⟨234, true, (26697/250000)⟩, ⟨235, true, (4279/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [111, 29, 109, 61, 24, 117, 92], ⟨569, true, (1837/12500)⟩⟩, ⟨.polynomial 19, [16, 45, 1, 118, 113, 51, 83], ⟨69, true, (151069/1000000)⟩⟩, ⟨.polynomial 21, [119, 27, 116, 62, 32, 113, 93], ⟨468, true, (146859/1000000)⟩⟩, ⟨.polynomial 22, [23, 47, 119, 56, 4, 114, 92], ⟨268, true, (75529/500000)⟩⟩, ⟨.polynomial 25, [104, 41, 28, 8, 116, 109, 87], ⟨379, true, (85159/500000)⟩⟩, ⟨.polynomial 28, [15, 2, 18, 122, 33, 21, 90], ⟨146, true, (79743/500000)⟩⟩, ⟨.polynomial 29, [16, 104, 34, 108, 122, 105, 76], ⟨47, true, (12187/100000)⟩⟩, ⟨.polynomial 79, [13, 6, 28, 118, 34, 23, 88], ⟨356, true, (3987/25000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (3987/25000)⟩, ⟨47, true, (12187/100000)⟩, ⟨146, true, (79743/500000)⟩, ⟨379, true, (85159/500000)⟩, ⟨268, true, (75529/500000)⟩, ⟨468, true, (146859/1000000)⟩, ⟨69, true, (151069/1000000)⟩, ⟨569, true, (1837/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [14, 102, 120, 113, 35, 110, 83], ⟨257, true, (39/320)⟩⟩, ⟨.polynomial 31, [110, 45, 125, 108, 39, 11, 96], ⟨178, true, (4257/25000)⟩⟩, ⟨.polynomial 80, [106, 62, 27, 22, 13, 103, 67], ⟨689, true, (48209/250000)⟩⟩, ⟨.polynomial 34, [129, 9, 114], ⟨39, true, (337069/1000000)⟩⟩, ⟨.polynomial 35, [5, 78, 114], ⟨45, true, (396789/1000000)⟩⟩, ⟨.polynomial 36, [130, 127, 10], ⟨48, true, (332859/1000000)⟩⟩, ⟨.polynomial 81, [128, 12, 3], ⟨89, true, (87381/200000)⟩⟩, ⟨.polynomial 39, [82, 6, 117], ⟨245, true, (24791/62500)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (24791/62500)⟩, ⟨89, true, (87381/200000)⟩, ⟨48, true, (332859/1000000)⟩, ⟨45, true, (396789/1000000)⟩, ⟨39, true, (337069/1000000)⟩, ⟨689, true, (48209/250000)⟩, ⟨178, true, (4257/25000)⟩, ⟨257, true, (39/320)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨245, true, (24791/62500)⟩, ⟨89, true, (87381/200000)⟩, ⟨48, true, (332859/1000000)⟩, ⟨45, true, (396789/1000000)⟩, ⟨39, true, (337069/1000000)⟩, ⟨689, true, (48209/250000)⟩, ⟨178, true, (4257/25000)⟩, ⟨257, true, (39/320)⟩, ⟨356, true, (3987/25000)⟩, ⟨47, true, (12187/100000)⟩, ⟨146, true, (79743/500000)⟩, ⟨379, true, (85159/500000)⟩, ⟨268, true, (75529/500000)⟩, ⟨468, true, (146859/1000000)⟩, ⟨69, true, (151069/1000000)⟩, ⟨569, true, (1837/12500)⟩, ⟨129, true, (62851/500000)⟩, ⟨38, true, (1257/10000)⟩, ⟨157, true, (1301/10000)⟩, ⟨359, true, (165501/1000000)⟩, ⟨347, true, (129959/1000000)⟩, ⟨246, true, (154051/1000000)⟩, ⟨234, true, (26697/250000)⟩, ⟨56, true, (154119/1000000)⟩, ⟨15, true, (26697/250000)⟩, ⟨568, true, (326521/1000000)⟩, ⟨469, true, (325983/1000000)⟩, ⟨149, true, (21643/62500)⟩, ⟨456, true, (29879/100000)⟩, ⟨139, true, (16247/50000)⟩, ⟨138, true, (20307/62500)⟩, ⟨578, false, (319837/1000000)⟩, ⟨358, true, (346211/1000000)⟩, ⟨127, true, (157073/500000)⟩, ⟨125, true, (347251/1000000)⟩, ⟨239, true, (59747/200000)⟩, ⟨18, true, (59747/200000)⟩, ⟨37, true, (19693/62500)⟩, ⟨34, true, (347209/1000000)⟩, ⟨27, true, (328839/1000000)⟩, ⟨17, true, (132489/1000000)⟩, ⟨237, true, (66243/500000)⟩, ⟨479, false, (20003/62500)⟩, ⟨279, false, (574099/1000000)⟩, ⟨678, true, (6531/50000)⟩, ⟨378, true, (160211/1000000)⟩, ⟨67, true, (2577/25000)⟩, ⟨26, true, (61341/500000)⟩, ⟨78, false, (286973/500000)⟩, ⟨679, true, (65047/500000)⟩, ⟨267, true, (103077/1000000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨345, false, (71631/125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨125, false, (26438663729/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 39, 42, 43, 44, 47, 48, 49, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 70, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [95, 93, 15], ⟨259, true, (2081/6250)⟩⟩, ⟨.polynomial 43, [95, 13, 78], ⟨128, true, (168529/500000)⟩⟩, ⟨.polynomial 82, [14, 95, 7], ⟨289, true, (218447/500000)⟩⟩, ⟨.polynomial 44, [23, 92, 89], ⟨345, true, (315959/1000000)⟩⟩, ⟨.polynomial 45, [24, 15, 85], ⟨349, true, (393277/1000000)⟩⟩, ⟨.polynomial 47, [91, 88, 23], ⟨145, true, (3161/10000)⟩⟩, ⟨.polynomial 49, [24, 85, 12], ⟨158, true, (19669/50000)⟩⟩, ⟨.polynomial 50, [9, 83], ⟨248, true, (108349/1000000)⟩⟩]
def state18 : List Endpoint := [⟨248, true, (108349/1000000)⟩, ⟨158, true, (19669/50000)⟩, ⟨145, true, (3161/10000)⟩, ⟨349, true, (393277/1000000)⟩, ⟨345, true, (315959/1000000)⟩, ⟨289, true, (218447/500000)⟩, ⟨128, true, (168529/500000)⟩, ⟨259, true, (2081/6250)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 83, [47, 56], ⟨28, true, (72173/500000)⟩⟩, ⟨.polynomial 51, [8, 84], ⟨59, true, (54191/500000)⟩⟩, ⟨.polynomial 84, [49, 53], ⟨29, true, (144297/1000000)⟩⟩, ⟨.polynomial 85, [33], ⟨123, true, (26697/250000)⟩⟩, ⟨.polynomial 86, [36], ⟨13, true, (26697/250000)⟩⟩, ⟨.polynomial 87, [7], ⟨134, false, (6839/10000)⟩⟩, ⟨.polynomial 52, [10], ⟨135, false, (684041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [91, 36, 116, 62, 39, 49, 9], ⟨156, true, (176413/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (176413/1000000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨134, false, (6839/10000)⟩, ⟨13, true, (26697/250000)⟩, ⟨123, true, (26697/250000)⟩, ⟨29, true, (144297/1000000)⟩, ⟨59, true, (54191/500000)⟩, ⟨28, true, (72173/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [92, 37, 117, 63, 56, 49, 99], ⟨167, true, (131623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [92, 112, 40, 64, 55, 39, 13], ⟨346, true, (176383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [93, 113, 41, 65, 55, 59, 107], ⟨367, true, (131753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [93, 1, 120, 121, 118, 48, 46], ⟨169, true, (36691/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [68, 64, 118, 66, 90, 51], ⟨568, false, (628879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [90, 26, 35, 119, 125, 118, 56], ⟨236, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [88, 6, 116, 117, 119, 54, 52], ⟨368, true, (73377/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [66, 72, 116, 73, 90, 65], ⟨469, false, (628983/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, false, (628983/1000000)⟩, ⟨368, true, (73377/500000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨568, false, (628879/1000000)⟩, ⟨169, true, (36691/250000)⟩, ⟨367, true, (131753/1000000)⟩, ⟨346, true, (176383/1000000)⟩, ⟨167, true, (131623/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [87, 29, 117, 36, 127, 60, 123], ⟨16, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [87, 111, 114, 45, 3, 46, 120], ⟨267, true, (2129/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [88, 112, 115, 46, 12, 11], ⟨137, false, (286503/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [89, 113, 116, 47, 56, 54, 107], ⟨179, true, (171747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [90, 114, 117, 48, 115, 54, 43], ⟨679, true, (17881/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [15, 39, 117, 11, 25, 14], ⟨356, false, (194269/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 14, 118, 38, 16, 24], ⟨146, false, (388497/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [91, 110, 76, 120, 48, 101], ⟨78, false, (285801/500000)⟩⟩]
def state21 : List Endpoint := [⟨78, false, (285801/500000)⟩, ⟨146, false, (388497/1000000)⟩, ⟨356, false, (194269/500000)⟩, ⟨679, true, (17881/125000)⟩, ⟨179, true, (171747/1000000)⟩, ⟨137, false, (286503/500000)⟩, ⟨267, true, (2129/20000)⟩, ⟨16, true, (114829/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨78, false, (285801/500000)⟩, ⟨146, false, (388497/1000000)⟩, ⟨356, false, (194269/500000)⟩, ⟨679, true, (17881/125000)⟩, ⟨179, true, (171747/1000000)⟩, ⟨137, false, (286503/500000)⟩, ⟨267, true, (2129/20000)⟩, ⟨16, true, (114829/1000000)⟩, ⟨469, false, (628983/1000000)⟩, ⟨368, true, (73377/500000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨568, false, (628879/1000000)⟩, ⟨169, true, (36691/250000)⟩, ⟨367, true, (131753/1000000)⟩, ⟨346, true, (176383/1000000)⟩, ⟨167, true, (131623/1000000)⟩, ⟨156, true, (176413/1000000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨134, false, (6839/10000)⟩, ⟨13, true, (26697/250000)⟩, ⟨123, true, (26697/250000)⟩, ⟨29, true, (144297/1000000)⟩, ⟨59, true, (54191/500000)⟩, ⟨28, true, (72173/500000)⟩, ⟨248, true, (108349/1000000)⟩, ⟨158, true, (19669/50000)⟩, ⟨349, true, (393277/1000000)⟩, ⟨289, true, (218447/500000)⟩, ⟨128, true, (168529/500000)⟩, ⟨259, true, (2081/6250)⟩, ⟨245, true, (24791/62500)⟩, ⟨89, true, (87381/200000)⟩, ⟨48, true, (332859/1000000)⟩, ⟨45, true, (396789/1000000)⟩, ⟨39, true, (337069/1000000)⟩, ⟨178, true, (4257/25000)⟩, ⟨257, true, (39/320)⟩, ⟨356, true, (3987/25000)⟩, ⟨47, true, (12187/100000)⟩, ⟨146, true, (79743/500000)⟩, ⟨379, true, (85159/500000)⟩, ⟨468, true, (146859/1000000)⟩, ⟨129, true, (62851/500000)⟩, ⟨359, true, (165501/1000000)⟩, ⟨234, true, (26697/250000)⟩, ⟨56, true, (154119/1000000)⟩, ⟨15, true, (26697/250000)⟩, ⟨568, true, (326521/1000000)⟩, ⟨456, true, (29879/100000)⟩, ⟨138, true, (20307/62500)⟩, ⟨358, true, (346211/1000000)⟩, ⟨239, true, (59747/200000)⟩, ⟨18, true, (59747/200000)⟩, ⟨27, true, (328839/1000000)⟩, ⟨378, true, (160211/1000000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨145, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (53369/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53333/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 48, 51, 54, 55, 56, 57, 60, 62, 64, 67, 68, 71, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 135, 136] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [64, 80, 54, 90, 34, 22, 31], ⟨79, true, (198811/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [65, 81, 55, 91, 92, 26], ⟨157, true, (133131/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 17, 15, 91, 105, 104, 55], ⟨26, true, (131277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 1, 87, 90, 104, 48, 10], ⟨67, true, (53227/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [66, 2, 88, 91, 96, 54, 53], ⟨378, true, (171691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [67, 3, 89, 92, 46, 52, 83], ⟨678, true, (28677/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [67, 10, 88, 90, 30, 34, 33], ⟨278, true, (9937/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [68, 11, 89, 91, 76, 49], ⟨279, false, (114351/200000)⟩⟩]
def state22 : List Endpoint := [⟨279, false, (114351/200000)⟩, ⟨278, true, (9937/50000)⟩, ⟨678, true, (28677/200000)⟩, ⟨378, true, (171691/1000000)⟩, ⟨67, true, (53227/500000)⟩, ⟨26, true, (131277/1000000)⟩, ⟨157, true, (133131/1000000)⟩, ⟨79, true, (198811/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [69, 12, 90, 92, 101, 34], ⟨347, true, (133001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [70, 13, 91, 93, 70], ⟨479, false, (308589/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [18, 13, 92, 65, 54, 20, 61], ⟨237, true, (223/1600)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [22, 5, 91, 67, 57, 18, 63], ⟨17, true, (17423/125000)⟩⟩, ⟨.polynomial 55, [9, 8, 18], ⟨27, true, (344181/1000000)⟩⟩, ⟨.polynomial 59, [51, 12, 95], ⟨49, true, (413681/1000000)⟩⟩, ⟨.polynomial 60, [21, 112, 92], ⟨18, true, (300829/1000000)⟩⟩, ⟨.polynomial 61, [25, 109, 103], ⟨239, true, (300829/1000000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (300829/1000000)⟩, ⟨18, true, (300829/1000000)⟩, ⟨49, true, (413681/1000000)⟩, ⟨27, true, (344181/1000000)⟩, ⟨17, true, (17423/125000)⟩, ⟨237, true, (223/1600)⟩, ⟨479, false, (308589/1000000)⟩, ⟨347, true, (133001/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [52, 9, 96], ⟨258, true, (82723/200000)⟩⟩, ⟨.polynomial 88, [31, 106, 56], ⟨134, true, (428869/1000000)⟩⟩, ⟨.polynomial 67, [9, 58, 100], ⟨349, true, (396319/1000000)⟩⟩, ⟨.polynomial 89, [56, 108, 35], ⟨135, true, (428893/1000000)⟩⟩, ⟨.polynomial 68, [110, 15, 100], ⟨358, true, (357691/1000000)⟩⟩, ⟨.polynomial 68, [85, 111, 16], ⟨578, false, (308357/1000000)⟩⟩, ⟨.polynomial 69, [111, 31, 100], ⟨138, true, (166377/500000)⟩⟩, ⟨.polynomial 70, [112, 111, 35], ⟨139, true, (83191/250000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (83191/250000)⟩, ⟨138, true, (166377/500000)⟩, ⟨578, false, (308357/1000000)⟩, ⟨358, true, (357691/1000000)⟩, ⟨135, true, (428893/1000000)⟩, ⟨349, true, (396319/1000000)⟩, ⟨134, true, (428869/1000000)⟩, ⟨258, true, (82723/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨139, true, (83191/250000)⟩, ⟨138, true, (166377/500000)⟩, ⟨578, false, (308357/1000000)⟩, ⟨358, true, (357691/1000000)⟩, ⟨135, true, (428893/1000000)⟩, ⟨349, true, (396319/1000000)⟩, ⟨134, true, (428869/1000000)⟩, ⟨258, true, (82723/200000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨18, true, (300829/1000000)⟩, ⟨49, true, (413681/1000000)⟩, ⟨27, true, (344181/1000000)⟩, ⟨17, true, (17423/125000)⟩, ⟨237, true, (223/1600)⟩, ⟨479, false, (308589/1000000)⟩, ⟨279, false, (114351/200000)⟩, ⟨678, true, (28677/200000)⟩, ⟨378, true, (171691/1000000)⟩, ⟨67, true, (53227/500000)⟩, ⟨26, true, (131277/1000000)⟩, ⟨157, true, (133131/1000000)⟩, ⟨78, false, (285801/500000)⟩, ⟨146, false, (388497/1000000)⟩, ⟨356, false, (194269/500000)⟩, ⟨679, true, (17881/125000)⟩, ⟨179, true, (171747/1000000)⟩, ⟨267, true, (2129/20000)⟩, ⟨16, true, (114829/1000000)⟩, ⟨368, true, (73377/500000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨367, true, (131753/1000000)⟩, ⟨346, true, (176383/1000000)⟩, ⟨167, true, (131623/1000000)⟩, ⟨156, true, (176413/1000000)⟩, ⟨135, false, (684041/1000000)⟩, ⟨134, false, (6839/10000)⟩, ⟨13, true, (26697/250000)⟩, ⟨123, true, (26697/250000)⟩, ⟨29, true, (144297/1000000)⟩, ⟨59, true, (54191/500000)⟩, ⟨28, true, (72173/500000)⟩, ⟨248, true, (108349/1000000)⟩, ⟨259, true, (2081/6250)⟩, ⟨245, true, (24791/62500)⟩, ⟨48, true, (332859/1000000)⟩, ⟨45, true, (396789/1000000)⟩, ⟨178, true, (4257/25000)⟩, ⟨359, true, (165501/1000000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 53, 54, 56, 57, 59, 67, 72, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 90, [80, 77, 20], ⟨145, true, (319131/1000000)⟩⟩, ⟨.polynomial 72, [78, 76, 26], ⟨149, true, (357747/1000000)⟩⟩, ⟨.polynomial 73, [51, 77, 26], ⟨469, true, (338937/1000000)⟩⟩, ⟨.polynomial 74, [23, 76, 49], ⟨158, true, (396411/1000000)⟩⟩, ⟨.polynomial 75, [54, 77, 20], ⟨568, true, (169643/500000)⟩⟩, ⟨.polynomial 91, [49, 95, 15, 14, 69], ⟨14, true, (1773/10000)⟩⟩, ⟨.polynomial 3, [97, 96, 45, 15, 70], ⟨15, true, (22167/200000)⟩⟩, ⟨.polynomial 76, [58, 96, 98, 25, 28], ⟨56, true, (158847/1000000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (158847/1000000)⟩, ⟨15, true, (22167/200000)⟩, ⟨14, true, (1773/10000)⟩, ⟨568, true, (169643/500000)⟩, ⟨158, true, (396411/1000000)⟩, ⟨469, true, (338937/1000000)⟩, ⟨149, true, (357747/1000000)⟩, ⟨145, true, (319131/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [96, 95, 16, 49, 67], ⟨234, true, (110823/1000000)⟩⟩, ⟨.polynomial 78, [61, 94, 96, 35, 24], ⟨246, true, (158777/1000000)⟩⟩, ⟨.polynomial 7, [98, 57, 18, 13, 66], ⟨235, true, (89127/500000)⟩⟩, ⟨.polynomial 8, [5, 90, 55, 10, 78], ⟨148, true, (177847/1000000)⟩⟩, ⟨.polynomial 11, [18, 87, 17, 89, 67], ⟨347, true, (33463/250000)⟩⟩, ⟨.polynomial 15, [17, 86, 96, 9, 70], ⟨157, true, (66969/500000)⟩⟩, ⟨.polynomial 92, [23, 12, 104, 2, 67], ⟨14, true, (89971/500000)⟩⟩, ⟨.polynomial 16, [55, 18, 106, 103, 76], ⟨38, true, (138463/1000000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (138463/1000000)⟩, ⟨14, true, (89971/500000)⟩, ⟨157, true, (66969/500000)⟩, ⟨347, true, (33463/250000)⟩, ⟨148, true, (177847/1000000)⟩, ⟨235, true, (89127/500000)⟩, ⟨246, true, (158777/1000000)⟩, ⟨234, true, (110823/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 17, [54, 14, 106, 103, 82], ⟨129, true, (69223/500000)⟩⟩, ⟨.polynomial 93, [25, 95, 59, 22, 79], ⟨359, true, (182471/1000000)⟩⟩, ⟨.polynomial 18, [104, 28, 103, 63, 60, 110, 88], ⟨569, true, (77057/500000)⟩⟩, ⟨.polynomial 94, [8, 108, 22, 38, 107, 11, 80], ⟨36, true, (93331/1000000)⟩⟩, ⟨.polynomial 95, [18, 0, 20, 112, 25, 47, 55], ⟨69, true, (32123/200000)⟩⟩, ⟨.polynomial 21, [113, 28, 110, 64, 65, 107, 90], ⟨468, true, (77037/500000)⟩⟩, ⟨.polynomial 96, [7, 107, 20, 41, 112, 12, 88], ⟨126, true, (23379/250000)⟩⟩, ⟨.polynomial 97, [19, 52, 24, 109, 26, 0, 57], ⟨268, true, (32137/200000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (32137/200000)⟩, ⟨126, true, (23379/250000)⟩, ⟨468, true, (77037/500000)⟩, ⟨69, true, (32123/200000)⟩, ⟨36, true, (93331/1000000)⟩, ⟨569, true, (77057/500000)⟩, ⟨359, true, (182471/1000000)⟩, ⟨129, true, (69223/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 98, [69, 106, 72, 60, 116, 28, 59], ⟨56, true, (79467/500000)⟩⟩, ⟨.polynomial 99, [68, 107, 73, 62, 111, 31, 59], ⟨246, true, (993/6250)⟩⟩, ⟨.polynomial 25, [104, 39, 68, 13, 113, 109, 89], ⟨379, true, (88457/500000)⟩⟩, ⟨.polynomial 100, [120, 24, 10, 119, 117, 1, 49], ⟨29, true, (152311/1000000)⟩⟩, ⟨.polynomial 28, [21, 6, 24, 120, 37, 76, 93], ⟨146, true, (82047/500000)⟩⟩, ⟨.polynomial 29, [22, 105, 38, 109, 120, 106, 83], ⟨47, true, (122551/1000000)⟩⟩, ⟨.polynomial 101, [124, 25, 118, 5, 14, 116, 53], ⟨28, true, (30479/200000)⟩⟩, ⟨.polynomial 79, [22, 12, 36, 117, 39, 79, 93], ⟨356, true, (164087/1000000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (164087/1000000)⟩, ⟨28, true, (30479/200000)⟩, ⟨47, true, (122551/1000000)⟩, ⟨146, true, (82047/500000)⟩, ⟨29, true, (152311/1000000)⟩, ⟨379, true, (88457/500000)⟩, ⟨246, true, (993/6250)⟩, ⟨56, true, (79467/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [23, 104, 119, 115, 40, 112, 90], ⟨257, true, (61277/500000)⟩⟩, ⟨.polynomial 31, [112, 45, 124, 110, 77, 19, 100], ⟨178, true, (176937/1000000)⟩⟩, ⟨.polynomial 80, [108, 62, 34, 29, 16, 105, 68], ⟨689, true, (52453/250000)⟩⟩, ⟨.polynomial 33, [15, 127, 66], ⟨34, true, (181357/500000)⟩⟩, ⟨.polynomial 102, [16, 54, 66], ⟨37, true, (165769/500000)⟩⟩, ⟨.polynomial 34, [17, 16, 118], ⟨39, true, (173473/500000)⟩⟩, ⟨.polynomial 35, [8, 89, 118], ⟨45, true, (39747/100000)⟩⟩, ⟨.polynomial 36, [131, 128, 17], ⟨48, true, (170037/500000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (170037/500000)⟩, ⟨45, true, (39747/100000)⟩, ⟨39, true, (173473/500000)⟩, ⟨37, true, (165769/500000)⟩, ⟨34, true, (181357/500000)⟩, ⟨689, true, (52453/250000)⟩, ⟨178, true, (176937/1000000)⟩, ⟨257, true, (61277/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨48, true, (170037/500000)⟩, ⟨45, true, (39747/100000)⟩, ⟨39, true, (173473/500000)⟩, ⟨37, true, (165769/500000)⟩, ⟨34, true, (181357/500000)⟩, ⟨689, true, (52453/250000)⟩, ⟨178, true, (176937/1000000)⟩, ⟨257, true, (61277/500000)⟩, ⟨356, true, (164087/1000000)⟩, ⟨28, true, (30479/200000)⟩, ⟨47, true, (122551/1000000)⟩, ⟨146, true, (82047/500000)⟩, ⟨29, true, (152311/1000000)⟩, ⟨379, true, (88457/500000)⟩, ⟨246, true, (993/6250)⟩, ⟨56, true, (79467/500000)⟩, ⟨268, true, (32137/200000)⟩, ⟨126, true, (23379/250000)⟩, ⟨468, true, (77037/500000)⟩, ⟨69, true, (32123/200000)⟩, ⟨569, true, (77057/500000)⟩, ⟨359, true, (182471/1000000)⟩, ⟨129, true, (69223/500000)⟩, ⟨38, true, (138463/1000000)⟩, ⟨157, true, (66969/500000)⟩, ⟨347, true, (33463/250000)⟩, ⟨234, true, (110823/1000000)⟩, ⟨15, true, (22167/200000)⟩, ⟨568, true, (169643/500000)⟩, ⟨469, true, (338937/1000000)⟩, ⟨149, true, (357747/1000000)⟩, ⟨139, true, (83191/250000)⟩, ⟨138, true, (166377/500000)⟩, ⟨578, false, (308357/1000000)⟩, ⟨358, true, (357691/1000000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨18, true, (300829/1000000)⟩, ⟨27, true, (344181/1000000)⟩, ⟨17, true, (17423/125000)⟩, ⟨237, true, (223/1600)⟩, ⟨479, false, (308589/1000000)⟩, ⟨279, false, (114351/200000)⟩, ⟨678, true, (28677/200000)⟩, ⟨378, true, (171691/1000000)⟩, ⟨67, true, (53227/500000)⟩, ⟨26, true, (131277/1000000)⟩, ⟨78, false, (285801/500000)⟩, ⟨679, true, (17881/125000)⟩, ⟨267, true, (2129/20000)⟩, ⟨346, true, (176383/1000000)⟩, ⟨167, true, (131623/1000000)⟩, ⟨156, true, (176413/1000000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 31, 33, 35, 37, 38, 40, 41, 42, 43, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 64, 66, 71, 72, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 81, [93, 19, 5], ⟨89, true, (463427/1000000)⟩⟩, ⟨.polynomial 39, [57, 8, 85], ⟨245, true, (79467/200000)⟩⟩, ⟨.polynomial 103, [92, 19, 53], ⟨125, true, (362929/1000000)⟩⟩, ⟨.polynomial 41, [93, 92, 23], ⟨259, true, (170057/500000)⟩⟩, ⟨.polynomial 104, [21, 52, 54], ⟨127, true, (331589/1000000)⟩⟩, ⟨.polynomial 43, [22, 21, 80], ⟨128, true, (347201/1000000)⟩⟩, ⟨.polynomial 82, [22, 95, 11], ⟨289, true, (463497/1000000)⟩⟩, ⟨.polynomial 44, [32, 94, 91], ⟨345, true, (79963/250000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (79963/250000)⟩, ⟨289, true, (463497/1000000)⟩, ⟨128, true, (347201/1000000)⟩, ⟨127, true, (331589/1000000)⟩, ⟨259, true, (170057/500000)⟩, ⟨125, true, (362929/1000000)⟩, ⟨245, true, (79467/200000)⟩, ⟨89, true, (463427/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 105, [57, 94, 19], ⟨134, true, (433477/1000000)⟩⟩, ⟨.polynomial 45, [34, 22, 88], ⟨349, true, (201883/500000)⟩⟩, ⟨.polynomial 106, [18, 96, 61], ⟨135, true, (867/2000)⟩⟩, ⟨.polynomial 47, [95, 92, 35], ⟨145, true, (159969/500000)⟩⟩, ⟨.polynomial 49, [36, 89, 18], ⟨158, true, (3231/8000)⟩⟩, ⟨.polynomial 50, [13, 87], ⟨248, true, (55349/500000)⟩⟩, ⟨.polynomial 51, [10, 87], ⟨59, true, (110711/1000000)⟩⟩, ⟨.polynomial 85, [41], ⟨123, true, (110823/1000000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (110823/1000000)⟩, ⟨59, true, (110711/1000000)⟩, ⟨248, true, (55349/500000)⟩, ⟨158, true, (3231/8000)⟩, ⟨145, true, (159969/500000)⟩, ⟨135, true, (867/2000)⟩, ⟨349, true, (201883/500000)⟩, ⟨134, true, (433477/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 86, [43], ⟨13, true, (22167/200000)⟩⟩, ⟨.polynomial 87, [5], ⟨134, false, (340031/500000)⟩⟩, ⟨.polynomial 87, [9], ⟨145, false, (566523/1000000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (170037/250000)⟩⟩, ⟨.polynomial 52, [9], ⟨345, false, (1133/2000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [95, 35, 117, 66, 48, 18, 9], ⟨156, true, (46149/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [96, 36, 118, 67, 60, 17, 103], ⟨167, true, (67919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [97, 37, 119, 68, 117, 45, 53], ⟨169, true, (29899/200000)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (29899/200000)⟩, ⟨167, true, (67919/500000)⟩, ⟨156, true, (46149/250000)⟩, ⟨345, false, (1133/2000)⟩, ⟨135, false, (170037/250000)⟩, ⟨145, false, (566523/1000000)⟩, ⟨134, false, (340031/500000)⟩, ⟨13, true, (22167/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [97, 114, 39, 69, 28, 50, 16], ⟨346, true, (92271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [98, 115, 40, 70, 28, 64, 112], ⟨367, true, (16979/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [99, 116, 41, 71, 49, 118, 60], ⟨368, true, (74743/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [73, 69, 120, 71, 96, 60], ⟨568, false, (310411/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [96, 33, 47, 121, 126, 120, 63], ⟨236, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [70, 76, 118, 77, 95, 69], ⟨469, false, (310467/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [93, 35, 119, 46, 127, 66, 124], ⟨16, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 115, 118, 56, 13, 11], ⟨137, false, (568477/1000000)⟩⟩]
def state33 : List Endpoint := [⟨137, false, (568477/1000000)⟩, ⟨16, true, (115051/1000000)⟩, ⟨469, false, (310467/500000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨568, false, (310411/500000)⟩, ⟨368, true, (74743/500000)⟩, ⟨367, true, (16979/125000)⟩, ⟨346, true, (92271/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 116, 119, 57, 63, 62, 110], ⟨179, true, (175823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 117, 120, 58, 118, 62, 53], ⟨679, true, (73907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [16, 45, 120, 9, 26, 14], ⟨356, false, (189641/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 121, 43, 17, 23], ⟨146, false, (379261/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [97, 113, 79, 123, 59, 105], ⟨78, false, (569531/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [98, 114, 80, 124, 39, 22, 36], ⟨79, true, (206291/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [99, 115, 81, 125, 9, 128, 54], ⟨267, true, (107563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [100, 116, 82, 126, 28, 26], ⟨157, true, (135897/1000000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (135897/1000000)⟩, ⟨267, true, (107563/1000000)⟩, ⟨79, true, (206291/1000000)⟩, ⟨78, false, (569531/1000000)⟩, ⟨146, false, (379261/1000000)⟩, ⟨356, false, (189641/500000)⟩, ⟨679, true, (73907/500000)⟩, ⟨179, true, (175823/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨157, true, (135897/1000000)⟩, ⟨267, true, (107563/1000000)⟩, ⟨79, true, (206291/1000000)⟩, ⟨78, false, (569531/1000000)⟩, ⟨146, false, (379261/1000000)⟩, ⟨356, false, (189641/500000)⟩, ⟨679, true, (73907/500000)⟩, ⟨179, true, (175823/1000000)⟩, ⟨137, false, (568477/1000000)⟩, ⟨16, true, (115051/1000000)⟩, ⟨469, false, (310467/500000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨568, false, (310411/500000)⟩, ⟨368, true, (74743/500000)⟩, ⟨367, true, (16979/125000)⟩, ⟨346, true, (92271/500000)⟩, ⟨169, true, (29899/200000)⟩, ⟨167, true, (67919/500000)⟩, ⟨156, true, (46149/250000)⟩, ⟨135, false, (170037/250000)⟩, ⟨145, false, (566523/1000000)⟩, ⟨134, false, (340031/500000)⟩, ⟨13, true, (22167/200000)⟩, ⟨123, true, (110823/1000000)⟩, ⟨59, true, (110711/1000000)⟩, ⟨248, true, (55349/500000)⟩, ⟨349, true, (201883/500000)⟩, ⟨134, true, (433477/1000000)⟩, ⟨289, true, (463497/1000000)⟩, ⟨128, true, (347201/1000000)⟩, ⟨259, true, (170057/500000)⟩, ⟨245, true, (79467/200000)⟩, ⟨48, true, (170037/500000)⟩, ⟨45, true, (39747/100000)⟩, ⟨178, true, (176937/1000000)⟩, ⟨257, true, (61277/500000)⟩, ⟨356, true, (164087/1000000)⟩, ⟨28, true, (30479/200000)⟩, ⟨47, true, (122551/1000000)⟩, ⟨146, true, (82047/500000)⟩, ⟨29, true, (152311/1000000)⟩, ⟨379, true, (88457/500000)⟩, ⟨468, true, (77037/500000)⟩, ⟨69, true, (32123/200000)⟩, ⟨359, true, (182471/1000000)⟩, ⟨129, true, (69223/500000)⟩, ⟨234, true, (110823/1000000)⟩, ⟨15, true, (22167/200000)⟩, ⟨568, true, (169643/500000)⟩, ⟨138, true, (166377/500000)⟩, ⟨358, true, (357691/1000000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨18, true, (300829/1000000)⟩, ⟨27, true, (344181/1000000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 30, 31, 33, 34, 36, 38, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 58, 59, 61, 62, 66, 67, 68, 72, 74, 75, 76, 77, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [8, 17, 14, 88, 100, 99, 53], ⟨26, true, (134091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [21, 1, 84, 87, 91, 51, 50], ⟨378, true, (175809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [22, 2, 85, 88, 44, 50, 79], ⟨678, true, (1851/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 10, 84, 86, 101, 12, 46], ⟨67, true, (13443/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [65, 11, 85, 87, 29, 33, 32], ⟨278, true, (206287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [66, 12, 86, 88, 73, 50], ⟨279, false, (71211/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [67, 13, 87, 89, 33, 32], ⟨347, true, (135807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [68, 14, 88, 90, 68], ⟨479, false, (304513/1000000)⟩⟩]
def state35 : List Endpoint := [⟨479, false, (304513/1000000)⟩, ⟨347, true, (135807/1000000)⟩, ⟨279, false, (71211/125000)⟩, ⟨278, true, (206287/1000000)⟩, ⟨67, true, (13443/125000)⟩, ⟨678, true, (1851/12500)⟩, ⟨378, true, (175809/1000000)⟩, ⟨26, true, (134091/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [18, 14, 89, 63, 54, 19, 59], ⟨237, true, (7147/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [21, 6, 88, 65, 56, 18, 61], ⟨17, true, (142957/1000000)⟩⟩, ⟨.polynomial 55, [9, 6, 11], ⟨27, true, (174599/500000)⟩⟩, ⟨.polynomial 59, [49, 13, 92], ⟨49, true, (210921/500000)⟩⟩, ⟨.polynomial 60, [21, 107, 89], ⟨18, true, (301051/1000000)⟩⟩, ⟨.polynomial 61, [24, 104, 100], ⟨239, true, (301051/1000000)⟩⟩, ⟨.polynomial 63, [49, 9, 93], ⟨258, true, (421841/1000000)⟩⟩, ⟨.polynomial 88, [30, 103, 54], ⟨134, true, (110409/250000)⟩⟩]
def state36 : List Endpoint := [⟨134, true, (110409/250000)⟩, ⟨258, true, (421841/1000000)⟩, ⟨239, true, (301051/1000000)⟩, ⟨18, true, (301051/1000000)⟩, ⟨49, true, (210921/500000)⟩, ⟨27, true, (174599/500000)⟩, ⟨17, true, (142957/1000000)⟩, ⟨237, true, (7147/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [9, 57, 97], ⟨349, true, (405721/1000000)⟩⟩, ⟨.polynomial 89, [53, 105, 35], ⟨135, true, (441683/1000000)⟩⟩, ⟨.polynomial 68, [107, 16, 97], ⟨358, true, (361809/1000000)⟩⟩, ⟨.polynomial 68, [82, 108, 17], ⟨578, false, (304239/1000000)⟩⟩, ⟨.polynomial 69, [108, 33, 97], ⟨138, true, (167743/500000)⟩⟩, ⟨.polynomial 70, [109, 108, 37], ⟨139, true, (67099/200000)⟩⟩, ⟨.polynomial 90, [108, 105, 22], ⟨145, true, (321897/1000000)⟩⟩, ⟨.polynomial 72, [106, 104, 30], ⟨149, true, (361823/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (361823/1000000)⟩, ⟨145, true, (321897/1000000)⟩, ⟨139, true, (67099/200000)⟩, ⟨138, true, (167743/500000)⟩, ⟨578, false, (304239/1000000)⟩, ⟨358, true, (361809/1000000)⟩, ⟨135, true, (441683/1000000)⟩, ⟨349, true, (405721/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 73, [79, 105, 30], ⟨469, true, (343703/1000000)⟩⟩, ⟨.polynomial 74, [25, 104, 59], ⟨158, true, (202917/500000)⟩⟩, ⟨.polynomial 75, [82, 105, 23], ⟨568, true, (343981/1000000)⟩⟩, ⟨.polynomial 91, [59, 123, 15, 14, 97], ⟨14, true, (90487/500000)⟩⟩, ⟨.polynomial 3, [125, 124, 52, 15, 98], ⟨15, true, (55831/500000)⟩⟩, ⟨.polynomial 76, [86, 124, 126, 25, 32], ⟨56, true, (160753/1000000)⟩⟩, ⟨.polynomial 5, [124, 123, 16, 55, 95], ⟨234, true, (55829/500000)⟩⟩, ⟨.polynomial 78, [89, 122, 124, 32, 25], ⟨246, true, (160709/1000000)⟩⟩]
def state38 : List Endpoint := [⟨246, true, (160709/1000000)⟩, ⟨234, true, (55829/500000)⟩, ⟨56, true, (160753/1000000)⟩, ⟨15, true, (55831/500000)⟩, ⟨14, true, (90487/500000)⟩, ⟨568, true, (343981/1000000)⟩, ⟨158, true, (202917/500000)⟩, ⟨469, true, (343703/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨246, true, (160709/1000000)⟩, ⟨234, true, (55829/500000)⟩, ⟨56, true, (160753/1000000)⟩, ⟨15, true, (55831/500000)⟩, ⟨14, true, (90487/500000)⟩, ⟨568, true, (343981/1000000)⟩, ⟨158, true, (202917/500000)⟩, ⟨469, true, (343703/1000000)⟩, ⟨149, true, (361823/1000000)⟩, ⟨145, true, (321897/1000000)⟩, ⟨139, true, (67099/200000)⟩, ⟨138, true, (167743/500000)⟩, ⟨578, false, (304239/1000000)⟩, ⟨358, true, (361809/1000000)⟩, ⟨135, true, (441683/1000000)⟩, ⟨349, true, (405721/1000000)⟩, ⟨134, true, (110409/250000)⟩, ⟨258, true, (421841/1000000)⟩, ⟨239, true, (301051/1000000)⟩, ⟨18, true, (301051/1000000)⟩, ⟨49, true, (210921/500000)⟩, ⟨27, true, (174599/500000)⟩, ⟨17, true, (142957/1000000)⟩, ⟨237, true, (7147/50000)⟩, ⟨479, false, (304513/1000000)⟩, ⟨279, false, (71211/125000)⟩, ⟨67, true, (13443/125000)⟩, ⟨678, true, (1851/12500)⟩, ⟨378, true, (175809/1000000)⟩, ⟨26, true, (134091/1000000)⟩, ⟨267, true, (107563/1000000)⟩, ⟨78, false, (569531/1000000)⟩, ⟨146, false, (379261/1000000)⟩, ⟨356, false, (189641/500000)⟩, ⟨679, true, (73907/500000)⟩, ⟨16, true, (115051/1000000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨368, true, (74743/500000)⟩, ⟨367, true, (16979/125000)⟩, ⟨346, true, (92271/500000)⟩, ⟨167, true, (67919/500000)⟩, ⟨156, true, (46149/250000)⟩, ⟨135, false, (170037/250000)⟩, ⟨134, false, (340031/500000)⟩, ⟨13, true, (22167/200000)⟩, ⟨123, true, (110823/1000000)⟩, ⟨259, true, (170057/500000)⟩, ⟨245, true, (79467/200000)⟩, ⟨48, true, (170037/500000)⟩, ⟨45, true, (39747/100000)⟩, ⟨28, true, (30479/200000)⟩, ⟨29, true, (152311/1000000)⟩, ⟨359, true, (182471/1000000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨57, true, (181919/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 35, 36, 37, 38, 41, 43, 45, 46, 47, 49, 50, 51, 53, 54, 55, 62, 63, 64, 65, 69, 72, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [93, 52, 18, 13, 61], ⟨235, true, (182453/1000000)⟩⟩, ⟨.polynomial 8, [5, 85, 49, 10, 73], ⟨148, true, (91521/500000)⟩⟩, ⟨.polynomial 11, [18, 82, 17, 84, 62], ⟨347, true, (17181/125000)⟩⟩, ⟨.polynomial 15, [17, 81, 91, 9, 65], ⟨157, true, (137543/1000000)⟩⟩, ⟨.polynomial 92, [23, 12, 99, 2, 62], ⟨14, true, (22817/125000)⟩⟩, ⟨.polynomial 16, [55, 18, 101, 98, 71], ⟨38, true, (142643/1000000)⟩⟩, ⟨.polynomial 107, [54, 12, 25, 90, 76], ⟨148, true, (189403/1000000)⟩⟩, ⟨.polynomial 17, [58, 15, 102, 99, 78], ⟨129, true, (142603/1000000)⟩⟩]
def state39 : List Endpoint := [⟨129, true, (142603/1000000)⟩, ⟨148, true, (189403/1000000)⟩, ⟨38, true, (142643/1000000)⟩, ⟨14, true, (22817/125000)⟩, ⟨157, true, (137543/1000000)⟩, ⟨347, true, (17181/125000)⟩, ⟨148, true, (91521/500000)⟩, ⟨235, true, (182453/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 93, [26, 91, 54, 23, 75], ⟨359, true, (94689/500000)⟩⟩, ⟨.polynomial 18, [100, 29, 99, 58, 55, 106, 84], ⟨569, true, (15627/100000)⟩⟩, ⟨.polynomial 94, [9, 104, 23, 39, 103, 12, 76], ⟨36, true, (47933/500000)⟩⟩, ⟨.polynomial 95, [19, 0, 21, 108, 26, 46, 54], ⟨69, true, (165523/1000000)⟩⟩, ⟨.polynomial 21, [109, 29, 106, 59, 60, 103, 86], ⟨468, true, (78123/500000)⟩⟩, ⟨.polynomial 96, [8, 103, 21, 42, 108, 13, 84], ⟨126, true, (23967/250000)⟩⟩, ⟨.polynomial 97, [20, 50, 25, 105, 27, 0, 56], ⟨268, true, (165519/1000000)⟩⟩, ⟨.polynomial 98, [64, 102, 68, 59, 112, 29, 58], ⟨56, true, (40863/250000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (40863/250000)⟩, ⟨268, true, (165519/1000000)⟩, ⟨126, true, (23967/250000)⟩, ⟨468, true, (78123/500000)⟩, ⟨69, true, (165523/1000000)⟩, ⟨36, true, (47933/500000)⟩, ⟨569, true, (15627/100000)⟩, ⟨359, true, (94689/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 99, [63, 103, 69, 61, 107, 32, 58], ⟨246, true, (163401/1000000)⟩⟩, ⟨.polynomial 25, [100, 40, 63, 14, 109, 105, 85], ⟨379, true, (36111/200000)⟩⟩, ⟨.polynomial 100, [116, 25, 10, 115, 113, 1, 50], ⟨29, true, (159317/1000000)⟩⟩, ⟨.polynomial 28, [22, 6, 25, 116, 38, 72, 89], ⟨146, true, (165591/1000000)⟩⟩, ⟨.polynomial 29, [23, 101, 39, 105, 116, 102, 79], ⟨47, true, (122667/1000000)⟩⟩, ⟨.polynomial 101, [120, 26, 114, 5, 15, 112, 54], ⟨28, true, (79699/500000)⟩⟩, ⟨.polynomial 79, [23, 12, 37, 113, 40, 75, 89], ⟨356, true, (82791/500000)⟩⟩, ⟨.polynomial 30, [24, 100, 115, 111, 41, 108, 86], ⟨257, true, (7667/62500)⟩⟩]
def state41 : List Endpoint := [⟨257, true, (7667/62500)⟩, ⟨356, true, (82791/500000)⟩, ⟨28, true, (79699/500000)⟩, ⟨47, true, (122667/1000000)⟩, ⟨146, true, (165591/1000000)⟩, ⟨29, true, (159317/1000000)⟩, ⟨379, true, (36111/200000)⟩, ⟨246, true, (163401/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 31, [108, 46, 120, 106, 72, 20, 96], ⟨178, true, (45149/250000)⟩⟩, ⟨.polynomial 80, [104, 62, 35, 30, 16, 101, 67], ⟨689, true, (216009/1000000)⟩⟩, ⟨.polynomial 33, [15, 123, 65], ⟨34, true, (11669/31250)⟩⟩, ⟨.polynomial 102, [16, 53, 65], ⟨37, true, (169621/500000)⟩⟩, ⟨.polynomial 34, [17, 16, 114], ⟨39, true, (354389/1000000)⟩⟩, ⟨.polynomial 35, [8, 85, 114], ⟨45, true, (198793/500000)⟩⟩, ⟨.polynomial 36, [127, 124, 17], ⟨48, true, (171123/500000)⟩⟩, ⟨.polynomial 81, [125, 19, 5], ⟨89, true, (118633/250000)⟩⟩]
def state42 : List Endpoint := [⟨89, true, (118633/250000)⟩, ⟨48, true, (171123/500000)⟩, ⟨45, true, (198793/500000)⟩, ⟨39, true, (354389/1000000)⟩, ⟨37, true, (169621/500000)⟩, ⟨34, true, (11669/31250)⟩, ⟨689, true, (216009/1000000)⟩, ⟨178, true, (45149/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨89, true, (118633/250000)⟩, ⟨48, true, (171123/500000)⟩, ⟨45, true, (198793/500000)⟩, ⟨39, true, (354389/1000000)⟩, ⟨37, true, (169621/500000)⟩, ⟨34, true, (11669/31250)⟩, ⟨689, true, (216009/1000000)⟩, ⟨178, true, (45149/250000)⟩, ⟨257, true, (7667/62500)⟩, ⟨356, true, (82791/500000)⟩, ⟨28, true, (79699/500000)⟩, ⟨47, true, (122667/1000000)⟩, ⟨146, true, (165591/1000000)⟩, ⟨29, true, (159317/1000000)⟩, ⟨379, true, (36111/200000)⟩, ⟨246, true, (163401/1000000)⟩, ⟨56, true, (40863/250000)⟩, ⟨268, true, (165519/1000000)⟩, ⟨126, true, (23967/250000)⟩, ⟨468, true, (78123/500000)⟩, ⟨69, true, (165523/1000000)⟩, ⟨569, true, (15627/100000)⟩, ⟨359, true, (94689/500000)⟩, ⟨129, true, (142603/1000000)⟩, ⟨148, true, (189403/1000000)⟩, ⟨38, true, (142643/1000000)⟩, ⟨157, true, (137543/1000000)⟩, ⟨347, true, (17181/125000)⟩, ⟨234, true, (55829/500000)⟩, ⟨15, true, (55831/500000)⟩, ⟨568, true, (343981/1000000)⟩, ⟨469, true, (343703/1000000)⟩, ⟨149, true, (361823/1000000)⟩, ⟨139, true, (67099/200000)⟩, ⟨138, true, (167743/500000)⟩, ⟨578, false, (304239/1000000)⟩, ⟨358, true, (361809/1000000)⟩, ⟨239, true, (301051/1000000)⟩, ⟨18, true, (301051/1000000)⟩, ⟨27, true, (174599/500000)⟩, ⟨17, true, (142957/1000000)⟩, ⟨237, true, (7147/50000)⟩, ⟨479, false, (304513/1000000)⟩, ⟨279, false, (71211/125000)⟩, ⟨67, true, (13443/125000)⟩, ⟨678, true, (1851/12500)⟩, ⟨378, true, (175809/1000000)⟩, ⟨26, true, (134091/1000000)⟩, ⟨267, true, (107563/1000000)⟩, ⟨78, false, (569531/1000000)⟩, ⟨679, true, (73907/500000)⟩, ⟨346, true, (92271/500000)⟩, ⟨167, true, (67919/500000)⟩, ⟨156, true, (46149/250000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨247, true, (181781/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 33, 35, 37, 39, 40, 42, 43, 44, 45, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 71, 72, 73, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [57, 8, 85], ⟨245, true, (397453/1000000)⟩⟩, ⟨.polynomial 103, [92, 19, 54], ⟨125, true, (46683/125000)⟩⟩, ⟨.polynomial 41, [93, 92, 23], ⟨259, true, (34227/100000)⟩⟩, ⟨.polynomial 104, [21, 51, 55], ⟨127, true, (339269/1000000)⟩⟩, ⟨.polynomial 43, [22, 21, 80], ⟨128, true, (354387/1000000)⟩⟩, ⟨.polynomial 82, [22, 95, 11], ⟨289, true, (14829/31250)⟩⟩, ⟨.polynomial 44, [33, 94, 91], ⟨345, true, (40431/125000)⟩⟩, ⟨.polynomial 105, [58, 94, 19], ⟨134, true, (443133/1000000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (443133/1000000)⟩, ⟨345, true, (40431/125000)⟩, ⟨289, true, (14829/31250)⟩, ⟨128, true, (354387/1000000)⟩, ⟨127, true, (339269/1000000)⟩, ⟨259, true, (34227/100000)⟩, ⟨125, true, (46683/125000)⟩, ⟨245, true, (397453/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [35, 22, 88], ⟨349, true, (411003/1000000)⟩⟩, ⟨.polynomial 106, [18, 96, 62], ⟨135, true, (221589/500000)⟩⟩, ⟨.polynomial 47, [95, 92, 36], ⟨145, true, (323543/1000000)⟩⟩, ⟨.polynomial 49, [37, 89, 18], ⟨158, true, (411139/1000000)⟩⟩, ⟨.polynomial 50, [13, 87], ⟨248, true, (22281/200000)⟩⟩, ⟨.polynomial 51, [10, 87], ⟨59, true, (111413/1000000)⟩⟩, ⟨.polynomial 85, [42], ⟨123, true, (55829/500000)⟩⟩, ⟨.polynomial 86, [44], ⟨13, true, (55831/500000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (55831/500000)⟩, ⟨123, true, (55829/500000)⟩, ⟨59, true, (111413/1000000)⟩, ⟨248, true, (22281/200000)⟩, ⟨158, true, (411139/1000000)⟩, ⟨145, true, (323543/1000000)⟩, ⟨135, true, (221589/500000)⟩, ⟨349, true, (411003/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 87, [5], ⟨134, false, (676457/1000000)⟩⟩, ⟨.polynomial 87, [9], ⟨145, false, (556867/1000000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (84569/125000)⟩⟩, ⟨.polynomial 52, [9], ⟨345, false, (278411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [95, 35, 117, 67, 49, 18, 9], ⟨156, true, (47031/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [96, 36, 118, 68, 61, 17, 103], ⟨167, true, (138023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [97, 37, 119, 69, 117, 45, 54], ⟨169, true, (151927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [97, 114, 39, 70, 28, 51, 16], ⟨346, true, (37619/200000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (37619/200000)⟩, ⟨169, true, (151927/1000000)⟩, ⟨167, true, (138023/1000000)⟩, ⟨156, true, (47031/250000)⟩, ⟨345, false, (278411/500000)⟩, ⟨135, false, (84569/125000)⟩, ⟨145, false, (556867/1000000)⟩, ⟨134, false, (676457/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [98, 115, 40, 71, 28, 65, 112], ⟨367, true, (138019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [99, 116, 41, 72, 50, 118, 61], ⟨368, true, (151929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [75, 71, 120, 70, 96, 61], ⟨568, false, (308771/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [96, 33, 47, 121, 126, 120, 64], ⟨236, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [71, 78, 118, 76, 95, 70], ⟨469, false, (617629/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [93, 35, 119, 46, 127, 67, 124], ⟨16, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 115, 118, 57, 2, 45, 121], ⟨267, true, (21689/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 116, 119, 58, 14, 12], ⟨137, false, (563539/1000000)⟩⟩]
def state46 : List Endpoint := [⟨137, false, (563539/1000000)⟩, ⟨267, true, (21689/200000)⟩, ⟨16, true, (4603/40000)⟩, ⟨469, false, (617629/1000000)⟩, ⟨236, true, (4603/40000)⟩, ⟨568, false, (308771/500000)⟩, ⟨368, true, (151929/1000000)⟩, ⟨367, true, (138019/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 117, 120, 59, 65, 64, 111], ⟨179, true, (178399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 118, 121, 60, 119, 64, 54], ⟨679, true, (15049/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 46, 121, 10, 27, 15], ⟨356, false, (373457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 14, 122, 44, 18, 24], ⟨146, false, (373437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [98, 114, 82, 124, 61, 106], ⟨78, false, (142213/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [99, 115, 83, 125, 40, 23, 37], ⟨79, true, (13111/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [100, 116, 84, 126, 28, 26], ⟨157, true, (138647/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 17, 14, 126, 138, 137, 78], ⟨26, true, (135279/1000000)⟩⟩]
def state47 : List Endpoint := [⟨26, true, (135279/1000000)⟩, ⟨157, true, (138647/1000000)⟩, ⟨79, true, (13111/62500)⟩, ⟨78, false, (142213/250000)⟩, ⟨146, false, (373437/1000000)⟩, ⟨356, false, (373457/1000000)⟩, ⟨679, true, (15049/100000)⟩, ⟨179, true, (178399/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨26, true, (135279/1000000)⟩, ⟨157, true, (138647/1000000)⟩, ⟨79, true, (13111/62500)⟩, ⟨78, false, (142213/250000)⟩, ⟨146, false, (373437/1000000)⟩, ⟨356, false, (373457/1000000)⟩, ⟨679, true, (15049/100000)⟩, ⟨179, true, (178399/1000000)⟩, ⟨267, true, (21689/200000)⟩, ⟨16, true, (4603/40000)⟩, ⟨469, false, (617629/1000000)⟩, ⟨236, true, (4603/40000)⟩, ⟨568, false, (308771/500000)⟩, ⟨368, true, (151929/1000000)⟩, ⟨367, true, (138019/1000000)⟩, ⟨346, true, (37619/200000)⟩, ⟨169, true, (151927/1000000)⟩, ⟨167, true, (138023/1000000)⟩, ⟨156, true, (47031/250000)⟩, ⟨135, false, (84569/125000)⟩, ⟨145, false, (556867/1000000)⟩, ⟨134, false, (676457/1000000)⟩, ⟨13, true, (55831/500000)⟩, ⟨123, true, (55829/500000)⟩, ⟨59, true, (111413/1000000)⟩, ⟨248, true, (22281/200000)⟩, ⟨349, true, (411003/1000000)⟩, ⟨134, true, (443133/1000000)⟩, ⟨289, true, (14829/31250)⟩, ⟨128, true, (354387/1000000)⟩, ⟨259, true, (34227/100000)⟩, ⟨245, true, (397453/1000000)⟩, ⟨48, true, (171123/500000)⟩, ⟨45, true, (198793/500000)⟩, ⟨178, true, (45149/250000)⟩, ⟨257, true, (7667/62500)⟩, ⟨356, true, (82791/500000)⟩, ⟨28, true, (79699/500000)⟩, ⟨47, true, (122667/1000000)⟩, ⟨146, true, (165591/1000000)⟩, ⟨29, true, (159317/1000000)⟩, ⟨379, true, (36111/200000)⟩, ⟨246, true, (163401/1000000)⟩, ⟨56, true, (40863/250000)⟩, ⟨468, true, (78123/500000)⟩, ⟨359, true, (94689/500000)⟩, ⟨129, true, (142603/1000000)⟩, ⟨148, true, (189403/1000000)⟩, ⟨234, true, (55829/500000)⟩, ⟨15, true, (55831/500000)⟩, ⟨568, true, (343981/1000000)⟩, ⟨138, true, (167743/500000)⟩, ⟨358, true, (361809/1000000)⟩, ⟨239, true, (301051/1000000)⟩, ⟨18, true, (301051/1000000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 31, 32, 34, 35, 37, 39, 41, 42, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 62, 63, 64, 68, 69, 70, 74, 76, 77, 78, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 1, 82, 85, 97, 43, 9], ⟨67, true, (27113/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [21, 2, 83, 86, 90, 53, 52], ⟨378, true, (178389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [22, 3, 84, 87, 46, 52, 78], ⟨678, true, (75331/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [63, 10, 83, 85, 28, 32, 31], ⟨278, true, (5243/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [64, 11, 84, 86, 71, 50], ⟨279, false, (569013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [65, 12, 85, 87, 32, 31], ⟨347, true, (34637/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [66, 13, 86, 88, 66], ⟨479, false, (301937/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [17, 13, 87, 63, 55, 18, 60], ⟨237, true, (71861/500000)⟩⟩]
def state48 : List Endpoint := [⟨237, true, (71861/500000)⟩, ⟨479, false, (301937/1000000)⟩, ⟨347, true, (34637/250000)⟩, ⟨279, false, (569013/1000000)⟩, ⟨278, true, (5243/25000)⟩, ⟨678, true, (75331/500000)⟩, ⟨378, true, (178389/1000000)⟩, ⟨67, true, (27113/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [20, 5, 86, 65, 57, 17, 62], ⟨17, true, (143733/1000000)⟩⟩, ⟨.polynomial 55, [9, 8, 17], ⟨27, true, (22011/62500)⟩⟩, ⟨.polynomial 59, [48, 12, 90], ⟨49, true, (425443/1000000)⟩⟩, ⟨.polynomial 60, [20, 105, 87], ⟨18, true, (12043/40000)⟩⟩, ⟨.polynomial 61, [23, 102, 98], ⟨239, true, (12043/40000)⟩⟩, ⟨.polynomial 63, [48, 9, 91], ⟨258, true, (26587/62500)⟩⟩, ⟨.polynomial 88, [29, 101, 53], ⟨134, true, (223343/500000)⟩⟩, ⟨.polynomial 67, [9, 56, 95], ⟨349, true, (412103/1000000)⟩⟩]
def state49 : List Endpoint := [⟨349, true, (412103/1000000)⟩, ⟨134, true, (223343/500000)⟩, ⟨258, true, (26587/62500)⟩, ⟨239, true, (12043/40000)⟩, ⟨18, true, (12043/40000)⟩, ⟨49, true, (425443/1000000)⟩, ⟨27, true, (22011/62500)⟩, ⟨17, true, (143733/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 89, [52, 103, 34], ⟨135, true, (223353/500000)⟩⟩, ⟨.polynomial 68, [105, 15, 95], ⟨358, true, (364389/1000000)⟩⟩, ⟨.polynomial 68, [80, 106, 16], ⟨578, false, (301659/1000000)⟩⟩, ⟨.polynomial 69, [106, 32, 95], ⟨138, true, (337929/1000000)⟩⟩, ⟨.polynomial 70, [107, 106, 36], ⟨139, true, (337927/1000000)⟩⟩, ⟨.polynomial 72, [103, 101, 28], ⟨149, true, (364399/1000000)⟩⟩, ⟨.polynomial 73, [78, 102, 28], ⟨469, true, (346379/1000000)⟩⟩, ⟨.polynomial 74, [24, 101, 57], ⟨158, true, (412243/1000000)⟩⟩]
def state50 : List Endpoint := [⟨158, true, (412243/1000000)⟩, ⟨469, true, (346379/1000000)⟩, ⟨149, true, (364399/1000000)⟩, ⟨139, true, (337927/1000000)⟩, ⟨138, true, (337929/1000000)⟩, ⟨578, false, (301659/1000000)⟩, ⟨358, true, (364389/1000000)⟩, ⟨135, true, (223353/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [81, 102, 21], ⟨568, true, (346563/1000000)⟩⟩, ⟨.polynomial 3, [121, 120, 49, 13, 94], ⟨15, true, (55953/500000)⟩⟩, ⟨.polynomial 5, [119, 118, 13, 51, 90], ⟨234, true, (3497/31250)⟩⟩, ⟨.polynomial 7, [120, 72, 14, 9, 88], ⟨235, true, (92261/500000)⟩⟩, ⟨.polynomial 11, [13, 108, 12, 110, 88], ⟨347, true, (69651/500000)⟩⟩, ⟨.polynomial 15, [12, 107, 117, 5, 91], ⟨157, true, (69699/500000)⟩⟩, ⟨.polynomial 92, [18, 8, 125, 77, 88], ⟨14, true, (18453/100000)⟩⟩, ⟨.polynomial 16, [68, 13, 127, 124, 97], ⟨38, true, (146153/1000000)⟩⟩]
def state51 : List Endpoint := [⟨38, true, (146153/1000000)⟩, ⟨14, true, (18453/100000)⟩, ⟨157, true, (69699/500000)⟩, ⟨347, true, (69651/500000)⟩, ⟨235, true, (92261/500000)⟩, ⟨234, true, (3497/31250)⟩, ⟨15, true, (55953/500000)⟩, ⟨568, true, (346563/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨38, true, (146153/1000000)⟩, ⟨14, true, (18453/100000)⟩, ⟨157, true, (69699/500000)⟩, ⟨347, true, (69651/500000)⟩, ⟨235, true, (92261/500000)⟩, ⟨234, true, (3497/31250)⟩, ⟨15, true, (55953/500000)⟩, ⟨568, true, (346563/1000000)⟩, ⟨158, true, (412243/1000000)⟩, ⟨469, true, (346379/1000000)⟩, ⟨149, true, (364399/1000000)⟩, ⟨139, true, (337927/1000000)⟩, ⟨138, true, (337929/1000000)⟩, ⟨578, false, (301659/1000000)⟩, ⟨358, true, (364389/1000000)⟩, ⟨135, true, (223353/500000)⟩, ⟨349, true, (412103/1000000)⟩, ⟨134, true, (223343/500000)⟩, ⟨258, true, (26587/62500)⟩, ⟨239, true, (12043/40000)⟩, ⟨18, true, (12043/40000)⟩, ⟨49, true, (425443/1000000)⟩, ⟨27, true, (22011/62500)⟩, ⟨17, true, (143733/1000000)⟩, ⟨237, true, (71861/500000)⟩, ⟨479, false, (301937/1000000)⟩, ⟨279, false, (569013/1000000)⟩, ⟨678, true, (75331/500000)⟩, ⟨378, true, (178389/1000000)⟩, ⟨67, true, (27113/250000)⟩, ⟨26, true, (135279/1000000)⟩, ⟨78, false, (142213/250000)⟩, ⟨146, false, (373437/1000000)⟩, ⟨356, false, (373457/1000000)⟩, ⟨679, true, (15049/100000)⟩, ⟨267, true, (21689/200000)⟩, ⟨16, true, (4603/40000)⟩, ⟨236, true, (4603/40000)⟩, ⟨368, true, (151929/1000000)⟩, ⟨367, true, (138019/1000000)⟩, ⟨346, true, (37619/200000)⟩, ⟨167, true, (138023/1000000)⟩, ⟨156, true, (47031/250000)⟩, ⟨135, false, (84569/125000)⟩, ⟨134, false, (676457/1000000)⟩, ⟨13, true, (55831/500000)⟩, ⟨123, true, (55829/500000)⟩, ⟨259, true, (34227/100000)⟩, ⟨245, true, (397453/1000000)⟩, ⟨48, true, (171123/500000)⟩, ⟨45, true, (198793/500000)⟩, ⟨29, true, (159317/1000000)⟩, ⟨246, true, (163401/1000000)⟩, ⟨56, true, (40863/250000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 49, 50, 51, 53, 54, 55, 62, 63, 64, 65, 72, 74, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 107, [49, 8, 20, 83, 69], ⟨148, true, (96457/500000)⟩⟩, ⟨.polynomial 17, [52, 11, 95, 92, 71], ⟨129, true, (146113/1000000)⟩⟩, ⟨.polynomial 93, [21, 84, 49, 18, 68], ⟨359, true, (192871/1000000)⟩⟩, ⟨.polynomial 18, [93, 24, 92, 53, 50, 99, 77], ⟨569, true, (78531/500000)⟩⟩, ⟨.polynomial 94, [8, 97, 18, 34, 96, 57, 69], ⟨36, true, (97323/1000000)⟩⟩, ⟨.polynomial 95, [15, 0, 16, 101, 21, 41, 49], ⟨69, true, (168989/1000000)⟩⟩, ⟨.polynomial 21, [102, 24, 99, 54, 55, 96, 79], ⟨468, true, (78517/500000)⟩⟩, ⟨.polynomial 96, [8, 96, 17, 37, 101, 59, 77], ⟨126, true, (19463/200000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (19463/200000)⟩, ⟨468, true, (78517/500000)⟩, ⟨69, true, (168989/1000000)⟩, ⟨36, true, (97323/1000000)⟩, ⟨569, true, (78531/500000)⟩, ⟨359, true, (192871/1000000)⟩, ⟨129, true, (146113/1000000)⟩, ⟨148, true, (96457/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 97, [16, 45, 20, 98, 22, 0, 51], ⟨268, true, (21123/125000)⟩⟩, ⟨.polynomial 98, [59, 95, 63, 54, 105, 24, 53], ⟨56, true, (33079/200000)⟩⟩, ⟨.polynomial 99, [58, 96, 64, 56, 100, 27, 53], ⟨246, true, (165349/1000000)⟩⟩, ⟨.polynomial 25, [93, 35, 58, 14, 102, 98, 78], ⟨379, true, (18201/100000)⟩⟩, ⟨.polynomial 100, [109, 21, 10, 108, 106, 1, 44], ⟨29, true, (163827/1000000)⟩⟩, ⟨.polynomial 28, [19, 6, 21, 109, 33, 67, 82], ⟨146, true, (20803/125000)⟩⟩, ⟨.polynomial 29, [20, 94, 34, 98, 109, 95, 72], ⟨47, true, (122697/1000000)⟩⟩, ⟨.polynomial 101, [113, 22, 107, 5, 15, 105, 48], ⟨28, true, (32777/200000)⟩⟩]
def state53 : List Endpoint := [⟨28, true, (32777/200000)⟩, ⟨47, true, (122697/1000000)⟩, ⟨146, true, (20803/125000)⟩, ⟨29, true, (163827/1000000)⟩, ⟨379, true, (18201/100000)⟩, ⟨246, true, (165349/1000000)⟩, ⟨56, true, (33079/200000)⟩, ⟨268, true, (21123/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 79, [21, 12, 32, 106, 35, 70, 82], ⟨356, true, (41603/250000)⟩⟩, ⟨.polynomial 30, [22, 93, 108, 104, 36, 101, 79], ⟨257, true, (61351/500000)⟩⟩, ⟨.polynomial 31, [101, 41, 113, 99, 67, 20, 89], ⟨178, true, (91027/500000)⟩⟩, ⟨.polynomial 80, [97, 57, 30, 26, 16, 94, 62], ⟨689, true, (220499/1000000)⟩⟩, ⟨.polynomial 33, [15, 116, 60], ⟨34, true, (189209/500000)⟩⟩, ⟨.polynomial 108, [16, 11, 4], ⟨35, true, (42913/100000)⟩⟩, ⟨.polynomial 102, [17, 51, 61], ⟨37, true, (171897/500000)⟩⟩, ⟨.polynomial 34, [18, 17, 108], ⟨39, true, (22457/62500)⟩⟩]
def state54 : List Endpoint := [⟨39, true, (22457/62500)⟩, ⟨37, true, (171897/500000)⟩, ⟨35, true, (42913/100000)⟩, ⟨34, true, (189209/500000)⟩, ⟨689, true, (220499/1000000)⟩, ⟨178, true, (91027/500000)⟩, ⟨257, true, (61351/500000)⟩, ⟨356, true, (41603/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 36, [120, 117, 17], ⟨48, true, (171517/500000)⟩⟩, ⟨.polynomial 81, [118, 19, 5], ⟨89, true, (60311/125000)⟩⟩, ⟨.polynomial 109, [15, 18, 12], ⟨124, true, (13409/31250)⟩⟩, ⟨.polynomial 103, [117, 19, 69], ⟨125, true, (378439/1000000)⟩⟩, ⟨.polynomial 41, [118, 117, 24], ⟨259, true, (171531/500000)⟩⟩, ⟨.polynomial 104, [21, 64, 70], ⟨127, true, (343783/1000000)⟩⟩, ⟨.polynomial 43, [22, 21, 105], ⟨128, true, (359299/1000000)⟩⟩, ⟨.polynomial 82, [22, 120, 11], ⟨289, true, (482483/1000000)⟩⟩]
def state55 : List Endpoint := [⟨289, true, (482483/1000000)⟩, ⟨128, true, (359299/1000000)⟩, ⟨127, true, (343783/1000000)⟩, ⟨259, true, (171531/500000)⟩, ⟨125, true, (378439/1000000)⟩, ⟨124, true, (13409/31250)⟩, ⟨89, true, (60311/125000)⟩, ⟨48, true, (171517/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 44, [35, 119, 116], ⟨345, true, (162651/500000)⟩⟩, ⟨.polynomial 105, [73, 119, 19], ⟨134, true, (447519/1000000)⟩⟩, ⟨.polynomial 45, [37, 22, 113], ⟨349, true, (51789/125000)⟩⟩, ⟨.polynomial 106, [18, 121, 77], ⟨135, true, (27971/62500)⟩⟩, ⟨.polynomial 47, [120, 117, 38], ⟨145, true, (162699/500000)⟩⟩, ⟨.polynomial 49, [39, 114, 18], ⟨158, true, (103613/250000)⟩⟩, ⟨.polynomial 50, [13, 112], ⟨248, true, (55831/500000)⟩⟩, ⟨.polynomial 51, [10, 112], ⟨59, true, (111671/1000000)⟩⟩]
def state56 : List Endpoint := [⟨59, true, (111671/1000000)⟩, ⟨248, true, (55831/500000)⟩, ⟨158, true, (103613/250000)⟩, ⟨145, true, (162699/500000)⟩, ⟨135, true, (27971/62500)⟩, ⟨349, true, (51789/125000)⟩, ⟨134, true, (447519/1000000)⟩, ⟨345, true, (162651/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 85, [45], ⟨123, true, (3497/31250)⟩⟩, ⟨.polynomial 86, [47], ⟨13, true, (55953/500000)⟩⟩, ⟨.polynomial 87, [5], ⟨134, false, (337301/500000)⟩⟩, ⟨.polynomial 87, [9], ⟨145, false, (552481/1000000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (337349/500000)⟩⟩, ⟨.polynomial 52, [9], ⟨345, false, (34529/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [120, 35, 142, 76, 52, 18, 9], ⟨156, true, (94843/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [121, 36, 143, 77, 70, 17, 128], ⟨167, true, (69479/500000)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (69479/500000)⟩, ⟨156, true, (94843/500000)⟩, ⟨345, false, (34529/62500)⟩, ⟨135, false, (337349/500000)⟩, ⟨145, false, (552481/1000000)⟩, ⟨134, false, (337301/500000)⟩, ⟨13, true, (55953/500000)⟩, ⟨123, true, (3497/31250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨167, true, (69479/500000)⟩, ⟨156, true, (94843/500000)⟩, ⟨345, false, (34529/62500)⟩, ⟨135, false, (337349/500000)⟩, ⟨145, false, (552481/1000000)⟩, ⟨134, false, (337301/500000)⟩, ⟨13, true, (55953/500000)⟩, ⟨123, true, (3497/31250)⟩, ⟨59, true, (111671/1000000)⟩, ⟨248, true, (55831/500000)⟩, ⟨158, true, (103613/250000)⟩, ⟨145, true, (162699/500000)⟩, ⟨135, true, (27971/62500)⟩, ⟨349, true, (51789/125000)⟩, ⟨134, true, (447519/1000000)⟩, ⟨345, true, (162651/500000)⟩, ⟨289, true, (482483/1000000)⟩, ⟨128, true, (359299/1000000)⟩, ⟨259, true, (171531/500000)⟩, ⟨124, true, (13409/31250)⟩, ⟨89, true, (60311/125000)⟩, ⟨48, true, (171517/500000)⟩, ⟨39, true, (22457/62500)⟩, ⟨37, true, (171897/500000)⟩, ⟨35, true, (42913/100000)⟩, ⟨34, true, (189209/500000)⟩, ⟨689, true, (220499/1000000)⟩, ⟨178, true, (91027/500000)⟩, ⟨257, true, (61351/500000)⟩, ⟨356, true, (41603/250000)⟩, ⟨28, true, (32777/200000)⟩, ⟨47, true, (122697/1000000)⟩, ⟨146, true, (20803/125000)⟩, ⟨29, true, (163827/1000000)⟩, ⟨379, true, (18201/100000)⟩, ⟨246, true, (165349/1000000)⟩, ⟨56, true, (33079/200000)⟩, ⟨268, true, (21123/125000)⟩, ⟨468, true, (78517/500000)⟩, ⟨69, true, (168989/1000000)⟩, ⟨569, true, (78531/500000)⟩, ⟨359, true, (192871/1000000)⟩, ⟨129, true, (146113/1000000)⟩, ⟨148, true, (96457/500000)⟩, ⟨38, true, (146153/1000000)⟩, ⟨347, true, (69651/500000)⟩, ⟨234, true, (3497/31250)⟩, ⟨15, true, (55953/500000)⟩, ⟨568, true, (346563/1000000)⟩, ⟨469, true, (346379/1000000)⟩, ⟨149, true, (364399/1000000)⟩, ⟨139, true, (337927/1000000)⟩, ⟨138, true, (337929/1000000)⟩, ⟨578, false, (301659/1000000)⟩, ⟨358, true, (364389/1000000)⟩, ⟨239, true, (12043/40000)⟩, ⟨18, true, (12043/40000)⟩, ⟨27, true, (22011/62500)⟩, ⟨237, true, (71861/500000)⟩, ⟨479, false, (301937/1000000)⟩, ⟨279, false, (569013/1000000)⟩, ⟨678, true, (75331/500000)⟩, ⟨378, true, (178389/1000000)⟩, ⟨67, true, (27113/250000)⟩, ⟨26, true, (135279/1000000)⟩, ⟨78, false, (142213/250000)⟩, ⟨679, true, (15049/100000)⟩, ⟨267, true, (21689/200000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [88, 35, 110, 64, 108, 42, 50], ⟨169, true, (19171/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [88, 105, 37, 65, 26, 47, 16], ⟨346, true, (189663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [89, 106, 38, 66, 25, 60, 103], ⟨367, true, (1737/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [90, 107, 39, 67, 47, 109, 57], ⟨368, true, (153371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [69, 65, 111, 67, 87, 57], ⟨568, false, (153853/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [87, 31, 44, 112, 117, 111, 60], ⟨236, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [66, 72, 109, 73, 86, 65], ⟨469, false, (307771/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [84, 33, 110, 44, 118, 63, 115], ⟨16, true, (115077/1000000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (115077/1000000)⟩, ⟨469, false, (307771/500000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨568, false, (153853/250000)⟩, ⟨368, true, (153371/1000000)⟩, ⟨367, true, (1737/12500)⟩, ⟨346, true, (189663/1000000)⟩, ⟨169, true, (19171/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 106, 109, 53, 13, 11], ⟨137, false, (280553/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 107, 110, 54, 60, 59, 101], ⟨179, true, (44979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 108, 111, 55, 109, 59, 50], ⟨679, true, (75903/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [16, 43, 111, 9, 26, 14], ⟨356, false, (46299/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 112, 41, 17, 23], ⟨146, false, (2963/8000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [88, 104, 75, 114, 37, 122], ⟨57, true, (2848/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [89, 105, 76, 115, 58, 97], ⟨78, false, (568283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [90, 106, 77, 116, 37, 23, 35], ⟨79, true, (5301/25000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (5301/25000)⟩, ⟨78, false, (568283/1000000)⟩, ⟨57, true, (2848/15625)⟩, ⟨146, false, (2963/8000)⟩, ⟨356, false, (46299/125000)⟩, ⟨679, true, (75903/500000)⟩, ⟨179, true, (44979/250000)⟩, ⟨137, false, (280553/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [91, 107, 78, 117, 10, 120, 53], ⟨267, true, (54457/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [92, 108, 79, 118, 29, 27], ⟨157, true, (34973/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 18, 15, 118, 130, 129, 75], ⟨26, true, (33989/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [23, 1, 114, 117, 121, 73, 71], ⟨378, true, (22489/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 2, 115, 118, 58, 68, 109], ⟨678, true, (18987/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [94, 11, 114, 116, 131, 13, 60], ⟨67, true, (108907/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [95, 12, 115, 117, 41, 127], ⟨247, true, (91087/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [96, 13, 116, 118, 32, 40, 39], ⟨278, true, (211981/1000000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (211981/1000000)⟩, ⟨247, true, (91087/500000)⟩, ⟨67, true, (108907/1000000)⟩, ⟨678, true, (18987/125000)⟩, ⟨378, true, (22489/125000)⟩, ⟨26, true, (33989/250000)⟩, ⟨157, true, (34973/250000)⟩, ⟨267, true, (54457/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨278, true, (211981/1000000)⟩, ⟨247, true, (91087/500000)⟩, ⟨67, true, (108907/1000000)⟩, ⟨678, true, (18987/125000)⟩, ⟨378, true, (22489/125000)⟩, ⟨26, true, (33989/250000)⟩, ⟨157, true, (34973/250000)⟩, ⟨267, true, (54457/500000)⟩, ⟨79, true, (5301/25000)⟩, ⟨78, false, (568283/1000000)⟩, ⟨57, true, (2848/15625)⟩, ⟨146, false, (2963/8000)⟩, ⟨356, false, (46299/125000)⟩, ⟨679, true, (75903/500000)⟩, ⟨179, true, (44979/250000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨469, false, (307771/500000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨568, false, (153853/250000)⟩, ⟨368, true, (153371/1000000)⟩, ⟨367, true, (1737/12500)⟩, ⟨346, true, (189663/1000000)⟩, ⟨169, true, (19171/125000)⟩, ⟨167, true, (69479/500000)⟩, ⟨156, true, (94843/500000)⟩, ⟨135, false, (337349/500000)⟩, ⟨134, false, (337301/500000)⟩, ⟨13, true, (55953/500000)⟩, ⟨123, true, (3497/31250)⟩, ⟨59, true, (111671/1000000)⟩, ⟨248, true, (55831/500000)⟩, ⟨349, true, (51789/125000)⟩, ⟨134, true, (447519/1000000)⟩, ⟨259, true, (171531/500000)⟩, ⟨48, true, (171517/500000)⟩, ⟨178, true, (91027/500000)⟩, ⟨257, true, (61351/500000)⟩, ⟨356, true, (41603/250000)⟩, ⟨28, true, (32777/200000)⟩, ⟨47, true, (122697/1000000)⟩, ⟨146, true, (20803/125000)⟩, ⟨29, true, (163827/1000000)⟩, ⟨379, true, (18201/100000)⟩, ⟨246, true, (165349/1000000)⟩, ⟨56, true, (33079/200000)⟩, ⟨359, true, (192871/1000000)⟩, ⟨129, true, (146113/1000000)⟩, ⟨148, true, (96457/500000)⟩, ⟨234, true, (3497/31250)⟩, ⟨15, true, (55953/500000)⟩, ⟨239, true, (12043/40000)⟩, ⟨18, true, (12043/40000)⟩, ⟨456, true, (29879/100000)⟩, ⟨467, true, (102889/1000000)⟩, ⟨567, true, (102901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 37, 38, 42, 45, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 65, 66, 67, 70, 71, 79, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [57, 14, 77, 79, 64, 46], ⟨279, false, (142111/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [58, 15, 78, 80, 33, 32], ⟨347, true, (34949/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [59, 16, 79, 81, 59], ⟨479, false, (15021/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [19, 16, 80, 56, 51, 20, 53], ⟨237, true, (144003/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [22, 7, 79, 58, 53, 19, 55], ⟨17, true, (28803/200000)⟩⟩, ⟨.polynomial 55, [10, 7, 12], ⟨27, true, (353777/1000000)⟩⟩, ⟨.polynomial 110, [45, 16, 88], ⟨45, true, (397969/1000000)⟩⟩, ⟨.polynomial 59, [46, 15, 84], ⟨49, true, (427737/1000000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (427737/1000000)⟩, ⟨45, true, (397969/1000000)⟩, ⟨27, true, (353777/1000000)⟩, ⟨17, true, (28803/200000)⟩, ⟨237, true, (144003/1000000)⟩, ⟨479, false, (15021/50000)⟩, ⟨347, true, (34949/250000)⟩, ⟨279, false, (142111/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [23, 99, 81], ⟨18, true, (301077/1000000)⟩⟩, ⟨.polynomial 61, [26, 96, 92], ⟨239, true, (301077/1000000)⟩⟩, ⟨.polynomial 111, [11, 46, 92], ⟨245, true, (99469/250000)⟩⟩, ⟨.polynomial 63, [47, 11, 86], ⟨258, true, (427683/1000000)⟩⟩, ⟨.polynomial 88, [33, 96, 52], ⟨134, true, (449087/1000000)⟩⟩, ⟨.polynomial 67, [11, 55, 90], ⟨349, true, (207403/500000)⟩⟩, ⟨.polynomial 89, [51, 98, 38], ⟨135, true, (224549/500000)⟩⟩, ⟨.polynomial 68, [100, 19, 90], ⟨358, true, (45739/125000)⟩⟩]
def state62 : List Endpoint := [⟨358, true, (45739/125000)⟩, ⟨135, true, (224549/500000)⟩, ⟨349, true, (207403/500000)⟩, ⟨134, true, (449087/1000000)⟩, ⟨258, true, (427683/1000000)⟩, ⟨245, true, (99469/250000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 68, [75, 101, 20], ⟨578, false, (37517/125000)⟩⟩, ⟨.polynomial 69, [101, 36, 90], ⟨138, true, (339371/1000000)⟩⟩, ⟨.polynomial 70, [102, 101, 40], ⟨139, true, (42421/125000)⟩⟩, ⟨.polynomial 72, [98, 96, 33], ⟨149, true, (91479/250000)⟩⟩, ⟨.polynomial 73, [73, 97, 33], ⟨469, true, (69539/200000)⟩⟩, ⟨.polynomial 74, [27, 96, 56], ⟨158, true, (207473/500000)⟩⟩, ⟨.polynomial 75, [76, 97, 25], ⟨568, true, (347797/1000000)⟩⟩, ⟨.polynomial 3, [116, 115, 52, 14, 89], ⟨15, true, (22399/200000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (22399/200000)⟩, ⟨568, true, (347797/1000000)⟩, ⟨158, true, (207473/500000)⟩, ⟨469, true, (69539/200000)⟩, ⟨149, true, (91479/250000)⟩, ⟨139, true, (42421/125000)⟩, ⟨138, true, (339371/1000000)⟩, ⟨578, false, (37517/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 5, [114, 113, 14, 54, 85], ⟨234, true, (13999/125000)⟩⟩, ⟨.polynomial 7, [115, 70, 15, 9, 83], ⟨235, true, (92829/500000)⟩⟩, ⟨.polynomial 11, [13, 103, 12, 105, 83], ⟨347, true, (14013/100000)⟩⟩, ⟨.polynomial 15, [12, 102, 112, 5, 86], ⟨157, true, (5609/40000)⟩⟩, ⟨.polynomial 92, [19, 8, 120, 75, 83], ⟨14, true, (92833/500000)⟩⟩, ⟨.polynomial 16, [67, 13, 122, 119, 92], ⟨38, true, (148399/1000000)⟩⟩, ⟨.polynomial 107, [64, 8, 21, 111, 97], ⟨148, true, (194343/1000000)⟩⟩, ⟨.polynomial 17, [72, 11, 123, 120, 99], ⟨129, true, (9273/62500)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (9273/62500)⟩, ⟨148, true, (194343/1000000)⟩, ⟨38, true, (148399/1000000)⟩, ⟨14, true, (92833/500000)⟩, ⟨157, true, (5609/40000)⟩, ⟨347, true, (14013/100000)⟩, ⟨235, true, (92829/500000)⟩, ⟨234, true, (13999/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 93, [22, 112, 65, 18, 96], ⟨359, true, (194301/1000000)⟩⟩, ⟨.polynomial 18, [121, 25, 120, 26, 66, 127, 105], ⟨569, true, (157529/1000000)⟩⟩, ⟨.polynomial 94, [8, 125, 18, 39, 124, 78, 97], ⟨36, true, (19641/200000)⟩⟩, ⟨.polynomial 95, [15, 0, 16, 129, 21, 50, 61], ⟨69, true, (42703/250000)⟩⟩, ⟨.polynomial 21, [130, 24, 127, 25, 70, 124, 107], ⟨468, true, (78753/500000)⟩⟩, ⟨.polynomial 96, [8, 124, 17, 42, 129, 80, 105], ⟨126, true, (98197/1000000)⟩⟩, ⟨.polynomial 97, [16, 55, 20, 126, 22, 0, 63], ⟨268, true, (170807/1000000)⟩⟩, ⟨.polynomial 98, [32, 123, 91, 66, 133, 24, 65], ⟨56, true, (8317/50000)⟩⟩]
def state65 : List Endpoint := [⟨56, true, (8317/50000)⟩, ⟨268, true, (170807/1000000)⟩, ⟨126, true, (98197/1000000)⟩, ⟨468, true, (78753/500000)⟩, ⟨69, true, (42703/250000)⟩, ⟨36, true, (19641/200000)⟩, ⟨569, true, (157529/1000000)⟩, ⟨359, true, (194301/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨56, true, (8317/50000)⟩, ⟨268, true, (170807/1000000)⟩, ⟨126, true, (98197/1000000)⟩, ⟨468, true, (78753/500000)⟩, ⟨69, true, (42703/250000)⟩, ⟨36, true, (19641/200000)⟩, ⟨569, true, (157529/1000000)⟩, ⟨359, true, (194301/1000000)⟩, ⟨129, true, (9273/62500)⟩, ⟨148, true, (194343/1000000)⟩, ⟨38, true, (148399/1000000)⟩, ⟨157, true, (5609/40000)⟩, ⟨347, true, (14013/100000)⟩, ⟨234, true, (13999/125000)⟩, ⟨15, true, (22399/200000)⟩, ⟨568, true, (347797/1000000)⟩, ⟨158, true, (207473/500000)⟩, ⟨469, true, (69539/200000)⟩, ⟨149, true, (91479/250000)⟩, ⟨139, true, (42421/125000)⟩, ⟨138, true, (339371/1000000)⟩, ⟨578, false, (37517/125000)⟩, ⟨358, true, (45739/125000)⟩, ⟨349, true, (207403/500000)⟩, ⟨134, true, (449087/1000000)⟩, ⟨245, true, (99469/250000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨27, true, (353777/1000000)⟩, ⟨17, true, (28803/200000)⟩, ⟨237, true, (144003/1000000)⟩, ⟨479, false, (15021/50000)⟩, ⟨279, false, (142111/250000)⟩, ⟨247, true, (91087/500000)⟩, ⟨67, true, (108907/1000000)⟩, ⟨678, true, (18987/125000)⟩, ⟨378, true, (22489/125000)⟩, ⟨26, true, (33989/250000)⟩, ⟨267, true, (54457/500000)⟩, ⟨78, false, (568283/1000000)⟩, ⟨57, true, (2848/15625)⟩, ⟨146, false, (2963/8000)⟩, ⟨356, false, (46299/125000)⟩, ⟨679, true, (75903/500000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨368, true, (153371/1000000)⟩, ⟨367, true, (1737/12500)⟩, ⟨346, true, (189663/1000000)⟩, ⟨167, true, (69479/500000)⟩, ⟨156, true, (94843/500000)⟩, ⟨135, false, (337349/500000)⟩, ⟨123, true, (3497/31250)⟩, ⟨259, true, (171531/500000)⟩, ⟨48, true, (171517/500000)⟩, ⟨456, true, (29879/100000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 57, 59, 60, 61, 63, 64, 65, 68, 73, 74, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 99, [25, 85, 55, 52, 89, 24, 51], ⟨246, true, (166301/1000000)⟩⟩, ⟨.polynomial 25, [82, 31, 54, 13, 91, 87, 67], ⟨379, true, (182619/1000000)⟩⟩, ⟨.polynomial 100, [98, 19, 10, 97, 95, 1, 43], ⟨29, true, (166317/1000000)⟩⟩, ⟨.polynomial 28, [17, 6, 19, 98, 30, 58, 71], ⟨146, true, (166787/1000000)⟩⟩, ⟨.polynomial 29, [18, 83, 31, 87, 98, 84, 61], ⟨47, true, (122707/1000000)⟩⟩, ⟨.polynomial 101, [102, 20, 96, 5, 15, 94, 47], ⟨28, true, (166353/1000000)⟩⟩, ⟨.polynomial 79, [19, 12, 29, 95, 32, 61, 71], ⟨356, true, (6671/40000)⟩⟩, ⟨.polynomial 30, [20, 82, 97, 93, 33, 90, 68], ⟨257, true, (15339/125000)⟩⟩]
def state66 : List Endpoint := [⟨257, true, (15339/125000)⟩, ⟨356, true, (6671/40000)⟩, ⟨28, true, (166353/1000000)⟩, ⟨47, true, (122707/1000000)⟩, ⟨146, true, (166787/1000000)⟩, ⟨29, true, (166317/1000000)⟩, ⟨379, true, (182619/1000000)⟩, ⟨246, true, (166301/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 31, [90, 37, 102, 88, 62, 19, 78], ⟨178, true, (91331/500000)⟩⟩, ⟨.polynomial 80, [86, 55, 28, 24, 16, 83, 60], ⟨689, true, (111431/500000)⟩⟩, ⟨.polynomial 33, [15, 105, 58], ⟨34, true, (95217/250000)⟩⟩, ⟨.polynomial 108, [16, 11, 4], ⟨35, true, (10783/25000)⟩⟩, ⟨.polynomial 102, [17, 46, 59], ⟨37, true, (43259/125000)⟩⟩, ⟨.polynomial 34, [18, 17, 97], ⟨39, true, (362017/1000000)⟩⟩, ⟨.polynomial 36, [109, 106, 17], ⟨48, true, (171753/500000)⟩⟩, ⟨.polynomial 81, [107, 19, 5], ⟨89, true, (243337/500000)⟩⟩]
def state67 : List Endpoint := [⟨89, true, (243337/500000)⟩, ⟨48, true, (171753/500000)⟩, ⟨39, true, (362017/1000000)⟩, ⟨37, true, (43259/125000)⟩, ⟨35, true, (10783/25000)⟩, ⟨34, true, (95217/250000)⟩, ⟨689, true, (111431/500000)⟩, ⟨178, true, (91331/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 109, [15, 18, 12], ⟨124, true, (86257/200000)⟩⟩, ⟨.polynomial 103, [106, 19, 67], ⟨125, true, (380883/1000000)⟩⟩, ⟨.polynomial 41, [107, 106, 24], ⟨259, true, (343529/1000000)⟩⟩, ⟨.polynomial 104, [21, 57, 68], ⟨127, true, (346069/1000000)⟩⟩, ⟨.polynomial 43, [22, 21, 94], ⟨128, true, (90501/250000)⟩⟩, ⟨.polynomial 82, [22, 109, 11], ⟨289, true, (486669/1000000)⟩⟩, ⟨.polynomial 44, [34, 108, 105], ⟨345, true, (32613/100000)⟩⟩, ⟨.polynomial 105, [71, 108, 19], ⟨134, true, (8989/20000)⟩⟩]
def state68 : List Endpoint := [⟨134, true, (8989/20000)⟩, ⟨345, true, (32613/100000)⟩, ⟨289, true, (486669/1000000)⟩, ⟨128, true, (90501/250000)⟩, ⟨127, true, (346069/1000000)⟩, ⟨259, true, (343529/1000000)⟩, ⟨125, true, (380883/1000000)⟩, ⟨124, true, (86257/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 45, [36, 22, 102], ⟨349, true, (415749/1000000)⟩⟩, ⟨.polynomial 106, [18, 110, 75], ⟨135, true, (449461/1000000)⟩⟩, ⟨.polynomial 47, [109, 106, 37], ⟨145, true, (13049/40000)⟩⟩, ⟨.polynomial 49, [38, 103, 18], ⟨158, true, (415887/1000000)⟩⟩, ⟨.polynomial 50, [13, 101], ⟨248, true, (22363/200000)⟩⟩, ⟨.polynomial 51, [10, 101], ⟨59, true, (111823/1000000)⟩⟩, ⟨.polynomial 85, [43], ⟨123, true, (13999/125000)⟩⟩, ⟨.polynomial 86, [45], ⟨13, true, (22399/200000)⟩⟩]
def state69 : List Endpoint := [⟨13, true, (22399/200000)⟩, ⟨123, true, (13999/125000)⟩, ⟨59, true, (111823/1000000)⟩, ⟨248, true, (22363/200000)⟩, ⟨158, true, (415887/1000000)⟩, ⟨145, true, (13049/40000)⟩, ⟨135, true, (449461/1000000)⟩, ⟨349, true, (415749/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 87, [5], ⟨134, false, (26951/40000)⟩⟩, ⟨.polynomial 87, [9], ⟨145, false, (11011/20000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (67387/100000)⟩⟩, ⟨.polynomial 52, [9], ⟨345, false, (550539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [109, 35, 131, 73, 50, 18, 9], ⟨156, true, (190447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [110, 36, 132, 74, 66, 17, 117], ⟨167, true, (34851/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [111, 37, 133, 75, 131, 46, 56], ⟨169, true, (154237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [111, 128, 39, 76, 28, 52, 16], ⟨346, true, (7617/40000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (7617/40000)⟩, ⟨169, true, (154237/1000000)⟩, ⟨167, true, (34851/250000)⟩, ⟨156, true, (190447/1000000)⟩, ⟨345, false, (550539/1000000)⟩, ⟨135, false, (67387/100000)⟩, ⟨145, false, (11011/20000)⟩, ⟨134, false, (26951/40000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [112, 129, 40, 77, 27, 70, 126], ⟨367, true, (27881/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [113, 130, 41, 78, 51, 132, 63], ⟨368, true, (482/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [113, 126, 46, 47, 82, 128, 117], ⟨567, true, (102941/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [82, 78, 135, 77, 111, 64], ⟨568, false, (3071/5000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [107, 118, 45, 46, 77, 124, 123], ⟨467, true, (102933/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [77, 88, 133, 83, 110, 76], ⟨469, false, (61431/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 129, 132, 58, 13, 11], ⟨137, false, (560021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 130, 133, 59, 66, 65, 124], ⟨179, true, (2259/12500)⟩⟩]
def state71 : List Endpoint := [⟨179, true, (2259/12500)⟩, ⟨137, false, (560021/1000000)⟩, ⟨469, false, (61431/100000)⟩, ⟨467, true, (102933/1000000)⟩, ⟨568, false, (3071/5000)⟩, ⟨567, true, (102941/1000000)⟩, ⟨368, true, (482/3125)⟩, ⟨367, true, (27881/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨179, true, (2259/12500)⟩, ⟨137, false, (560021/1000000)⟩, ⟨469, false, (61431/100000)⟩, ⟨467, true, (102933/1000000)⟩, ⟨568, false, (3071/5000)⟩, ⟨567, true, (102941/1000000)⟩, ⟨368, true, (482/3125)⟩, ⟨367, true, (27881/200000)⟩, ⟨346, true, (7617/40000)⟩, ⟨169, true, (154237/1000000)⟩, ⟨167, true, (34851/250000)⟩, ⟨156, true, (190447/1000000)⟩, ⟨345, false, (550539/1000000)⟩, ⟨135, false, (67387/100000)⟩, ⟨145, false, (11011/20000)⟩, ⟨134, false, (26951/40000)⟩, ⟨13, true, (22399/200000)⟩, ⟨123, true, (13999/125000)⟩, ⟨59, true, (111823/1000000)⟩, ⟨248, true, (22363/200000)⟩, ⟨158, true, (415887/1000000)⟩, ⟨145, true, (13049/40000)⟩, ⟨135, true, (449461/1000000)⟩, ⟨349, true, (415749/1000000)⟩, ⟨134, true, (8989/20000)⟩, ⟨345, true, (32613/100000)⟩, ⟨289, true, (486669/1000000)⟩, ⟨128, true, (90501/250000)⟩, ⟨259, true, (343529/1000000)⟩, ⟨124, true, (86257/200000)⟩, ⟨89, true, (243337/500000)⟩, ⟨48, true, (171753/500000)⟩, ⟨39, true, (362017/1000000)⟩, ⟨35, true, (10783/25000)⟩, ⟨178, true, (91331/500000)⟩, ⟨257, true, (15339/125000)⟩, ⟨356, true, (6671/40000)⟩, ⟨28, true, (166353/1000000)⟩, ⟨47, true, (122707/1000000)⟩, ⟨146, true, (166787/1000000)⟩, ⟨29, true, (166317/1000000)⟩, ⟨379, true, (182619/1000000)⟩, ⟨246, true, (166301/1000000)⟩, ⟨56, true, (8317/50000)⟩, ⟨268, true, (170807/1000000)⟩, ⟨468, true, (78753/500000)⟩, ⟨69, true, (42703/250000)⟩, ⟨569, true, (157529/1000000)⟩, ⟨359, true, (194301/1000000)⟩, ⟨129, true, (9273/62500)⟩, ⟨148, true, (194343/1000000)⟩, ⟨38, true, (148399/1000000)⟩, ⟨347, true, (14013/100000)⟩, ⟨234, true, (13999/125000)⟩, ⟨15, true, (22399/200000)⟩, ⟨568, true, (347797/1000000)⟩, ⟨469, true, (69539/200000)⟩, ⟨138, true, (339371/1000000)⟩, ⟨358, true, (45739/125000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨27, true, (353777/1000000)⟩, ⟨378, true, (22489/125000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 68, 70, 74, 75, 76, 84, 92, 93, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 92, 95, 52, 93, 56, 47], ⟨679, true, (152449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [16, 40, 95, 9, 26, 14], ⟨356, false, (46129/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 96, 38, 17, 23], ⟨146, false, (73803/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [72, 88, 65, 98, 36, 106], ⟨57, true, (45657/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [73, 89, 66, 99, 55, 81], ⟨78, false, (283959/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [74, 90, 67, 100, 37, 23, 35], ⟨79, true, (213261/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [75, 91, 68, 101, 70, 104, 50], ⟨267, true, (10921/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [76, 92, 69, 102, 29, 27], ⟨157, true, (140437/1000000)⟩⟩]
def state72 : List Endpoint := [⟨157, true, (140437/1000000)⟩, ⟨267, true, (10921/100000)⟩, ⟨79, true, (213261/1000000)⟩, ⟨78, false, (283959/500000)⟩, ⟨57, true, (45657/250000)⟩, ⟨146, false, (73803/200000)⟩, ⟨356, false, (46129/125000)⟩, ⟨679, true, (152449/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 18, 15, 102, 114, 113, 69], ⟨26, true, (27261/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [23, 1, 98, 101, 105, 67, 66], ⟨378, true, (90359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 2, 99, 102, 55, 65, 93], ⟨678, true, (30499/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [78, 11, 98, 100, 115, 74, 57], ⟨67, true, (54601/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [79, 12, 99, 101, 41, 111], ⟨247, true, (18253/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [80, 13, 100, 102, 32, 40, 39], ⟨278, true, (106601/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [81, 14, 101, 103, 88, 63], ⟨279, false, (284039/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [82, 15, 102, 104, 39, 38], ⟨347, true, (70171/500000)⟩⟩]
def state73 : List Endpoint := [⟨347, true, (70171/500000)⟩, ⟨279, false, (284039/500000)⟩, ⟨278, true, (106601/500000)⟩, ⟨247, true, (18253/100000)⟩, ⟨67, true, (54601/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨378, true, (90359/500000)⟩, ⟨26, true, (27261/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [83, 16, 103, 105, 83], ⟨479, false, (9363/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [19, 16, 104, 20, 70, 81, 76], ⟨237, true, (144141/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [22, 7, 103, 23, 72, 81, 78], ⟨17, true, (18019/125000)⟩⟩, ⟨.polynomial 55, [10, 7, 12], ⟨27, true, (354717/1000000)⟩⟩, ⟨.polynomial 110, [58, 16, 112], ⟨45, true, (79667/200000)⟩⟩, ⟨.polynomial 59, [59, 15, 108], ⟨49, true, (53621/125000)⟩⟩, ⟨.polynomial 111, [9, 57, 114], ⟨245, true, (199121/500000)⟩⟩, ⟨.polynomial 63, [58, 9, 108], ⟨258, true, (214457/500000)⟩⟩]
def state74 : List Endpoint := [⟨258, true, (214457/500000)⟩, ⟨245, true, (199121/500000)⟩, ⟨49, true, (53621/125000)⟩, ⟨45, true, (79667/200000)⟩, ⟨27, true, (354717/1000000)⟩, ⟨17, true, (18019/125000)⟩, ⟨237, true, (144141/1000000)⟩, ⟨479, false, (9363/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨258, true, (214457/500000)⟩, ⟨245, true, (199121/500000)⟩, ⟨49, true, (53621/125000)⟩, ⟨45, true, (79667/200000)⟩, ⟨27, true, (354717/1000000)⟩, ⟨17, true, (18019/125000)⟩, ⟨237, true, (144141/1000000)⟩, ⟨479, false, (9363/31250)⟩, ⟨347, true, (70171/500000)⟩, ⟨279, false, (284039/500000)⟩, ⟨247, true, (18253/100000)⟩, ⟨67, true, (54601/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨378, true, (90359/500000)⟩, ⟨26, true, (27261/200000)⟩, ⟨157, true, (140437/1000000)⟩, ⟨267, true, (10921/100000)⟩, ⟨78, false, (283959/500000)⟩, ⟨57, true, (45657/250000)⟩, ⟨146, false, (73803/200000)⟩, ⟨356, false, (46129/125000)⟩, ⟨679, true, (152449/1000000)⟩, ⟨179, true, (2259/12500)⟩, ⟨467, true, (102933/1000000)⟩, ⟨567, true, (102941/1000000)⟩, ⟨368, true, (482/3125)⟩, ⟨367, true, (27881/200000)⟩, ⟨346, true, (7617/40000)⟩, ⟨169, true, (154237/1000000)⟩, ⟨167, true, (34851/250000)⟩, ⟨156, true, (190447/1000000)⟩, ⟨135, false, (67387/100000)⟩, ⟨134, false, (26951/40000)⟩, ⟨13, true, (22399/200000)⟩, ⟨123, true, (13999/125000)⟩, ⟨59, true, (111823/1000000)⟩, ⟨248, true, (22363/200000)⟩, ⟨259, true, (343529/1000000)⟩, ⟨48, true, (171753/500000)⟩, ⟨178, true, (91331/500000)⟩, ⟨356, true, (6671/40000)⟩, ⟨28, true, (166353/1000000)⟩, ⟨146, true, (166787/1000000)⟩, ⟨29, true, (166317/1000000)⟩, ⟨379, true, (182619/1000000)⟩, ⟨246, true, (166301/1000000)⟩, ⟨56, true, (8317/50000)⟩, ⟨359, true, (194301/1000000)⟩, ⟨148, true, (194343/1000000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 52, 55, 58, 60, 61, 63, 64, 65, 66, 67, 72, 74, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 88, [27, 82, 42], ⟨134, true, (112553/250000)⟩⟩, ⟨.polynomial 67, [9, 45, 76], ⟨349, true, (415961/1000000)⟩⟩, ⟨.polynomial 89, [42, 84, 32], ⟨135, true, (225111/500000)⟩⟩, ⟨.polynomial 68, [86, 16, 76], ⟨358, true, (183359/500000)⟩⟩, ⟨.polynomial 68, [61, 87, 17], ⟨578, false, (29933/100000)⟩⟩, ⟨.polynomial 69, [87, 30, 76], ⟨138, true, (4253/12500)⟩⟩, ⟨.polynomial 70, [88, 87, 34], ⟨139, true, (340237/1000000)⟩⟩, ⟨.polynomial 71, [87, 30, 31], ⟨456, true, (149437/500000)⟩⟩]
def state75 : List Endpoint := [⟨456, true, (149437/500000)⟩, ⟨139, true, (340237/1000000)⟩, ⟨138, true, (4253/12500)⟩, ⟨578, false, (29933/100000)⟩, ⟨358, true, (183359/500000)⟩, ⟨135, true, (225111/500000)⟩, ⟨349, true, (415961/1000000)⟩, ⟨134, true, (112553/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [85, 83, 30], ⟨149, true, (1146/3125)⟩⟩, ⟨.polynomial 73, [32, 84, 30], ⟨469, true, (174191/500000)⟩⟩, ⟨.polynomial 74, [25, 83, 49], ⟨158, true, (416099/1000000)⟩⟩, ⟨.polynomial 75, [35, 84, 23], ⟨568, true, (87109/250000)⟩⟩, ⟨.polynomial 3, [103, 102, 47, 62, 76], ⟨15, true, (112047/1000000)⟩⟩, ⟨.polynomial 5, [101, 100, 62, 49, 72], ⟨234, true, (22409/200000)⟩⟩, ⟨.polynomial 7, [102, 61, 63, 10, 70], ⟨235, true, (186203/1000000)⟩⟩, ⟨.polynomial 11, [14, 90, 13, 92, 70], ⟨347, true, (281/2000)⟩⟩]
def state76 : List Endpoint := [⟨347, true, (281/2000)⟩, ⟨235, true, (186203/1000000)⟩, ⟨234, true, (22409/200000)⟩, ⟨15, true, (112047/1000000)⟩, ⟨568, true, (87109/250000)⟩, ⟨158, true, (416099/1000000)⟩, ⟨469, true, (174191/500000)⟩, ⟨149, true, (1146/3125)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 15, [13, 89, 99, 5, 73], ⟨157, true, (28119/200000)⟩⟩, ⟨.polynomial 92, [67, 8, 107, 65, 70], ⟨14, true, (186209/1000000)⟩⟩, ⟨.polynomial 16, [59, 14, 109, 106, 79], ⟨38, true, (29927/200000)⟩⟩, ⟨.polynomial 107, [57, 8, 69, 98, 84], ⟨148, true, (97509/500000)⟩⟩, ⟨.polynomial 17, [63, 11, 110, 107, 86], ⟨129, true, (149613/1000000)⟩⟩, ⟨.polynomial 93, [70, 99, 58, 19, 83], ⟨359, true, (7799/40000)⟩⟩, ⟨.polynomial 18, [108, 24, 107, 25, 59, 114, 92], ⟨569, true, (157807/1000000)⟩⟩, ⟨.polynomial 94, [8, 112, 19, 37, 111, 69, 84], ⟨36, true, (98653/1000000)⟩⟩]
def state77 : List Endpoint := [⟨36, true, (98653/1000000)⟩, ⟨569, true, (157807/1000000)⟩, ⟨359, true, (7799/40000)⟩, ⟨129, true, (149613/1000000)⟩, ⟨148, true, (97509/500000)⟩, ⟨38, true, (29927/200000)⟩, ⟨14, true, (186209/1000000)⟩, ⟨157, true, (28119/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 95, [15, 0, 17, 116, 22, 75, 56], ⟨69, true, (1717/10000)⟩⟩, ⟨.polynomial 21, [117, 25, 114, 26, 63, 111, 94], ⟨468, true, (19723/125000)⟩⟩, ⟨.polynomial 96, [8, 111, 17, 40, 116, 71, 92], ⟨126, true, (49323/500000)⟩⟩, ⟨.polynomial 97, [16, 79, 21, 113, 23, 0, 58], ⟨268, true, (10731/62500)⟩⟩, ⟨.polynomial 98, [31, 110, 20, 61, 120, 25, 60], ⟨56, true, (166803/1000000)⟩⟩, ⟨.polynomial 99, [30, 111, 21, 63, 115, 28, 60], ⟨246, true, (41691/250000)⟩⟩, ⟨.polynomial 25, [108, 36, 67, 14, 117, 113, 93], ⟨379, true, (182917/1000000)⟩⟩, ⟨.polynomial 100, [124, 21, 10, 123, 121, 1, 50], ⟨29, true, (83767/500000)⟩⟩]
def state78 : List Endpoint := [⟨29, true, (83767/500000)⟩, ⟨379, true, (182917/1000000)⟩, ⟨246, true, (41691/250000)⟩, ⟨56, true, (166803/1000000)⟩, ⟨268, true, (10731/62500)⟩, ⟨126, true, (49323/500000)⟩, ⟨468, true, (19723/125000)⟩, ⟨69, true, (1717/10000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 28, [19, 6, 21, 124, 82, 24, 97], ⟨146, true, (20873/125000)⟩⟩, ⟨.polynomial 29, [20, 109, 83, 113, 124, 110, 87], ⟨47, true, (15339/125000)⟩⟩, ⟨.polynomial 101, [128, 22, 122, 5, 15, 120, 54], ⟨28, true, (33511/200000)⟩⟩, ⟨.polynomial 79, [21, 12, 33, 121, 84, 27, 97], ⟨356, true, (166971/1000000)⟩⟩, ⟨.polynomial 30, [22, 108, 123, 119, 85, 116, 94], ⟨257, true, (122717/1000000)⟩⟩, ⟨.polynomial 31, [116, 42, 128, 114, 75, 20, 104], ⟨178, true, (182961/1000000)⟩⟩, ⟨.polynomial 112, [18, 119, 32, 28, 122, 66, 70], ⟨689, true, (224131/1000000)⟩⟩, ⟨.polynomial 33, [15, 131, 66], ⟨34, true, (191039/500000)⟩⟩]
def state79 : List Endpoint := [⟨34, true, (191039/500000)⟩, ⟨689, true, (224131/1000000)⟩, ⟨178, true, (182961/1000000)⟩, ⟨257, true, (122717/1000000)⟩, ⟨356, true, (166971/1000000)⟩, ⟨28, true, (33511/200000)⟩, ⟨47, true, (15339/125000)⟩, ⟨146, true, (20873/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨34, true, (191039/500000)⟩, ⟨689, true, (224131/1000000)⟩, ⟨178, true, (182961/1000000)⟩, ⟨257, true, (122717/1000000)⟩, ⟨356, true, (166971/1000000)⟩, ⟨28, true, (33511/200000)⟩, ⟨47, true, (15339/125000)⟩, ⟨146, true, (20873/125000)⟩, ⟨29, true, (83767/500000)⟩, ⟨379, true, (182917/1000000)⟩, ⟨246, true, (41691/250000)⟩, ⟨56, true, (166803/1000000)⟩, ⟨268, true, (10731/62500)⟩, ⟨126, true, (49323/500000)⟩, ⟨468, true, (19723/125000)⟩, ⟨69, true, (1717/10000)⟩, ⟨36, true, (98653/1000000)⟩, ⟨569, true, (157807/1000000)⟩, ⟨359, true, (7799/40000)⟩, ⟨129, true, (149613/1000000)⟩, ⟨148, true, (97509/500000)⟩, ⟨38, true, (29927/200000)⟩, ⟨157, true, (28119/200000)⟩, ⟨347, true, (281/2000)⟩, ⟨234, true, (22409/200000)⟩, ⟨15, true, (112047/1000000)⟩, ⟨568, true, (87109/250000)⟩, ⟨469, true, (174191/500000)⟩, ⟨149, true, (1146/3125)⟩, ⟨139, true, (340237/1000000)⟩, ⟨138, true, (4253/12500)⟩, ⟨578, false, (29933/100000)⟩, ⟨358, true, (183359/500000)⟩, ⟨27, true, (354717/1000000)⟩, ⟨17, true, (18019/125000)⟩, ⟨237, true, (144141/1000000)⟩, ⟨479, false, (9363/31250)⟩, ⟨279, false, (284039/500000)⟩, ⟨247, true, (18253/100000)⟩, ⟨67, true, (54601/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨378, true, (90359/500000)⟩, ⟨26, true, (27261/200000)⟩, ⟨267, true, (10921/100000)⟩, ⟨78, false, (283959/500000)⟩, ⟨57, true, (45657/250000)⟩, ⟨679, true, (152449/1000000)⟩, ⟨367, true, (27881/200000)⟩, ⟨346, true, (7617/40000)⟩, ⟨167, true, (34851/250000)⟩, ⟨156, true, (190447/1000000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 36, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 61, 66, 67, 69, 70, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 108, [16, 11, 4], ⟨35, true, (432427/1000000)⟩⟩, ⟨.polynomial 102, [17, 40, 48], ⟨37, true, (17363/50000)⟩⟩, ⟨.polynomial 34, [18, 17, 85], ⟨39, true, (363353/1000000)⟩⟩, ⟨.polynomial 36, [97, 94, 17], ⟨48, true, (42973/125000)⟩⟩, ⟨.polynomial 81, [95, 19, 5], ⟨89, true, (488831/1000000)⟩⟩, ⟨.polynomial 109, [15, 18, 12], ⟨124, true, (216197/500000)⟩⟩, ⟨.polynomial 103, [94, 19, 56], ⟨125, true, (382093/1000000)⟩⟩, ⟨.polynomial 41, [95, 94, 24], ⟨259, true, (343807/1000000)⟩⟩]
def state80 : List Endpoint := [⟨259, true, (343807/1000000)⟩, ⟨125, true, (382093/1000000)⟩, ⟨124, true, (216197/500000)⟩, ⟨89, true, (488831/1000000)⟩, ⟨48, true, (42973/125000)⟩, ⟨39, true, (363353/1000000)⟩, ⟨37, true, (17363/50000)⟩, ⟨35, true, (432427/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 104, [21, 51, 57], ⟨127, true, (17363/50000)⟩⟩, ⟨.polynomial 43, [22, 21, 82], ⟨128, true, (181671/500000)⟩⟩, ⟨.polynomial 82, [22, 97, 11], ⟨289, true, (488827/1000000)⟩⟩, ⟨.polynomial 44, [34, 96, 93], ⟨345, true, (653/2000)⟩⟩, ⟨.polynomial 105, [60, 96, 19], ⟨134, true, (450409/1000000)⟩⟩, ⟨.polynomial 45, [36, 22, 90], ⟨349, true, (416417/1000000)⟩⟩, ⟨.polynomial 106, [18, 98, 64], ⟨135, true, (225209/500000)⟩⟩, ⟨.polynomial 47, [97, 94, 37], ⟨145, true, (65319/200000)⟩⟩]
def state81 : List Endpoint := [⟨145, true, (65319/200000)⟩, ⟨135, true, (225209/500000)⟩, ⟨349, true, (416417/1000000)⟩, ⟨134, true, (450409/1000000)⟩, ⟨345, true, (653/2000)⟩, ⟨289, true, (488827/1000000)⟩, ⟨128, true, (181671/500000)⟩, ⟨127, true, (17363/50000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 49, [38, 91, 18], ⟨158, true, (104139/250000)⟩⟩, ⟨.polynomial 50, [13, 89], ⟨248, true, (55953/500000)⟩⟩, ⟨.polynomial 51, [10, 89], ⟨59, true, (111913/1000000)⟩⟩, ⟨.polynomial 85, [43], ⟨123, true, (22409/200000)⟩⟩, ⟨.polynomial 86, [45], ⟨13, true, (112047/1000000)⟩⟩, ⟨.polynomial 87, [5], ⟨134, false, (134681/200000)⟩⟩, ⟨.polynomial 87, [9], ⟨145, false, (549591/1000000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (1347/2000)⟩⟩]
def state82 : List Endpoint := [⟨135, false, (1347/2000)⟩, ⟨145, false, (549591/1000000)⟩, ⟨134, false, (134681/200000)⟩, ⟨13, true, (112047/1000000)⟩, ⟨123, true, (22409/200000)⟩, ⟨59, true, (111913/1000000)⟩, ⟨248, true, (55953/500000)⟩, ⟨158, true, (104139/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 52, [9], ⟨345, false, (274791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [97, 35, 119, 67, 50, 18, 9], ⟨156, true, (190827/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [98, 36, 120, 68, 60, 17, 105], ⟨167, true, (8727/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [99, 37, 121, 69, 119, 46, 55], ⟨169, true, (77351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [99, 116, 39, 70, 28, 52, 16], ⟨346, true, (47701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [100, 117, 40, 71, 27, 64, 114], ⟨367, true, (8727/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [101, 118, 41, 72, 51, 120, 62], ⟨368, true, (9669/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [101, 114, 46, 47, 76, 116, 105], ⟨567, true, (5149/50000)⟩⟩]
def state83 : List Endpoint := [⟨567, true, (5149/50000)⟩, ⟨368, true, (9669/62500)⟩, ⟨367, true, (8727/62500)⟩, ⟨346, true, (47701/250000)⟩, ⟨169, true, (77351/500000)⟩, ⟨167, true, (8727/62500)⟩, ⟨156, true, (190827/1000000)⟩, ⟨345, false, (274791/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [76, 72, 123, 71, 99, 63], ⟨568, false, (153361/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [95, 106, 45, 46, 71, 112, 111], ⟨467, true, (102973/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [71, 80, 121, 77, 98, 70], ⟨469, false, (613553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 117, 120, 58, 13, 11], ⟨137, false, (111903/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 118, 121, 59, 65, 64, 112], ⟨179, true, (45289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 119, 122, 60, 120, 64, 54], ⟨679, true, (152783/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [97, 113, 79, 123, 37, 131], ⟨57, true, (182807/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [98, 114, 80, 124, 60, 106], ⟨78, false, (283859/500000)⟩⟩]
def state84 : List Endpoint := [⟨78, false, (283859/500000)⟩, ⟨57, true, (182807/1000000)⟩, ⟨679, true, (152783/1000000)⟩, ⟨179, true, (45289/250000)⟩, ⟨137, false, (111903/200000)⟩, ⟨469, false, (613553/1000000)⟩, ⟨467, true, (102973/1000000)⟩, ⟨568, false, (153361/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, false, (283859/500000)⟩, ⟨57, true, (182807/1000000)⟩, ⟨679, true, (152783/1000000)⟩, ⟨179, true, (45289/250000)⟩, ⟨137, false, (111903/200000)⟩, ⟨469, false, (613553/1000000)⟩, ⟨467, true, (102973/1000000)⟩, ⟨568, false, (153361/250000)⟩, ⟨567, true, (5149/50000)⟩, ⟨368, true, (9669/62500)⟩, ⟨367, true, (8727/62500)⟩, ⟨346, true, (47701/250000)⟩, ⟨169, true, (77351/500000)⟩, ⟨167, true, (8727/62500)⟩, ⟨156, true, (190827/1000000)⟩, ⟨135, false, (1347/2000)⟩, ⟨145, false, (549591/1000000)⟩, ⟨134, false, (134681/200000)⟩, ⟨13, true, (112047/1000000)⟩, ⟨123, true, (22409/200000)⟩, ⟨59, true, (111913/1000000)⟩, ⟨248, true, (55953/500000)⟩, ⟨158, true, (104139/250000)⟩, ⟨135, true, (225209/500000)⟩, ⟨349, true, (416417/1000000)⟩, ⟨134, true, (450409/1000000)⟩, ⟨289, true, (488827/1000000)⟩, ⟨128, true, (181671/500000)⟩, ⟨259, true, (343807/1000000)⟩, ⟨124, true, (216197/500000)⟩, ⟨89, true, (488831/1000000)⟩, ⟨48, true, (42973/125000)⟩, ⟨39, true, (363353/1000000)⟩, ⟨178, true, (182961/1000000)⟩, ⟨257, true, (122717/1000000)⟩, ⟨356, true, (166971/1000000)⟩, ⟨28, true, (33511/200000)⟩, ⟨47, true, (15339/125000)⟩, ⟨146, true, (20873/125000)⟩, ⟨29, true, (83767/500000)⟩, ⟨379, true, (182917/1000000)⟩, ⟨246, true, (41691/250000)⟩, ⟨56, true, (166803/1000000)⟩, ⟨268, true, (10731/62500)⟩, ⟨468, true, (19723/125000)⟩, ⟨69, true, (1717/10000)⟩, ⟨359, true, (7799/40000)⟩, ⟨148, true, (97509/500000)⟩, ⟨234, true, (22409/200000)⟩, ⟨15, true, (112047/1000000)⟩, ⟨568, true, (87109/250000)⟩, ⟨138, true, (4253/12500)⟩, ⟨358, true, (183359/500000)⟩, ⟨27, true, (354717/1000000)⟩, ⟨378, true, (90359/500000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 34, 35, 36, 37, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 58, 60, 64, 65, 66, 70, 72, 73, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [63, 79, 54, 89, 32, 20, 30], ⟨79, true, (213889/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [64, 80, 55, 90, 59, 93, 44], ⟨267, true, (54677/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [65, 81, 56, 91, 25, 24], ⟨157, true, (140701/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 16, 13, 91, 103, 102, 56], ⟨26, true, (136501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [20, 1, 87, 90, 94, 56, 55], ⟨378, true, (90577/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [21, 2, 88, 91, 49, 55, 82], ⟨678, true, (152809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 9, 87, 89, 104, 63, 51], ⟨67, true, (54673/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [68, 10, 88, 90, 36, 100], ⟨247, true, (18271/100000)⟩⟩]
def state85 : List Endpoint := [⟨247, true, (18271/100000)⟩, ⟨67, true, (54673/500000)⟩, ⟨678, true, (152809/1000000)⟩, ⟨378, true, (90577/500000)⟩, ⟨26, true, (136501/1000000)⟩, ⟨157, true, (140701/1000000)⟩, ⟨267, true, (54677/500000)⟩, ⟨79, true, (213889/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [69, 11, 89, 91, 29, 35, 34], ⟨278, true, (21383/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [70, 12, 90, 92, 34, 33], ⟨347, true, (70303/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [15, 12, 91, 16, 58, 68, 65], ⟨237, true, (144229/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [18, 5, 90, 19, 60, 68, 67], ⟨17, true, (144239/1000000)⟩⟩, ⟨.polynomial 55, [8, 5, 10], ⟨27, true, (355201/1000000)⟩⟩, ⟨.polynomial 110, [50, 14, 99], ⟨45, true, (398519/1000000)⟩⟩, ⟨.polynomial 59, [51, 13, 95], ⟨49, true, (429601/1000000)⟩⟩, ⟨.polynomial 111, [7, 49, 101], ⟨245, true, (398427/1000000)⟩⟩]
def state86 : List Endpoint := [⟨245, true, (398427/1000000)⟩, ⟨49, true, (429601/1000000)⟩, ⟨45, true, (398519/1000000)⟩, ⟨27, true, (355201/1000000)⟩, ⟨17, true, (144239/1000000)⟩, ⟨237, true, (144229/1000000)⟩, ⟨347, true, (70303/500000)⟩, ⟨278, true, (21383/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 63, [50, 7, 95], ⟨258, true, (429547/1000000)⟩⟩, ⟨.polynomial 88, [28, 105, 55], ⟨134, true, (112697/250000)⟩⟩, ⟨.polynomial 67, [8, 58, 99], ⟨349, true, (416523/1000000)⟩⟩, ⟨.polynomial 89, [54, 107, 33], ⟨135, true, (225399/500000)⟩⟩, ⟨.polynomial 68, [109, 15, 99], ⟨358, true, (183577/500000)⟩⟩, ⟨.polynomial 68, [84, 110, 16], ⟨578, false, (149447/500000)⟩⟩, ⟨.polynomial 69, [110, 31, 99], ⟨138, true, (10647/31250)⟩⟩, ⟨.polynomial 70, [111, 110, 35], ⟨139, true, (170351/500000)⟩⟩]
def state87 : List Endpoint := [⟨139, true, (170351/500000)⟩, ⟨138, true, (10647/31250)⟩, ⟨578, false, (149447/500000)⟩, ⟨358, true, (183577/500000)⟩, ⟨135, true, (225399/500000)⟩, ⟨349, true, (416523/1000000)⟩, ⟨134, true, (112697/250000)⟩, ⟨258, true, (429547/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨139, true, (170351/500000)⟩, ⟨138, true, (10647/31250)⟩, ⟨578, false, (149447/500000)⟩, ⟨358, true, (183577/500000)⟩, ⟨135, true, (225399/500000)⟩, ⟨349, true, (416523/1000000)⟩, ⟨134, true, (112697/250000)⟩, ⟨258, true, (429547/1000000)⟩, ⟨245, true, (398427/1000000)⟩, ⟨49, true, (429601/1000000)⟩, ⟨45, true, (398519/1000000)⟩, ⟨27, true, (355201/1000000)⟩, ⟨17, true, (144239/1000000)⟩, ⟨237, true, (144229/1000000)⟩, ⟨247, true, (18271/100000)⟩, ⟨67, true, (54673/500000)⟩, ⟨678, true, (152809/1000000)⟩, ⟨378, true, (90577/500000)⟩, ⟨26, true, (136501/1000000)⟩, ⟨157, true, (140701/1000000)⟩, ⟨267, true, (54677/500000)⟩, ⟨78, false, (283859/500000)⟩, ⟨57, true, (182807/1000000)⟩, ⟨679, true, (152783/1000000)⟩, ⟨179, true, (45289/250000)⟩, ⟨467, true, (102973/1000000)⟩, ⟨567, true, (5149/50000)⟩, ⟨367, true, (8727/62500)⟩, ⟨346, true, (47701/250000)⟩, ⟨169, true, (77351/500000)⟩, ⟨167, true, (8727/62500)⟩, ⟨156, true, (190827/1000000)⟩, ⟨135, false, (1347/2000)⟩, ⟨134, false, (134681/200000)⟩, ⟨13, true, (112047/1000000)⟩, ⟨123, true, (22409/200000)⟩, ⟨59, true, (111913/1000000)⟩, ⟨248, true, (55953/500000)⟩, ⟨259, true, (343807/1000000)⟩, ⟨48, true, (42973/125000)⟩, ⟨178, true, (182961/1000000)⟩, ⟨28, true, (33511/200000)⟩, ⟨29, true, (83767/500000)⟩, ⟨246, true, (41691/250000)⟩, ⟨56, true, (166803/1000000)⟩, ⟨359, true, (7799/40000)⟩, ⟨148, true, (97509/500000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 32, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 52, 55, 57, 60, 63, 65, 66, 70, 71, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 71, [78, 25, 26], ⟨456, true, (298953/1000000)⟩⟩, ⟨.polynomial 72, [76, 74, 25], ⟨149, true, (91789/250000)⟩⟩, ⟨.polynomial 73, [27, 75, 25], ⟨469, true, (87189/250000)⟩⟩, ⟨.polynomial 74, [22, 74, 43], ⟨158, true, (208331/500000)⟩⟩, ⟨.polynomial 75, [30, 75, 20], ⟨568, true, (348789/1000000)⟩⟩, ⟨.polynomial 3, [94, 93, 41, 53, 67], ⟨15, true, (56039/500000)⟩⟩, ⟨.polynomial 5, [92, 91, 53, 43, 63], ⟨234, true, (28019/250000)⟩⟩, ⟨.polynomial 7, [93, 52, 54, 10, 61], ⟨235, true, (46621/250000)⟩⟩]
def state88 : List Endpoint := [⟨235, true, (46621/250000)⟩, ⟨234, true, (28019/250000)⟩, ⟨15, true, (56039/500000)⟩, ⟨568, true, (348789/1000000)⟩, ⟨158, true, (208331/500000)⟩, ⟨469, true, (87189/250000)⟩, ⟨149, true, (91789/250000)⟩, ⟨456, true, (298953/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 11, [14, 81, 13, 83, 61], ⟨347, true, (28137/200000)⟩⟩, ⟨.polynomial 15, [13, 80, 90, 5, 64], ⟨157, true, (7039/50000)⟩⟩, ⟨.polynomial 92, [58, 8, 98, 56, 61], ⟨14, true, (186491/1000000)⟩⟩, ⟨.polynomial 16, [52, 14, 100, 97, 70], ⟨38, true, (150247/1000000)⟩⟩, ⟨.polynomial 107, [51, 8, 60, 89, 75], ⟨148, true, (195371/1000000)⟩⟩, ⟨.polynomial 17, [55, 11, 101, 98, 77], ⟨129, true, (18779/125000)⟩⟩, ⟨.polynomial 93, [61, 90, 52, 19, 74], ⟨359, true, (195327/1000000)⟩⟩, ⟨.polynomial 18, [99, 24, 98, 25, 53, 105, 83], ⟨569, true, (31591/200000)⟩⟩]
def state89 : List Endpoint := [⟨569, true, (31591/200000)⟩, ⟨359, true, (195327/1000000)⟩, ⟨129, true, (18779/125000)⟩, ⟨148, true, (195371/1000000)⟩, ⟨38, true, (150247/1000000)⟩, ⟨14, true, (186491/1000000)⟩, ⟨157, true, (7039/50000)⟩, ⟨347, true, (28137/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 94, [8, 103, 19, 34, 102, 60, 75], ⟨36, true, (24723/250000)⟩⟩, ⟨.polynomial 95, [15, 0, 17, 107, 22, 66, 50], ⟨69, true, (172149/1000000)⟩⟩, ⟨.polynomial 21, [108, 25, 105, 26, 57, 102, 85], ⟨468, true, (39483/250000)⟩⟩, ⟨.polynomial 96, [8, 102, 17, 37, 107, 62, 83], ⟨126, true, (19777/200000)⟩⟩, ⟨.polynomial 97, [16, 70, 21, 104, 23, 0, 52], ⟨268, true, (34429/200000)⟩⟩, ⟨.polynomial 98, [31, 101, 20, 55, 111, 25, 54], ⟨56, true, (41759/250000)⟩⟩, ⟨.polynomial 99, [30, 102, 21, 57, 106, 28, 54], ⟨246, true, (83499/500000)⟩⟩, ⟨.polynomial 25, [99, 36, 61, 14, 108, 104, 84], ⟨379, true, (183077/1000000)⟩⟩]
def state90 : List Endpoint := [⟨379, true, (183077/1000000)⟩, ⟨246, true, (83499/500000)⟩, ⟨56, true, (41759/250000)⟩, ⟨268, true, (34429/200000)⟩, ⟨126, true, (19777/200000)⟩, ⟨468, true, (39483/250000)⟩, ⟨69, true, (172149/1000000)⟩, ⟨36, true, (24723/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 28, [18, 5, 20, 114, 72, 23, 87], ⟨146, true, (33419/200000)⟩⟩, ⟨.polynomial 29, [19, 99, 73, 103, 114, 100, 77], ⟨47, true, (30679/250000)⟩⟩, ⟨.polynomial 79, [19, 10, 31, 110, 73, 25, 86], ⟨356, true, (167083/1000000)⟩⟩, ⟨.polynomial 30, [20, 97, 112, 108, 74, 105, 83], ⟨257, true, (122721/1000000)⟩⟩, ⟨.polynomial 31, [105, 40, 117, 103, 67, 18, 93], ⟨178, true, (183121/1000000)⟩⟩, ⟨.polynomial 112, [16, 108, 30, 26, 111, 58, 62], ⟨689, true, (56199/250000)⟩⟩, ⟨.polynomial 33, [13, 120, 58], ⟨34, true, (47837/125000)⟩⟩, ⟨.polynomial 108, [14, 9, 4], ⟨35, true, (433011/1000000)⟩⟩]
def state91 : List Endpoint := [⟨35, true, (433011/1000000)⟩, ⟨34, true, (47837/125000)⟩, ⟨689, true, (56199/250000)⟩, ⟨178, true, (183121/1000000)⟩, ⟨257, true, (122721/1000000)⟩, ⟨356, true, (167083/1000000)⟩, ⟨47, true, (30679/250000)⟩, ⟨146, true, (33419/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨35, true, (433011/1000000)⟩, ⟨34, true, (47837/125000)⟩, ⟨689, true, (56199/250000)⟩, ⟨178, true, (183121/1000000)⟩, ⟨257, true, (122721/1000000)⟩, ⟨356, true, (167083/1000000)⟩, ⟨47, true, (30679/250000)⟩, ⟨146, true, (33419/200000)⟩, ⟨379, true, (183077/1000000)⟩, ⟨246, true, (83499/500000)⟩, ⟨56, true, (41759/250000)⟩, ⟨268, true, (34429/200000)⟩, ⟨126, true, (19777/200000)⟩, ⟨468, true, (39483/250000)⟩, ⟨69, true, (172149/1000000)⟩, ⟨36, true, (24723/250000)⟩, ⟨569, true, (31591/200000)⟩, ⟨359, true, (195327/1000000)⟩, ⟨129, true, (18779/125000)⟩, ⟨148, true, (195371/1000000)⟩, ⟨38, true, (150247/1000000)⟩, ⟨157, true, (7039/50000)⟩, ⟨347, true, (28137/200000)⟩, ⟨234, true, (28019/250000)⟩, ⟨15, true, (56039/500000)⟩, ⟨568, true, (348789/1000000)⟩, ⟨469, true, (87189/250000)⟩, ⟨149, true, (91789/250000)⟩, ⟨139, true, (170351/500000)⟩, ⟨138, true, (10647/31250)⟩, ⟨578, false, (149447/500000)⟩, ⟨358, true, (183577/500000)⟩, ⟨27, true, (355201/1000000)⟩, ⟨17, true, (144239/1000000)⟩, ⟨237, true, (144229/1000000)⟩, ⟨247, true, (18271/100000)⟩, ⟨67, true, (54673/500000)⟩, ⟨678, true, (152809/1000000)⟩, ⟨378, true, (90577/500000)⟩, ⟨26, true, (136501/1000000)⟩, ⟨267, true, (54677/500000)⟩, ⟨78, false, (283859/500000)⟩, ⟨57, true, (182807/1000000)⟩, ⟨367, true, (8727/62500)⟩, ⟨346, true, (47701/250000)⟩, ⟨167, true, (8727/62500)⟩, ⟨156, true, (190827/1000000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 59, 60, 62, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 102, [15, 36, 43], ⟨37, true, (34787/100000)⟩⟩, ⟨.polynomial 34, [16, 15, 78], ⟨39, true, (364041/1000000)⟩⟩, ⟨.polynomial 36, [90, 87, 15], ⟨48, true, (85983/250000)⟩⟩, ⟨.polynomial 81, [88, 17, 5], ⟨89, true, (97989/200000)⟩⟩, ⟨.polynomial 109, [13, 16, 11], ⟨124, true, (216489/500000)⟩⟩, ⟨.polynomial 103, [87, 17, 51], ⟨125, true, (47839/125000)⟩⟩, ⟨.polynomial 41, [88, 87, 22], ⟨259, true, (68791/200000)⟩⟩, ⟨.polynomial 104, [19, 47, 52], ⟨127, true, (347871/1000000)⟩⟩]
def state92 : List Endpoint := [⟨127, true, (347871/1000000)⟩, ⟨259, true, (68791/200000)⟩, ⟨125, true, (47839/125000)⟩, ⟨124, true, (216489/500000)⟩, ⟨89, true, (97989/200000)⟩, ⟨48, true, (85983/250000)⟩, ⟨39, true, (364041/1000000)⟩, ⟨37, true, (34787/100000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 43, [20, 19, 76], ⟨128, true, (36403/100000)⟩⟩, ⟨.polynomial 82, [20, 90, 11], ⟨289, true, (489941/1000000)⟩⟩, ⟨.polynomial 44, [32, 89, 86], ⟨345, true, (65337/200000)⟩⟩, ⟨.polynomial 105, [55, 89, 18], ⟨134, true, (450899/1000000)⟩⟩, ⟨.polynomial 45, [34, 20, 84], ⟨349, true, (208381/500000)⟩⟩, ⟨.polynomial 106, [18, 91, 59], ⟨135, true, (45091/100000)⟩⟩, ⟨.polynomial 47, [90, 88, 35], ⟨145, true, (16339/50000)⟩⟩, ⟨.polynomial 49, [36, 85, 18], ⟨158, true, (416901/1000000)⟩⟩]
def state93 : List Endpoint := [⟨158, true, (416901/1000000)⟩, ⟨145, true, (16339/50000)⟩, ⟨135, true, (45091/100000)⟩, ⟨349, true, (208381/500000)⟩, ⟨134, true, (450899/1000000)⟩, ⟨345, true, (65337/200000)⟩, ⟨289, true, (489941/1000000)⟩, ⟨128, true, (36403/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 50, [13, 83], ⟨248, true, (55977/500000)⟩⟩, ⟨.polynomial 51, [10, 83], ⟨59, true, (111961/1000000)⟩⟩, ⟨.polynomial 85, [41], ⟨123, true, (28019/250000)⟩⟩, ⟨.polynomial 86, [43], ⟨13, true, (56039/500000)⟩⟩, ⟨.polynomial 87, [5], ⟨134, false, (33661/50000)⟩⟩, ⟨.polynomial 87, [9], ⟨145, false, (549101/1000000)⟩⟩, ⟨.polynomial 52, [11], ⟨135, false, (134663/200000)⟩⟩, ⟨.polynomial 52, [9], ⟨345, false, (54909/100000)⟩⟩]
def state94 : List Endpoint := [⟨345, false, (54909/100000)⟩, ⟨135, false, (134663/200000)⟩, ⟨145, false, (549101/1000000)⟩, ⟨134, false, (33661/50000)⟩, ⟨13, true, (56039/500000)⟩, ⟨123, true, (28019/250000)⟩, ⟨59, true, (111961/1000000)⟩, ⟨248, true, (55977/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [91, 33, 112, 63, 48, 18, 9], ⟨156, true, (47757/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [92, 34, 113, 64, 58, 17, 99], ⟨167, true, (139753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [93, 35, 114, 65, 112, 44, 53], ⟨169, true, (154949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [93, 109, 37, 66, 28, 50, 16], ⟨346, true, (95503/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [94, 110, 38, 67, 27, 62, 107], ⟨367, true, (139753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [95, 111, 39, 68, 49, 113, 60], ⟨368, true, (154951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [95, 107, 44, 45, 72, 109, 99], ⟨567, true, (103/1000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [72, 68, 116, 67, 93, 61], ⟨568, false, (306529/500000)⟩⟩]
def state95 : List Endpoint := [⟨568, false, (306529/500000)⟩, ⟨567, true, (103/1000)⟩, ⟨368, true, (154951/1000000)⟩, ⟨367, true, (139753/1000000)⟩, ⟨346, true, (95503/500000)⟩, ⟨169, true, (154949/1000000)⟩, ⟨167, true, (139753/1000000)⟩, ⟨156, true, (47757/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [90, 100, 43, 44, 67, 106, 105], ⟨467, true, (102993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 109, 112, 55, 12, 10], ⟨137, false, (559259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 110, 113, 56, 62, 61, 105], ⟨179, true, (181387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 111, 114, 57, 112, 61, 51], ⟨679, true, (478/3125)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [91, 106, 74, 115, 36, 123], ⟨57, true, (91451/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [92, 107, 75, 116, 35, 19, 33], ⟨79, true, (107107/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [93, 108, 76, 117, 24, 22], ⟨157, true, (140837/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 13, 10, 117, 129, 128, 71], ⟨26, true, (136601/1000000)⟩⟩]
def state96 : List Endpoint := [⟨26, true, (136601/1000000)⟩, ⟨157, true, (140837/1000000)⟩, ⟨79, true, (107107/500000)⟩, ⟨57, true, (91451/500000)⟩, ⟨679, true, (478/3125)⟩, ⟨179, true, (181387/1000000)⟩, ⟨137, false, (559259/1000000)⟩, ⟨467, true, (102993/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨26, true, (136601/1000000)⟩, ⟨157, true, (140837/1000000)⟩, ⟨79, true, (107107/500000)⟩, ⟨57, true, (91451/500000)⟩, ⟨679, true, (478/3125)⟩, ⟨179, true, (181387/1000000)⟩, ⟨467, true, (102993/1000000)⟩, ⟨568, false, (306529/500000)⟩, ⟨567, true, (103/1000)⟩, ⟨368, true, (154951/1000000)⟩, ⟨346, true, (95503/500000)⟩, ⟨169, true, (154949/1000000)⟩, ⟨156, true, (47757/250000)⟩, ⟨135, false, (134663/200000)⟩, ⟨145, false, (549101/1000000)⟩, ⟨134, false, (33661/50000)⟩, ⟨13, true, (56039/500000)⟩, ⟨123, true, (28019/250000)⟩, ⟨59, true, (111961/1000000)⟩, ⟨248, true, (55977/500000)⟩, ⟨349, true, (208381/500000)⟩, ⟨134, true, (450899/1000000)⟩, ⟨289, true, (489941/1000000)⟩, ⟨128, true, (36403/100000)⟩, ⟨259, true, (68791/200000)⟩, ⟨124, true, (216489/500000)⟩, ⟨48, true, (85983/250000)⟩, ⟨178, true, (183121/1000000)⟩, ⟨257, true, (122721/1000000)⟩, ⟨356, true, (167083/1000000)⟩, ⟨47, true, (30679/250000)⟩, ⟨146, true, (33419/200000)⟩, ⟨379, true, (183077/1000000)⟩, ⟨246, true, (83499/500000)⟩, ⟨56, true, (41759/250000)⟩, ⟨468, true, (39483/250000)⟩, ⟨359, true, (195327/1000000)⟩, ⟨148, true, (195371/1000000)⟩, ⟨15, true, (56039/500000)⟩, ⟨568, true, (348789/1000000)⟩, ⟨138, true, (10647/31250)⟩, ⟨358, true, (183577/500000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 27, 28, 30, 31, 33, 35, 37, 43, 44, 45, 46, 47, 48, 49, 50, 53, 57, 59, 64, 65, 69, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [14, 1, 69, 71, 75, 41, 40], ⟨378, true, (36277/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [15, 2, 70, 72, 36, 40, 64], ⟨678, true, (9561/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [50, 7, 69, 71, 27, 80], ⟨247, true, (36561/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [51, 8, 70, 72, 22, 26, 25], ⟨278, true, (42831/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [52, 9, 71, 73, 25, 24], ⟨347, true, (70371/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [12, 3, 70, 13, 43, 49, 48], ⟨17, true, (72143/500000)⟩⟩, ⟨.polynomial 110, [36, 9, 77], ⟨45, true, (199309/500000)⟩⟩, ⟨.polynomial 59, [37, 9, 74], ⟨49, true, (42993/100000)⟩⟩]
def state97 : List Endpoint := [⟨49, true, (42993/100000)⟩, ⟨45, true, (199309/500000)⟩, ⟨17, true, (72143/500000)⟩, ⟨347, true, (70371/500000)⟩, ⟨278, true, (42831/200000)⟩, ⟨247, true, (36561/200000)⟩, ⟨678, true, (9561/62500)⟩, ⟨378, true, (36277/200000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 111, [5, 36, 79], ⟨245, true, (199263/500000)⟩⟩, ⟨.polynomial 63, [37, 5, 74], ⟨258, true, (107469/250000)⟩⟩, ⟨.polynomial 88, [20, 83, 41], ⟨134, true, (451101/1000000)⟩⟩, ⟨.polynomial 67, [6, 43, 78], ⟨349, true, (416819/1000000)⟩⟩, ⟨.polynomial 89, [41, 85, 24], ⟨135, true, (451111/1000000)⟩⟩, ⟨.polynomial 68, [87, 12, 78], ⟨358, true, (73477/200000)⟩⟩, ⟨.polynomial 69, [87, 23, 77], ⟨138, true, (340951/1000000)⟩⟩, ⟨.polynomial 70, [88, 87, 26], ⟨139, true, (340949/1000000)⟩⟩]
def state98 : List Endpoint := [⟨139, true, (340949/1000000)⟩, ⟨138, true, (340951/1000000)⟩, ⟨358, true, (73477/200000)⟩, ⟨135, true, (451111/1000000)⟩, ⟨349, true, (416819/1000000)⟩, ⟨134, true, (451101/1000000)⟩, ⟨258, true, (107469/250000)⟩, ⟨245, true, (199263/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 71, [87, 22, 24], ⟨456, true, (298993/1000000)⟩⟩, ⟨.polynomial 72, [86, 84, 22], ⟨149, true, (367387/1000000)⟩⟩, ⟨.polynomial 73, [24, 85, 22], ⟨469, true, (348953/1000000)⟩⟩, ⟨.polynomial 74, [20, 84, 46], ⟨158, true, (208479/500000)⟩⟩, ⟨.polynomial 75, [28, 85, 18], ⟨568, true, (21811/62500)⟩⟩, ⟨.polynomial 3, [103, 102, 39, 64, 77], ⟨15, true, (22419/200000)⟩⟩, ⟨.polynomial 5, [101, 100, 64, 41, 74], ⟨234, true, (28023/250000)⟩⟩, ⟨.polynomial 7, [102, 59, 65, 9, 72], ⟨235, true, (23329/125000)⟩⟩]
def state99 : List Endpoint := [⟨235, true, (23329/125000)⟩, ⟨234, true, (28023/250000)⟩, ⟨15, true, (22419/200000)⟩, ⟨568, true, (21811/62500)⟩, ⟨158, true, (208479/500000)⟩, ⟨469, true, (348953/1000000)⟩, ⟨149, true, (367387/1000000)⟩, ⟨456, true, (298993/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨235, true, (23329/125000)⟩, ⟨234, true, (28023/250000)⟩, ⟨15, true, (22419/200000)⟩, ⟨568, true, (21811/62500)⟩, ⟨158, true, (208479/500000)⟩, ⟨469, true, (348953/1000000)⟩, ⟨149, true, (367387/1000000)⟩, ⟨456, true, (298993/1000000)⟩, ⟨139, true, (340949/1000000)⟩, ⟨138, true, (340951/1000000)⟩, ⟨358, true, (73477/200000)⟩, ⟨135, true, (451111/1000000)⟩, ⟨349, true, (416819/1000000)⟩, ⟨134, true, (451101/1000000)⟩, ⟨258, true, (107469/250000)⟩, ⟨245, true, (199263/500000)⟩, ⟨49, true, (42993/100000)⟩, ⟨45, true, (199309/500000)⟩, ⟨17, true, (72143/500000)⟩, ⟨247, true, (36561/200000)⟩, ⟨378, true, (36277/200000)⟩, ⟨26, true, (136601/1000000)⟩, ⟨57, true, (91451/500000)⟩, ⟨346, true, (95503/500000)⟩, ⟨169, true, (154949/1000000)⟩, ⟨156, true, (47757/250000)⟩, ⟨135, false, (134663/200000)⟩, ⟨134, false, (33661/50000)⟩, ⟨13, true, (56039/500000)⟩, ⟨123, true, (28019/250000)⟩, ⟨259, true, (68791/200000)⟩, ⟨48, true, (85983/250000)⟩, ⟨246, true, (83499/500000)⟩, ⟨56, true, (41759/250000)⟩, ⟨148, true, (195371/1000000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨16, true, (115077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (6607640927/7875125000)⟩, ⟨149, false, (71667/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨349, false, (6607360811/7875125000)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨258, false, (6607360811/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (6607640927/7875125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 27, 34, 35, 36, 37, 39, 40, 41, 48, 50, 57, 58, 61, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 11, [13, 57, 12, 59, 41], ⟨347, true, (8799/62500)⟩⟩, ⟨.polynomial 15, [12, 56, 65, 5, 43], ⟨157, true, (70439/500000)⟩⟩, ⟨.polynomial 92, [38, 8, 73, 36, 41], ⟨14, true, (186639/1000000)⟩⟩, ⟨.polynomial 107, [34, 7, 39, 63, 50], ⟨148, true, (195557/1000000)⟩⟩, ⟨.polynomial 18, [71, 20, 70, 21, 34, 77, 56], ⟨569, true, (158033/1000000)⟩⟩, ⟨.polynomial 94, [5, 75, 15, 26, 74, 38, 50], ⟨36, true, (12377/125000)⟩⟩, ⟨.polynomial 95, [12, 0, 14, 79, 18, 43, 33], ⟨69, true, (172383/1000000)⟩⟩, ⟨.polynomial 21, [80, 21, 77, 22, 38, 74, 58], ⟨468, true, (15801/100000)⟩⟩]
def state100 : List Endpoint := [⟨468, true, (15801/100000)⟩, ⟨69, true, (172383/1000000)⟩, ⟨36, true, (12377/125000)⟩, ⟨569, true, (158033/1000000)⟩, ⟨148, true, (195557/1000000)⟩, ⟨14, true, (186639/1000000)⟩, ⟨157, true, (70439/500000)⟩, ⟨347, true, (8799/62500)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 96, [5, 74, 14, 29, 79, 40, 56], ⟨126, true, (1547/15625)⟩⟩, ⟨.polynomial 97, [13, 47, 18, 76, 19, 0, 35], ⟨268, true, (86189/500000)⟩⟩, ⟨.polynomial 98, [27, 73, 17, 38, 83, 21, 37], ⟨56, true, (167159/1000000)⟩⟩, ⟨.polynomial 99, [26, 74, 18, 40, 78, 24, 37], ⟨246, true, (167121/1000000)⟩⟩, ⟨.polynomial 28, [14, 4, 16, 85, 48, 19, 59], ⟨146, true, (167153/1000000)⟩⟩, ⟨.polynomial 29, [15, 71, 49, 74, 85, 72, 53], ⟨47, true, (61359/500000)⟩⟩, ⟨.polynomial 79, [15, 9, 26, 81, 49, 21, 60], ⟨356, true, (167141/1000000)⟩⟩, ⟨.polynomial 30, [16, 69, 83, 79, 50, 76, 58], ⟨257, true, (122723/1000000)⟩⟩]
def state101 : List Endpoint := [⟨257, true, (122723/1000000)⟩, ⟨356, true, (167141/1000000)⟩, ⟨47, true, (61359/500000)⟩, ⟨146, true, (167153/1000000)⟩, ⟨246, true, (167121/1000000)⟩, ⟨56, true, (167159/1000000)⟩, ⟨268, true, (86189/500000)⟩, ⟨126, true, (1547/15625)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 31, [76, 34, 88, 75, 47, 14, 65], ⟨178, true, (183207/1000000)⟩⟩, ⟨.polynomial 112, [13, 79, 26, 22, 82, 41, 44], ⟨689, true, (112573/500000)⟩⟩, ⟨.polynomial 108, [12, 7, 3], ⟨35, true, (108329/250000)⟩⟩, ⟨.polynomial 34, [13, 12, 81], ⟨39, true, (364399/1000000)⟩⟩, ⟨.polynomial 36, [93, 90, 12], ⟨48, true, (34401/100000)⟩⟩, ⟨.polynomial 81, [91, 14, 3], ⟨89, true, (490529/1000000)⟩⟩, ⟨.polynomial 109, [10, 13, 9], ⟨124, true, (216641/500000)⟩⟩, ⟨.polynomial 41, [90, 89, 18], ⟨259, true, (344033/1000000)⟩⟩]
def state102 : List Endpoint := [⟨259, true, (344033/1000000)⟩, ⟨124, true, (216641/500000)⟩, ⟨89, true, (490529/1000000)⟩, ⟨48, true, (34401/100000)⟩, ⟨39, true, (364399/1000000)⟩, ⟨35, true, (108329/250000)⟩, ⟨689, true, (112573/500000)⟩, ⟨178, true, (183207/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨259, true, (344033/1000000)⟩, ⟨124, true, (216641/500000)⟩, ⟨89, true, (490529/1000000)⟩, ⟨48, true, (34401/100000)⟩, ⟨39, true, (364399/1000000)⟩, ⟨35, true, (108329/250000)⟩, ⟨689, true, (112573/500000)⟩, ⟨178, true, (183207/1000000)⟩, ⟨257, true, (122723/1000000)⟩, ⟨356, true, (167141/1000000)⟩, ⟨47, true, (61359/500000)⟩, ⟨146, true, (167153/1000000)⟩, ⟨268, true, (86189/500000)⟩, ⟨126, true, (1547/15625)⟩, ⟨468, true, (15801/100000)⟩, ⟨69, true, (172383/1000000)⟩, ⟨36, true, (12377/125000)⟩, ⟨569, true, (158033/1000000)⟩, ⟨157, true, (70439/500000)⟩, ⟨347, true, (8799/62500)⟩, ⟨568, true, (21811/62500)⟩, ⟨469, true, (348953/1000000)⟩, ⟨149, true, (367387/1000000)⟩, ⟨139, true, (340949/1000000)⟩, ⟨138, true, (340951/1000000)⟩, ⟨358, true, (73477/200000)⟩, ⟨247, true, (36561/200000)⟩, ⟨378, true, (36277/200000)⟩, ⟨57, true, (91451/500000)⟩, ⟨346, true, (95503/500000)⟩, ⟨156, true, (47757/250000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨149, false, (71667/125000)⟩, ⟨358, false, (71631/125000)⟩, ⟨128, false, (52597250363/63001000000)⟩, ⟨39, false, (52615224473/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 27, 29, 30, 32, 33, 34, 43, 44, 46, 47, 49, 59, 60, 65, 66, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 43, [13, 12, 39], ⟨128, true, (182193/500000)⟩⟩, ⟨.polynomial 82, [13, 52, 7], ⟨289, true, (122631/250000)⟩⟩, ⟨.polynomial 105, [31, 50, 13], ⟨134, true, (451159/1000000)⟩⟩, ⟨.polynomial 106, [12, 51, 33], ⟨135, true, (451169/1000000)⟩⟩, ⟨.polynomial 49, [22, 45, 11], ⟨158, true, (83417/200000)⟩⟩, ⟨.polynomial 50, [8, 43], ⟨248, true, (111979/1000000)⟩⟩, ⟨.polynomial 51, [6, 43], ⟨59, true, (111987/1000000)⟩⟩, ⟨.polynomial 87, [4], ⟨145, false, (548841/1000000)⟩⟩]
def state103 : List Endpoint := [⟨145, false, (548841/1000000)⟩, ⟨59, true, (111987/1000000)⟩, ⟨248, true, (111979/1000000)⟩, ⟨158, true, (83417/200000)⟩, ⟨135, true, (451169/1000000)⟩, ⟨134, true, (451159/1000000)⟩, ⟨289, true, (122631/250000)⟩, ⟨128, true, (182193/500000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 52, [4], ⟨345, false, (548831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [45, 56, 24, 25, 37, 58, 49], ⟨567, true, (103011/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [45, 49, 22, 23, 36, 55, 54], ⟨467, true, (103003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [2, 57, 60, 30, 34, 33, 53], ⟨179, true, (18151/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [3, 58, 61, 31, 59, 33, 29], ⟨679, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [47, 54, 40, 62, 18, 70], ⟨57, true, (22869/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [48, 55, 41, 63, 18, 7, 16], ⟨79, true, (13399/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [49, 56, 42, 64, 11, 10], ⟨157, true, (140909/1000000)⟩⟩]
def state104 : List Endpoint := [⟨157, true, (140909/1000000)⟩, ⟨79, true, (13399/62500)⟩, ⟨57, true, (22869/125000)⟩, ⟨679, true, (153053/1000000)⟩, ⟨179, true, (18151/100000)⟩, ⟨467, true, (103003/1000000)⟩, ⟨567, true, (103011/1000000)⟩, ⟨345, false, (548831/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨157, true, (140909/1000000)⟩, ⟨79, true, (13399/62500)⟩, ⟨57, true, (22869/125000)⟩, ⟨679, true, (153053/1000000)⟩, ⟨179, true, (18151/100000)⟩, ⟨467, true, (103003/1000000)⟩, ⟨567, true, (103011/1000000)⟩, ⟨145, false, (548841/1000000)⟩, ⟨248, true, (111979/1000000)⟩, ⟨289, true, (122631/250000)⟩, ⟨128, true, (182193/500000)⟩, ⟨259, true, (344033/1000000)⟩, ⟨124, true, (216641/500000)⟩, ⟨48, true, (34401/100000)⟩, ⟨257, true, (122723/1000000)⟩, ⟨47, true, (61359/500000)⟩, ⟨468, true, (15801/100000)⟩, ⟨568, true, (21811/62500)⟩, ⟨138, true, (340951/1000000)⟩, ⟨358, true, (73477/200000)⟩, ⟨239, true, (301077/1000000)⟩, ⟨18, true, (301077/1000000)⟩, ⟨149, false, (71667/125000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 8, 10, 14, 15, 16, 17, 19, 24, 26, 30, 36, 40, 41, 47, 48, 49, 53, 54, 55, 57, 59, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [7, 0, 28, 29, 31, 19, 18], ⟨378, true, (45377/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [8, 1, 29, 30, 17, 18, 26], ⟨678, true, (30613/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [24, 6, 29, 30, 14, 36], ⟨247, true, (91427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [25, 7, 30, 31, 11, 13, 12], ⟨278, true, (53581/250000)⟩⟩, ⟨.polynomial 110, [19, 6, 33], ⟨45, true, (39867/100000)⟩⟩, ⟨.polynomial 59, [20, 6, 32], ⟨49, true, (215051/500000)⟩⟩, ⟨.polynomial 111, [3, 20, 35], ⟨245, true, (398577/1000000)⟩⟩, ⟨.polynomial 63, [21, 3, 33], ⟨258, true, (430047/1000000)⟩⟩]
def state105 : List Endpoint := [⟨258, true, (430047/1000000)⟩, ⟨245, true, (398577/1000000)⟩, ⟨49, true, (215051/500000)⟩, ⟨45, true, (39867/100000)⟩, ⟨278, true, (53581/250000)⟩, ⟨247, true, (91427/500000)⟩, ⟨678, true, (30613/200000)⟩, ⟨378, true, (45377/250000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 68, [38, 7, 34], ⟨358, true, (91877/250000)⟩⟩, ⟨.polynomial 72, [37, 36, 13], ⟨149, true, (36751/100000)⟩⟩, ⟨.polynomial 73, [15, 37, 13], ⟨469, true, (5454/15625)⟩⟩, ⟨.polynomial 75, [17, 37, 9], ⟨568, true, (87269/250000)⟩⟩, ⟨.polynomial 18, [45, 6, 44, 7, 23, 50, 36], ⟨569, true, (158073/1000000)⟩⟩, ⟨.polynomial 21, [51, 5, 49, 6, 26, 46, 36], ⟨468, true, (3161/20000)⟩⟩, ⟨.polynomial 36, [52, 50, 0], ⟨48, true, (6881/20000)⟩⟩, ⟨.polynomial 41, [48, 47, 2], ⟨259, true, (344073/1000000)⟩⟩]
def state106 : List Endpoint := [⟨259, true, (344073/1000000)⟩, ⟨48, true, (6881/20000)⟩, ⟨468, true, (3161/20000)⟩, ⟨569, true, (158073/1000000)⟩, ⟨568, true, (87269/250000)⟩, ⟨469, true, (5454/15625)⟩, ⟨149, true, (36751/100000)⟩, ⟨358, true, (91877/250000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-6881/20000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-301077/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-344073/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-91877/250000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-36751/100000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-5454/15625),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-87269/250000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-301077/1000000),[])]
def factor26 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (6881/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((6881/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (344073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((344073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (91877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((91877/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (36751/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((36751/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (5454/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((5454/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (87269/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((87269/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((28799/200000),(4183/8000)), ((903/6250),(32469/62500)), ((234699/500000),(390481/500000)), ((231/500),(390481/500000)), ((234699/500000),(390481/500000)), ((231/500),(787679/1000000)), ((57027/250000),(584429/1000000)), ((228629/1000000),(588501/1000000)), ((554131/1000000),(806717/1000000)), ((548453/1000000),(201387/250000)), ((410541/500000),1), ((28799/200000),(476531/1000000)), ((903/6250),(119127/250000)), ((204311/250000),1)]

def box0 : Box := [((31/251),(287709/500000)), ((31/251),(287709/500000)), ((53369/125000),(8531/10000)), ((435711/1000000),(220/251)), ((43877/100000),(220/251)), ((53333/125000),(856559/1000000)), ((43301/200000),(25401/40000)), ((43301/200000),(158747/250000)), ((51993/100000),(838081/1000000)), ((519611/1000000),(209511/250000)), ((795919/1000000),1), ((31/251),(106489/200000)), ((31/251),(266211/500000)), ((98647/125000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(435711/1000000)⟩, ⟨0,11,false,(106489/200000)⟩, ⟨1,0,false,(287709/500000)⟩, ⟨2,4,true,(43877/100000)⟩, ⟨2,12,false,(266211/500000)⟩, ⟨3,2,false,(8531/10000)⟩, ⟨3,10,true,(795919/1000000)⟩, ⟨4,5,false,(856559/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmppmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(287709/500000)), ((31/251),(287709/500000)), ((53369/125000),(8531/10000)), ((435711/1000000),(856559/1000000)), ((43877/100000),(220/251)), ((53333/125000),(856559/1000000)), ((43301/200000),(632641/1000000)), ((43301/200000),(634741/1000000)), ((131537/250000),(837411/1000000)), ((524367/1000000),(20929/25000)), ((795919/1000000),1), ((31/251),(106489/200000)), ((31/251),(266211/500000)), ((795291/1000000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(795291/1000000)⟩, ⟨5,9,true,(524367/1000000)⟩, ⟨6,8,true,(131537/250000)⟩, ⟨7,9,false,(20929/25000)⟩, ⟨8,8,false,(837411/1000000)⟩, ⟨9,7,false,(634741/1000000)⟩, ⟨10,6,false,(632641/1000000)⟩, ⟨11,3,false,(856559/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31867/250000),(287709/500000)), ((31889/250000),(287709/500000)), ((43877/100000),(8531/10000)), ((435711/1000000),(856559/1000000)), ((43877/100000),(8531/10000)), ((435711/1000000),(856559/1000000)), ((43301/200000),(632641/1000000)), ((43301/200000),(79263/125000)), ((131537/250000),(837411/1000000)), ((524367/1000000),(20929/25000)), ((795919/1000000),1), ((31867/250000),(106489/200000)), ((31889/250000),(266211/500000)), ((795291/1000000),1)]
def cutGroup2 : List Cut := [⟨11,5,true,(435711/1000000)⟩, ⟨12,2,true,(43877/100000)⟩, ⟨12,4,false,(8531/10000)⟩, ⟨13,0,true,(31867/250000)⟩, ⟨14,11,true,(31867/250000)⟩, ⟨15,12,true,(31889/250000)⟩, ⟨16,1,true,(31889/250000)⟩, ⟨17,7,false,(79263/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128179/1000000),(277741/500000)), ((399/3125),(70493/125000)), ((43877/100000),(8531/10000)), ((447819/1000000),(8531/10000)), ((43877/100000),(8531/10000)), ((435711/1000000),(856559/1000000)), ((43301/200000),(632641/1000000)), ((43301/200000),(79263/125000)), ((131537/250000),(837411/1000000)), ((524367/1000000),(20929/25000)), ((795919/1000000),1), ((31867/250000),(10181/20000)), ((31889/250000),(266211/500000)), ((795291/1000000),1)]
def cutGroup3 : List Cut := [⟨18,3,false,(8531/10000)⟩, ⟨19,1,false,(70493/125000)⟩, ⟨20,0,false,(70493/125000)⟩, ⟨21,0,true,(128179/1000000)⟩, ⟨22,1,true,(399/3125)⟩, ⟨0,3,true,(447819/1000000)⟩, ⟨0,11,false,(10181/20000)⟩, ⟨1,0,false,(277741/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((128179/1000000),(277741/500000)), ((399/3125),(552023/1000000)), ((43877/100000),(820581/1000000)), ((447819/1000000),(8531/10000)), ((451091/1000000),(8531/10000)), ((435711/1000000),(856559/1000000)), ((43301/200000),(632641/1000000)), ((43301/200000),(79263/125000)), ((131537/250000),(837411/1000000)), ((524367/1000000),(20929/25000)), ((807857/1000000),1), ((128201/1000000),(10181/20000)), ((399/3125),(509027/1000000)), ((795291/1000000),1)]
def cutGroup4 : List Cut := [⟨23,12,true,(399/3125)⟩, ⟨24,11,true,(128201/1000000)⟩, ⟨25,1,false,(552023/1000000)⟩, ⟨26,12,false,(525877/1000000)⟩, ⟨2,4,true,(451091/1000000)⟩, ⟨2,12,false,(509027/1000000)⟩, ⟨3,2,false,(820581/1000000)⟩, ⟨3,10,true,(807857/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((128179/1000000),(277741/500000)), ((399/3125),(552023/1000000)), ((43877/100000),(820581/1000000)), ((447819/1000000),(8531/10000)), ((451091/1000000),(8531/10000)), ((435711/1000000),(51497/62500)), ((5517/25000),(632641/1000000)), ((221183/1000000),(79263/125000)), ((269181/500000),(206191/250000)), ((535081/1000000),(824229/1000000)), ((807857/1000000),1), ((128201/1000000),(10181/20000)), ((399/3125),(509027/1000000)), ((402383/500000),1)]
def cutGroup5 : List Cut := [⟨4,5,false,(51497/62500)⟩, ⟨4,13,true,(402383/500000)⟩, ⟨5,9,true,(535081/1000000)⟩, ⟨27,7,true,(221183/1000000)⟩, ⟨28,6,true,(5517/25000)⟩, ⟨6,8,true,(269181/500000)⟩, ⟨7,9,false,(824229/1000000)⟩, ⟨8,8,false,(206191/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67109/500000),(277741/500000)), ((399/3125),(552023/1000000)), ((451091/1000000),(820581/1000000)), ((447819/1000000),(51497/62500)), ((451091/1000000),(820581/1000000)), ((447819/1000000),(51497/62500)), ((5517/25000),(61083/100000)), ((221183/1000000),(613347/1000000)), ((269181/500000),(206191/250000)), ((535081/1000000),(824229/1000000)), ((807857/1000000),1), ((67109/500000),(10181/20000)), ((399/3125),(509027/1000000)), ((402383/500000),1)]
def cutGroup6 : List Cut := [⟨9,7,false,(613347/1000000)⟩, ⟨10,6,false,(61083/100000)⟩, ⟨11,3,false,(51497/62500)⟩, ⟨11,5,true,(447819/1000000)⟩, ⟨12,2,true,(451091/1000000)⟩, ⟨12,4,false,(820581/1000000)⟩, ⟨13,0,true,(67109/500000)⟩, ⟨14,11,true,(67109/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67809/500000),(546663/1000000)), ((33777/250000),(546663/1000000)), ((451091/1000000),(820581/1000000)), ((231/500),(820581/1000000)), ((451091/1000000),(820581/1000000)), ((447819/1000000),(51497/62500)), ((5517/25000),(61083/100000)), ((221183/1000000),(613347/1000000)), ((269181/500000),(206191/250000)), ((535081/1000000),(824229/1000000)), ((807857/1000000),1), ((67109/500000),(10181/20000)), ((67417/500000),(509027/1000000)), ((402383/500000),1)]
def cutGroup7 : List Cut := [⟨15,12,true,(67417/500000)⟩, ⟨16,1,true,(67417/500000)⟩, ⟨18,3,false,(820581/1000000)⟩, ⟨19,1,false,(546663/1000000)⟩, ⟨20,0,false,(546663/1000000)⟩, ⟨21,0,true,(67809/500000)⟩, ⟨22,1,true,(33777/250000)⟩, ⟨0,3,true,(231/500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((67809/500000),(4183/8000)), ((33777/250000),(32469/62500)), ((451091/1000000),(820581/1000000)), ((231/500),(820581/1000000)), ((234699/500000),(820581/1000000)), ((447819/1000000),(51497/62500)), ((5517/25000),(61083/100000)), ((221183/1000000),(613347/1000000)), ((269181/500000),(206191/250000)), ((535081/1000000),(824229/1000000)), ((807857/1000000),1), ((16959/125000),(476531/1000000)), ((33777/250000),(119127/250000)), ((402383/500000),1)]
def cutGroup8 : List Cut := [⟨0,11,false,(476531/1000000)⟩, ⟨1,0,false,(4183/8000)⟩, ⟨23,12,true,(33777/250000)⟩, ⟨24,11,true,(16959/125000)⟩, ⟨25,1,false,(32469/62500)⟩, ⟨26,12,false,(101001/200000)⟩, ⟨2,4,true,(234699/500000)⟩, ⟨2,12,false,(119127/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((67809/500000),(4183/8000)), ((33777/250000),(32469/62500)), ((451091/1000000),(390481/500000)), ((231/500),(820581/1000000)), ((234699/500000),(820581/1000000)), ((447819/1000000),(787679/1000000)), ((57027/250000),(61083/100000)), ((228629/1000000),(613347/1000000)), ((554131/1000000),(206191/250000)), ((548453/1000000),(824229/1000000)), ((410541/500000),1), ((16959/125000),(476531/1000000)), ((33777/250000),(119127/250000)), ((204311/250000),1)]
def cutGroup9 : List Cut := [⟨3,2,false,(390481/500000)⟩, ⟨3,10,true,(410541/500000)⟩, ⟨4,5,false,(787679/1000000)⟩, ⟨4,13,true,(204311/250000)⟩, ⟨5,9,true,(548453/1000000)⟩, ⟨27,7,true,(228629/1000000)⟩, ⟨28,6,true,(57027/250000)⟩, ⟨6,8,true,(554131/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((67809/500000),(4183/8000)), ((33777/250000),(32469/62500)), ((234699/500000),(390481/500000)), ((231/500),(787679/1000000)), ((234699/500000),(390481/500000)), ((231/500),(787679/1000000)), ((57027/250000),(584429/1000000)), ((228629/1000000),(588501/1000000)), ((554131/1000000),(806717/1000000)), ((548453/1000000),(201387/250000)), ((410541/500000),1), ((16959/125000),(476531/1000000)), ((33777/250000),(119127/250000)), ((204311/250000),1)]
def cutGroup10 : List Cut := [⟨7,9,false,(201387/250000)⟩, ⟨8,8,false,(806717/1000000)⟩, ⟨9,7,false,(588501/1000000)⟩, ⟨10,6,false,(584429/1000000)⟩, ⟨11,3,false,(787679/1000000)⟩, ⟨11,5,true,(231/500)⟩, ⟨12,2,true,(234699/500000)⟩, ⟨12,4,false,(390481/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨13,0,true,(28799/200000)⟩, ⟨14,11,true,(28799/200000)⟩, ⟨15,12,true,(903/6250)⟩, ⟨16,1,true,(903/6250)⟩, ⟨18,3,false,(390481/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR hHPR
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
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
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  exact coordinate_bounds p hbox hs hstate106


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true, Bracket.fact (1,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-269643869629/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((14559295539/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2334114123/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5684608491/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3356240643/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((54958498261/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-28535460731/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-6484999147/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((29926145169/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9851242201/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-46250503161/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((16702311903/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,0,3) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,0,4) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb15 := (Bracket.fact (3,6,5) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb16 := (Bracket.fact (6,2,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb17 := (Bracket.fact (7,2,5) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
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
  exact ht19

def seeds : List Endpoint := [⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨145, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨129, false, (62454981/125000000)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨259, false, (318241/500000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨48, false, (636967/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨38, false, (31320076193/62500000000)⟩, ⟨37, false, (642569022801/1000000000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (160192600113/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨349, true, (39958154909/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (184492833/1562500000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (73648029/250000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (231/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (11823170259/100000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (234699/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (78634982081/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((78634982081/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (269/500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((269/500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (269/500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((269/500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (80203343887/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((80203343887/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (265301/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((265301/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (196087652779/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((196087652779/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (265301/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((265301/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (5347/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((5347/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (62454981/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((62454981/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2321013553/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2321013553/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (318241/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((318241/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (80873343259/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((80873343259/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (362724487991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((362724487991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (5347/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((5347/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (4916928299/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((4916928299/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (171201/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((171201/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (171201/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((171201/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (1012574547/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1012574547/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (636967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((636967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (73712214627/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((73712214627/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31320076193/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31320076193/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (642569022801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((642569022801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (390481/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((390481/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (362215569847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((362215569847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2624855407/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2624855407/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (41059514303/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((41059514303/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (160192600113/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-160192600113/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (234699/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-234699/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (39958154909/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-39958154909/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (231/500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-231/500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (184492833/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-184492833/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (73648029/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-73648029/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (231/500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-231/500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (11823170259/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-11823170259/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (234699/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-234699/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (1,[146, 25]), (-1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (-1,[146, 235]), (-1,[136, 245]), (1,[346, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 5 1 8
def clause : Clause := [[(-1,[15, 468]), (-1,[158, 46]), (-1,[18, 456]), (1,[58, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (-1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 3 4 5 7
def clause : Clause := [[(1,[345, 679]), (-1,[457, 369]), (-1,[357, 469]), (-1,[347, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 7 2 3 1 6
def clause : Clause := [[(-1,[123, 67]), (-1,[136, 27]), (1,[126, 37]), (-1,[236, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(-1,[67, 258]), (1,[678, 25]), (-1,[78, 256]), (-1,[68, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 6 0 2 1 7
def clause : Clause := [[(-1,[12, 367]), (1,[127, 36]), (-1,[17, 236]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 6 0 2 3 7
def clause : Clause := [[(-1,[23, 167]), (-1,[237, 16]), (1,[37, 126]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨2,3,5,8,9⟩
def clause : Clause := [[(1,[235, 289]), (-1,[238, 259]), (-1,[239, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (-1,[137, 578]), (1,[378, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 6 0 1 8 9
def clause : Clause := [[(-1,[18, 469]), (-1,[189, 46]), (1,[89, 146]), (-1,[19, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 5 6 2 3 8 9
def clause : Clause := [[(-1,[238, 569]), (-1,[389, 256]), (1,[289, 356]), (-1,[239, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C92.terms (by
      have h := p.upper_area.2
      norm_num [C92.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    signed_clause hs C114.terms (by simpa [C114.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 51, 43], ⟨347, false, (172301/500000)⟩⟩, ⟨.polynomial 1, [5, 52, 31], ⟨378, false, (172301/500000)⟩⟩, ⟨.polynomial 2, [4, 45, 42], ⟨157, false, (44/125)⟩⟩, ⟨.polynomial 3, [4, 43, 38], ⟨179, false, (44/125)⟩⟩, ⟨.polynomial 4, [99, 85, 97, 91, 28], ⟨28, true, (62441/500000)⟩⟩, ⟨.polynomial 5, [91, 79, 90, 86, 24], ⟨56, true, (71031/500000)⟩⟩, ⟨.polynomial 6, [87, 82, 86, 83, 22], ⟨15, true, (10571/100000)⟩⟩, ⟨.polynomial 7, [101, 65, 99, 73, 21], ⟨29, true, (24783/200000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (24783/200000)⟩, ⟨15, true, (10571/100000)⟩, ⟨56, true, (71031/500000)⟩, ⟨28, true, (62441/500000)⟩, ⟨179, false, (44/125)⟩, ⟨157, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨347, false, (172301/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 74, 78, 75, 15], ⟨234, true, (10577/100000)⟩⟩, ⟨.polynomial 9, [78, 65, 75, 73, 19], ⟨246, true, (14217/100000)⟩⟩, ⟨.polynomial 10, [105, 60, 100, 81, 32], ⟨235, true, (13889/100000)⟩⟩, ⟨.polynomial 11, [79, 46, 77, 51, 12], ⟨247, true, (49957/250000)⟩⟩, ⟨.polynomial 12, [67, 48, 66, 52, 11], ⟨148, true, (149781/1000000)⟩⟩, ⟨.polynomial 13, [68, 48, 66, 53, 14], ⟨347, true, (1689/12500)⟩⟩, ⟨.polynomial 14, [104, 44, 95, 65, 18], ⟨57, true, (203911/1000000)⟩⟩, ⟨.polynomial 15, [67, 45, 66, 49, 19], ⟨157, true, (138427/1000000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (138427/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨347, true, (1689/12500)⟩, ⟨148, true, (149781/1000000)⟩, ⟨247, true, (49957/250000)⟩, ⟨235, true, (13889/100000)⟩, ⟨246, true, (14217/100000)⟩, ⟨234, true, (10577/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 45, 67, 49, 13], ⟨359, true, (37147/250000)⟩⟩, ⟨.polynomial 17, [109, 56, 93, 85, 25], ⟨14, true, (5517/40000)⟩⟩, ⟨.polynomial 18, [13, 68, 99, 89, 29], ⟨38, true, (15361/125000)⟩⟩, ⟨.polynomial 19, [11, 58, 95, 85, 37], ⟨129, true, (61177/500000)⟩⟩, ⟨.polynomial 20, [84, 102, 76, 106, 81, 105, 47], ⟨569, true, (14811/125000)⟩⟩, ⟨.polynomial 21, [60, 112, 1, 106, 87, 100, 35], ⟨69, true, (64743/500000)⟩⟩, ⟨.polynomial 22, [4, 86, 101, 91, 107, 87, 48], ⟨146, true, (100837/1000000)⟩⟩, ⟨.polynomial 23, [108, 85, 97, 92, 106, 87, 49], ⟨468, true, (118621/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (118621/1000000)⟩, ⟨146, true, (100837/1000000)⟩, ⟨69, true, (64743/500000)⟩, ⟨569, true, (14811/125000)⟩, ⟨129, true, (61177/500000)⟩, ⟨38, true, (15361/125000)⟩, ⟨14, true, (5517/40000)⟩, ⟨359, true, (37147/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 88, 1, 13, 73, 93, 36], ⟨346, true, (114299/1000000)⟩⟩, ⟨.polynomial 25, [75, 116, 106, 98, 6, 89, 49], ⟨268, true, (65251/500000)⟩⟩, ⟨.polynomial 26, [110, 9, 61, 116, 108, 77, 32], ⟨79, true, (157217/1000000)⟩⟩, ⟨.polynomial 27, [67, 10, 62, 79, 66, 78, 33], ⟨179, true, (157217/1000000)⟩⟩, ⟨.polynomial 28, [69, 100, 89, 14, 94, 79, 43], ⟨379, true, (160709/1000000)⟩⟩, ⟨.polynomial 29, [92, 16, 59, 97, 91, 69, 31], ⟨278, true, (76991/500000)⟩⟩, ⟨.polynomial 30, [81, 17, 60, 85, 80, 70, 32], ⟨378, true, (76991/500000)⟩⟩, ⟨.polynomial 31, [24, 7, 65, 116, 108, 75, 48], ⟨146, true, (140391/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (140391/1000000)⟩, ⟨378, true, (76991/500000)⟩, ⟨278, true, (76991/500000)⟩, ⟨379, true, (160709/1000000)⟩, ⟨179, true, (157217/1000000)⟩, ⟨79, true, (157217/1000000)⟩, ⟨268, true, (65251/500000)⟩, ⟨346, true, (114299/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [25, 68, 109, 75, 113, 72, 32], ⟨47, true, (15947/125000)⟩⟩, ⟨.polynomial 33, [24, 62, 99, 84, 103, 76, 38], ⟨257, true, (127909/1000000)⟩⟩, ⟨.polynomial 34, [76, 112, 115, 74, 117, 18, 54], ⟨178, true, (81023/500000)⟩⟩, ⟨.polynomial 35, [19, 11, 75, 66, 78, 63, 37], ⟨678, true, (3793/40000)⟩⟩, ⟨.polynomial 36, [86, 14, 117, 81, 17, 15, 60], ⟨689, true, (147547/1000000)⟩⟩, ⟨.polynomial 37, [80, 82, 88, 74, 23, 16, 43], ⟨679, true, (47687/500000)⟩⟩, ⟨.polynomial 38, [129, 123, 28], ⟨24, true, (32817/100000)⟩⟩, ⟨.polynomial 39, [128, 124, 14], ⟨34, true, (300299/1000000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (300299/1000000)⟩, ⟨24, true, (32817/100000)⟩, ⟨679, true, (47687/500000)⟩, ⟨689, true, (147547/1000000)⟩, ⟨678, true, (3793/40000)⟩, ⟨178, true, (81023/500000)⟩, ⟨257, true, (127909/1000000)⟩, ⟨47, true, (15947/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (300299/1000000)⟩, ⟨24, true, (32817/100000)⟩, ⟨679, true, (47687/500000)⟩, ⟨689, true, (147547/1000000)⟩, ⟨678, true, (3793/40000)⟩, ⟨178, true, (81023/500000)⟩, ⟨257, true, (127909/1000000)⟩, ⟨47, true, (15947/125000)⟩, ⟨146, true, (140391/1000000)⟩, ⟨378, true, (76991/500000)⟩, ⟨278, true, (76991/500000)⟩, ⟨379, true, (160709/1000000)⟩, ⟨179, true, (157217/1000000)⟩, ⟨79, true, (157217/1000000)⟩, ⟨268, true, (65251/500000)⟩, ⟨468, true, (118621/1000000)⟩, ⟨69, true, (64743/500000)⟩, ⟨569, true, (14811/125000)⟩, ⟨129, true, (61177/500000)⟩, ⟨38, true, (15361/125000)⟩, ⟨157, true, (138427/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨347, true, (1689/12500)⟩, ⟨247, true, (49957/250000)⟩, ⟨246, true, (14217/100000)⟩, ⟨234, true, (10577/100000)⟩, ⟨15, true, (10571/100000)⟩, ⟨56, true, (71031/500000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨145, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨129, false, (62454981/125000000)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨259, false, (318241/500000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨48, false, (636967/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨38, false, (31320076193/62500000000)⟩, ⟨37, false, (642569022801/1000000000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 24, 25, 26, 28, 30, 31, 33, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 99, 100, 104, 106, 110, 111, 112, 114, 115, 116, 117, 118, 121, 125, 128, 129, 131, 132, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [96, 16, 70], ⟨39, true, (157743/500000)⟩⟩, ⟨.polynomial 41, [8, 22, 70], ⟨45, true, (424487/1000000)⟩⟩, ⟨.polynomial 42, [96, 90, 17], ⟨48, true, (304621/1000000)⟩⟩, ⟨.polynomial 43, [10, 16, 66], ⟨49, true, (377793/1000000)⟩⟩, ⟨.polynomial 44, [27, 10, 73], ⟨245, true, (420737/1000000)⟩⟩, ⟨.polynomial 45, [88, 84, 22], ⟨259, true, (38061/125000)⟩⟩, ⟨.polynomial 46, [12, 16, 66], ⟨258, true, (374891/1000000)⟩⟩, ⟨.polynomial 47, [89, 21, 65], ⟨128, true, (158251/500000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (158251/500000)⟩, ⟨258, true, (374891/1000000)⟩, ⟨259, true, (38061/125000)⟩, ⟨245, true, (420737/1000000)⟩, ⟨49, true, (377793/1000000)⟩, ⟨48, true, (304621/1000000)⟩, ⟨45, true, (424487/1000000)⟩, ⟨39, true, (157743/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [88, 87, 10], ⟨279, true, (140687/500000)⟩⟩, ⟨.polynomial 49, [31, 84, 78], ⟨345, true, (2007/6250)⟩⟩, ⟨.polynomial 50, [32, 21, 73], ⟨349, true, (388829/1000000)⟩⟩, ⟨.polynomial 51, [86, 20, 71], ⟨358, true, (169991/500000)⟩⟩, ⟨.polynomial 52, [81, 78, 32], ⟨145, true, (324427/1000000)⟩⟩, ⟨.polynomial 53, [79, 76, 25], ⟨149, true, (343217/1000000)⟩⟩, ⟨.polynomial 54, [79, 77, 16], ⟨469, true, (140687/500000)⟩⟩, ⟨.polynomial 55, [35, 75, 20], ⟨158, true, (393473/1000000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (393473/1000000)⟩, ⟨469, true, (140687/500000)⟩, ⟨149, true, (343217/1000000)⟩, ⟨145, true, (324427/1000000)⟩, ⟨358, true, (169991/500000)⟩, ⟨349, true, (388829/1000000)⟩, ⟨345, true, (2007/6250)⟩, ⟨279, true, (140687/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [77, 76, 20], ⟨568, true, (11233/40000)⟩⟩, ⟨.polynomial 57, [14, 74], ⟨248, true, (54499/500000)⟩⟩, ⟨.polynomial 58, [12, 74], ⟨59, true, (109171/1000000)⟩⟩, ⟨.polynomial 59, [44], ⟨123, true, (10577/100000)⟩⟩, ⟨.polynomial 60, [7], ⟨134, false, (675573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [78, 45, 115, 118, 113, 102, 87], ⟨167, true, (11933/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [78, 105, 49, 119, 22, 47, 12], ⟨346, true, (81929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [79, 106, 50, 120, 118, 110, 98], ⟨367, true, (373/3125)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (373/3125)⟩, ⟨346, true, (81929/500000)⟩, ⟨167, true, (11933/100000)⟩, ⟨134, false, (675573/1000000)⟩, ⟨123, true, (10577/100000)⟩, ⟨59, true, (109171/1000000)⟩, ⟨248, true, (54499/500000)⟩, ⟨568, true, (11233/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 1, 118, 120, 50, 100, 11], ⟨156, true, (180477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [80, 2, 119, 121, 115, 96, 11], ⟨169, true, (149/1000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [79, 2, 115, 122, 23, 103, 90], ⟨468, true, (132309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [78, 97, 43, 123, 48, 102, 86], ⟨567, true, (106993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [77, 1, 116, 122, 26, 121], ⟨56, true, (20413/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [78, 2, 117, 123, 76, 97], ⟨568, false, (296233/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [78, 93, 43, 37, 129, 55, 115], ⟨237, true, (124771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 34, 47, 119, 130, 117, 116], ⟨236, true, (113207/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (113207/1000000)⟩, ⟨237, true, (124771/1000000)⟩, ⟨568, false, (296233/500000)⟩, ⟨56, true, (20413/125000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨468, true, (132309/1000000)⟩, ⟨169, true, (149/1000)⟩, ⟨156, true, (180477/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [77, 101, 38, 55, 118, 109, 20], ⟨378, true, (164527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [77, 41, 115, 57, 27, 100, 95], ⟨569, true, (6537/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [77, 97, 25, 57, 78, 72], ⟨127, false, (634137/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [77, 10, 117, 118, 60, 25, 113], ⟨346, true, (44761/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [78, 11, 118, 119, 5, 111, 109], ⟨367, true, (31187/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [79, 12, 119, 120, 123, 25, 109], ⟨368, true, (74253/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [78, 4, 117, 121, 33, 122], ⟨246, true, (509/3125)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [79, 5, 118, 122, 82, 106], ⟨469, false, (295961/500000)⟩⟩]
def state9 : List Endpoint := [⟨469, false, (295961/500000)⟩, ⟨246, true, (509/3125)⟩, ⟨368, true, (74253/500000)⟩, ⟨367, true, (31187/250000)⟩, ⟨346, true, (44761/250000)⟩, ⟨127, false, (634137/1000000)⟩, ⟨569, true, (6537/50000)⟩, ⟨378, true, (164527/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨469, false, (295961/500000)⟩, ⟨246, true, (509/3125)⟩, ⟨368, true, (74253/500000)⟩, ⟨367, true, (31187/250000)⟩, ⟨346, true, (44761/250000)⟩, ⟨127, false, (634137/1000000)⟩, ⟨378, true, (164527/1000000)⟩, ⟨236, true, (113207/1000000)⟩, ⟨568, false, (296233/500000)⟩, ⟨56, true, (20413/125000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨468, true, (132309/1000000)⟩, ⟨169, true, (149/1000)⟩, ⟨156, true, (180477/1000000)⟩, ⟨167, true, (11933/100000)⟩, ⟨134, false, (675573/1000000)⟩, ⟨123, true, (10577/100000)⟩, ⟨59, true, (109171/1000000)⟩, ⟨248, true, (54499/500000)⟩, ⟨568, true, (11233/40000)⟩, ⟨158, true, (393473/1000000)⟩, ⟨469, true, (140687/500000)⟩, ⟨149, true, (343217/1000000)⟩, ⟨358, true, (169991/500000)⟩, ⟨349, true, (388829/1000000)⟩, ⟨128, true, (158251/500000)⟩, ⟨258, true, (374891/1000000)⟩, ⟨259, true, (38061/125000)⟩, ⟨245, true, (420737/1000000)⟩, ⟨49, true, (377793/1000000)⟩, ⟨48, true, (304621/1000000)⟩, ⟨45, true, (424487/1000000)⟩, ⟨39, true, (157743/500000)⟩, ⟨24, true, (32817/100000)⟩, ⟨689, true, (147547/1000000)⟩, ⟨178, true, (81023/500000)⟩, ⟨257, true, (127909/1000000)⟩, ⟨47, true, (15947/125000)⟩, ⟨146, true, (140391/1000000)⟩, ⟨379, true, (160709/1000000)⟩, ⟨268, true, (65251/500000)⟩, ⟨129, true, (61177/500000)⟩, ⟨38, true, (15361/125000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨347, true, (1689/12500)⟩, ⟨247, true, (49957/250000)⟩, ⟨234, true, (10577/100000)⟩, ⟨15, true, (10571/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨145, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨129, false, (62454981/125000000)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨38, false, (31320076193/62500000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 45, 46, 47, 48, 51, 54, 58, 59, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 128, 130, 131, 133, 134, 138, 139] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [5, 14, 94, 95, 27, 78, 76], ⟨569, true, (132797/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [60, 76, 41, 96, 46, 82, 81], ⟨467, true, (13297/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [59, 36, 95, 42, 107, 104, 103], ⟨16, true, (113219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [59, 87, 92, 47, 35, 32, 20], ⟨79, true, (96207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [60, 88, 93, 48, 11, 5, 100], ⟨267, true, (108789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [61, 89, 94, 49, 103, 102, 32], ⟨279, true, (89557/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [62, 90, 95, 50, 92, 28, 84], ⟨179, true, (10591/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [63, 91, 96, 51, 92, 28, 6], ⟨679, true, (136151/1000000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (136151/1000000)⟩, ⟨179, true, (10591/62500)⟩, ⟨279, true, (89557/250000)⟩, ⟨267, true, (108789/1000000)⟩, ⟨79, true, (96207/500000)⟩, ⟨16, true, (113219/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨569, true, (132797/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [23, 46, 96, 12, 114, 41, 113], ⟨26, true, (125373/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, true⟩, [63, 86, 15, 98, 80, 79], ⟨37, false, (595033/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [64, 87, 16, 99, 52, 76], ⟨78, false, (267199/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [65, 88, 17, 100, 101, 31], ⟨157, true, (151237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 0, 93, 96, 116, 21, 9], ⟨67, true, (13581/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 1, 94, 97, 43, 116, 115], ⟨78, true, (17897/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [66, 2, 95, 98, 32, 40, 39], ⟨278, true, (19083/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [67, 3, 96, 99, 106, 38, 102], ⟨378, true, (83923/500000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (83923/500000)⟩, ⟨278, true, (19083/100000)⟩, ⟨78, true, (17897/50000)⟩, ⟨67, true, (13581/125000)⟩, ⟨157, true, (151237/1000000)⟩, ⟨78, false, (267199/500000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨26, true, (125373/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [68, 4, 97, 100, 27, 35, 91], ⟨678, true, (68259/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [68, 10, 96, 98, 80, 75], ⟨127, false, (601093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [69, 11, 97, 99, 80, 59], ⟨279, false, (134649/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [70, 12, 98, 100, 111, 43], ⟨347, true, (36769/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [20, 12, 99, 18, 66, 27, 118], ⟨237, true, (13807/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [29, 4, 98, 31, 68, 18, 123], ⟨17, true, (138183/1000000)⟩⟩, ⟨.polynomial 61, [13, 126, 23], ⟨24, true, (381253/1000000)⟩⟩, ⟨.polynomial 62, [14, 32, 119], ⟨25, true, (381677/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (381677/1000000)⟩, ⟨24, true, (381253/1000000)⟩, ⟨17, true, (138183/1000000)⟩, ⟨237, true, (13807/100000)⟩, ⟨347, true, (36769/250000)⟩, ⟨279, false, (134649/250000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨678, true, (68259/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨25, true, (381677/1000000)⟩, ⟨24, true, (381253/1000000)⟩, ⟨17, true, (138183/1000000)⟩, ⟨237, true, (13807/100000)⟩, ⟨347, true, (36769/250000)⟩, ⟨279, false, (134649/250000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨378, true, (83923/500000)⟩, ⟨278, true, (19083/100000)⟩, ⟨78, true, (17897/50000)⟩, ⟨67, true, (13581/125000)⟩, ⟨157, true, (151237/1000000)⟩, ⟨78, false, (267199/500000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨26, true, (125373/1000000)⟩, ⟨179, true, (10591/62500)⟩, ⟨279, true, (89557/250000)⟩, ⟨267, true, (108789/1000000)⟩, ⟨79, true, (96207/500000)⟩, ⟨16, true, (113219/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨569, true, (132797/1000000)⟩, ⟨368, true, (74253/500000)⟩, ⟨367, true, (31187/250000)⟩, ⟨346, true, (44761/250000)⟩, ⟨236, true, (113207/1000000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨468, true, (132309/1000000)⟩, ⟨169, true, (149/1000)⟩, ⟨156, true, (180477/1000000)⟩, ⟨167, true, (11933/100000)⟩, ⟨134, false, (675573/1000000)⟩, ⟨123, true, (10577/100000)⟩, ⟨59, true, (109171/1000000)⟩, ⟨248, true, (54499/500000)⟩, ⟨245, true, (420737/1000000)⟩, ⟨45, true, (424487/1000000)⟩, ⟨178, true, (81023/500000)⟩, ⟨257, true, (127909/1000000)⟩, ⟨47, true, (15947/125000)⟩, ⟨379, true, (160709/1000000)⟩, ⟨129, true, (61177/500000)⟩, ⟨38, true, (15361/125000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨247, true, (49957/250000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨145, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 52, 55, 59, 60, 61, 63, 65, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 120, 121, 123, 124, 125, 127, 128, 129, 130] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [14, 10, 17], ⟨27, true, (34281/100000)⟩⟩, ⟨.polynomial 64, [94, 91, 28], ⟨48, true, (318309/1000000)⟩⟩, ⟨.polynomial 65, [41, 20, 76], ⟨49, true, (41299/100000)⟩⟩, ⟨.polynomial 66, [22, 93, 73], ⟨18, true, (299219/1000000)⟩⟩, ⟨.polynomial 67, [29, 90, 84], ⟨239, true, (299207/1000000)⟩⟩, ⟨.polynomial 68, [43, 13, 77], ⟨258, true, (411739/1000000)⟩⟩, ⟨.polynomial 69, [93, 92, 27], ⟨259, true, (318797/1000000)⟩⟩, ⟨.polynomial 70, [11, 47, 81], ⟨349, true, (80157/200000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (80157/200000)⟩, ⟨259, true, (318797/1000000)⟩, ⟨258, true, (411739/1000000)⟩, ⟨239, true, (299207/1000000)⟩, ⟨18, true, (299219/1000000)⟩, ⟨49, true, (41299/100000)⟩, ⟨48, true, (318309/1000000)⟩, ⟨27, true, (34281/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [90, 15, 80], ⟨358, true, (176923/500000)⟩⟩, ⟨.polynomial 71, [90, 31, 79], ⟨138, true, (167253/500000)⟩⟩, ⟨.polynomial 72, [91, 90, 38], ⟨139, true, (67/200)⟩⟩, ⟨.polynomial 73, [90, 31, 37], ⟨456, true, (306369/1000000)⟩⟩, ⟨.polynomial 3, [88, 86, 27], ⟨149, true, (5554/15625)⟩⟩, ⟨.polynomial 74, [24, 85, 50], ⟨158, true, (406283/1000000)⟩⟩, ⟨.polynomial 4, [109, 106, 14, 56, 80], ⟨28, true, (71351/500000)⟩⟩, ⟨.polynomial 6, [107, 106, 48, 11, 76], ⟨15, true, (2839/25000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (2839/25000)⟩, ⟨28, true, (71351/500000)⟩, ⟨158, true, (406283/1000000)⟩, ⟨149, true, (5554/15625)⟩, ⟨456, true, (306369/1000000)⟩, ⟨139, true, (67/200)⟩, ⟨138, true, (167253/500000)⟩, ⟨358, true, (176923/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [59, 106, 108, 26, 28], ⟨56, true, (88291/500000)⟩⟩, ⟨.polynomial 7, [18, 58, 111, 105, 76], ⟨29, true, (28267/200000)⟩⟩, ⟨.polynomial 8, [107, 106, 13, 52, 72], ⟨234, true, (56781/500000)⟩⟩, ⟨.polynomial 76, [63, 105, 107, 36, 24], ⟨246, true, (174683/1000000)⟩⟩, ⟨.polynomial 13, [105, 94, 12, 96, 68], ⟨347, true, (149143/1000000)⟩⟩, ⟨.polynomial 15, [104, 93, 103, 7, 72], ⟨157, true, (76741/500000)⟩⟩, ⟨.polynomial 18, [7, 13, 114, 111, 78], ⟨38, true, (71121/500000)⟩⟩, ⟨.polynomial 77, [21, 9, 19, 101, 85], ⟨148, true, (91793/500000)⟩⟩]
def state15 : List Endpoint := [⟨148, true, (91793/500000)⟩, ⟨38, true, (71121/500000)⟩, ⟨157, true, (76741/500000)⟩, ⟨347, true, (149143/1000000)⟩, ⟨246, true, (174683/1000000)⟩, ⟨234, true, (56781/500000)⟩, ⟨29, true, (28267/200000)⟩, ⟨56, true, (88291/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [6, 11, 115, 112, 87], ⟨129, true, (141693/1000000)⟩⟩, ⟨.polynomial 78, [20, 102, 18, 17, 83], ⟨359, true, (11367/62500)⟩⟩, ⟨.polynomial 20, [113, 23, 112, 62, 19, 119, 95], ⟨569, true, (32737/200000)⟩⟩, ⟨.polynomial 79, [44, 24, 43, 120, 113, 66, 96], ⟨679, true, (137161/1000000)⟩⟩, ⟨.polynomial 21, [15, 42, 3, 121, 116, 47, 87], ⟨69, true, (173273/1000000)⟩⟩, ⟨.polynomial 80, [61, 39, 110, 28, 54, 31, 42], ⟨126, true, (99181/1000000)⟩⟩, ⟨.polynomial 23, [123, 24, 120, 65, 28, 117, 98], ⟨468, true, (163091/1000000)⟩⟩, ⟨.polynomial 81, [41, 25, 40, 118, 121, 69, 99], ⟨678, true, (68513/500000)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (68513/500000)⟩, ⟨468, true, (163091/1000000)⟩, ⟨126, true, (99181/1000000)⟩, ⟨69, true, (173273/1000000)⟩, ⟨679, true, (137161/1000000)⟩, ⟨569, true, (32737/200000)⟩, ⟨359, true, (11367/62500)⟩, ⟨129, true, (141693/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [23, 46, 124, 57, 9, 119, 98], ⟨268, true, (34869/200000)⟩⟩, ⟨.polynomial 27, [109, 7, 107, 116, 20, 115, 86], ⟨179, true, (176451/1000000)⟩⟩, ⟨.polynomial 82, [128, 57, 36, 59, 33, 115, 40], ⟨36, true, (24591/250000)⟩⟩, ⟨.polynomial 28, [112, 38, 28, 14, 123, 117, 95], ⟨379, true, (2829/15625)⟩⟩, ⟨.polynomial 30, [118, 12, 108, 121, 27, 112, 85], ⟨378, true, (43191/250000)⟩⟩, ⟨.polynomial 31, [21, 6, 23, 130, 33, 25, 99], ⟨146, true, (43217/250000)⟩⟩, ⟨.polynomial 32, [22, 113, 34, 117, 130, 114, 85], ⟨47, true, (8181/62500)⟩⟩, ⟨.polynomial 83, [20, 12, 31, 126, 34, 27, 97], ⟨356, true, (172443/1000000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (172443/1000000)⟩, ⟨47, true, (8181/62500)⟩, ⟨146, true, (43217/250000)⟩, ⟨378, true, (43191/250000)⟩, ⟨379, true, (2829/15625)⟩, ⟨36, true, (24591/250000)⟩, ⟨179, true, (176451/1000000)⟩, ⟨268, true, (34869/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨356, true, (172443/1000000)⟩, ⟨47, true, (8181/62500)⟩, ⟨146, true, (43217/250000)⟩, ⟨378, true, (43191/250000)⟩, ⟨379, true, (2829/15625)⟩, ⟨36, true, (24591/250000)⟩, ⟨179, true, (176451/1000000)⟩, ⟨268, true, (34869/200000)⟩, ⟨678, true, (68513/500000)⟩, ⟨468, true, (163091/1000000)⟩, ⟨126, true, (99181/1000000)⟩, ⟨69, true, (173273/1000000)⟩, ⟨679, true, (137161/1000000)⟩, ⟨569, true, (32737/200000)⟩, ⟨129, true, (141693/1000000)⟩, ⟨38, true, (71121/500000)⟩, ⟨157, true, (76741/500000)⟩, ⟨347, true, (149143/1000000)⟩, ⟨246, true, (174683/1000000)⟩, ⟨234, true, (56781/500000)⟩, ⟨56, true, (88291/500000)⟩, ⟨15, true, (2839/25000)⟩, ⟨149, true, (5554/15625)⟩, ⟨456, true, (306369/1000000)⟩, ⟨139, true, (67/200)⟩, ⟨138, true, (167253/500000)⟩, ⟨349, true, (80157/200000)⟩, ⟨239, true, (299207/1000000)⟩, ⟨18, true, (299219/1000000)⟩, ⟨48, true, (318309/1000000)⟩, ⟨27, true, (34281/100000)⟩, ⟨17, true, (138183/1000000)⟩, ⟨237, true, (13807/100000)⟩, ⟨279, false, (134649/250000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨67, true, (13581/125000)⟩, ⟨78, false, (267199/500000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨26, true, (125373/1000000)⟩, ⟨267, true, (108789/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨368, true, (74253/500000)⟩, ⟨367, true, (31187/250000)⟩, ⟨346, true, (44761/250000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨156, true, (180477/1000000)⟩, ⟨167, true, (11933/100000)⟩, ⟨134, false, (675573/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨247, true, (49957/250000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨145, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 32, 35, 36, 38, 39, 42, 43, 45, 46, 50, 52, 53, 54, 57, 60, 62, 63, 64, 66, 69, 70, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [19, 76, 93, 87, 27, 84, 57], ⟨257, true, (32807/250000)⟩⟩, ⟨.polynomial 34, [84, 32, 98, 82, 30, 17, 70], ⟨178, true, (182967/1000000)⟩⟩, ⟨.polynomial 84, [24, 43, 26, 11, 28, 77, 49], ⟨689, true, (107091/500000)⟩⟩, ⟨.polynomial 39, [8, 101, 46], ⟨34, true, (46301/125000)⟩⟩, ⟨.polynomial 85, [9, 39, 46], ⟨37, true, (4147/12500)⟩⟩, ⟨.polynomial 40, [10, 16, 90], ⟨39, true, (364637/1000000)⟩⟩, ⟨.polynomial 41, [7, 54, 90], ⟨45, true, (427807/1000000)⟩⟩, ⟨.polynomial 42, [105, 102, 16], ⟨48, true, (349091/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (349091/1000000)⟩, ⟨45, true, (427807/1000000)⟩, ⟨39, true, (364637/1000000)⟩, ⟨37, true, (4147/12500)⟩, ⟨34, true, (46301/125000)⟩, ⟨689, true, (107091/500000)⟩, ⟨178, true, (182967/1000000)⟩, ⟨257, true, (32807/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 86, [103, 19, 5], ⟨89, true, (96091/200000)⟩⟩, ⟨.polynomial 44, [58, 8, 93], ⟨245, true, (53007/125000)⟩⟩, ⟨.polynomial 87, [102, 20, 55], ⟨125, true, (186329/500000)⟩⟩, ⟨.polynomial 45, [103, 102, 24], ⟨259, true, (69937/200000)⟩⟩, ⟨.polynomial 88, [22, 51, 58], ⟨127, true, (3273/10000)⟩⟩, ⟨.polynomial 47, [23, 20, 88], ⟨128, true, (183263/500000)⟩⟩, ⟨.polynomial 89, [21, 105, 11], ⟨289, true, (481527/1000000)⟩⟩, ⟨.polynomial 49, [32, 102, 99], ⟨345, true, (335143/1000000)⟩⟩]
def state19 : List Endpoint := [⟨345, true, (335143/1000000)⟩, ⟨289, true, (481527/1000000)⟩, ⟨128, true, (183263/500000)⟩, ⟨127, true, (3273/10000)⟩, ⟨259, true, (69937/200000)⟩, ⟨125, true, (186329/500000)⟩, ⟨245, true, (53007/125000)⟩, ⟨89, true, (96091/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [33, 20, 95], ⟨349, true, (423199/1000000)⟩⟩, ⟨.polynomial 51, [104, 20, 94], ⟨358, true, (89691/250000)⟩⟩, ⟨.polynomial 51, [105, 74, 21], ⟨578, false, (132419/500000)⟩⟩, ⟨.polynomial 52, [103, 100, 35], ⟨145, true, (169741/500000)⟩⟩, ⟨.polynomial 53, [101, 73, 26], ⟨479, false, (268549/1000000)⟩⟩, ⟨.polynomial 53, [102, 100, 27], ⟨149, true, (362451/1000000)⟩⟩, ⟨.polynomial 54, [62, 101, 34], ⟨469, true, (336537/1000000)⟩⟩, ⟨.polynomial 55, [39, 100, 21], ⟨158, true, (429449/1000000)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (429449/1000000)⟩, ⟨469, true, (336537/1000000)⟩, ⟨149, true, (362451/1000000)⟩, ⟨479, false, (268549/1000000)⟩, ⟨145, true, (169741/500000)⟩, ⟨578, false, (132419/500000)⟩, ⟨358, true, (89691/250000)⟩, ⟨349, true, (423199/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [68, 101, 32], ⟨568, true, (337019/1000000)⟩⟩, ⟨.polynomial 57, [17, 99], ⟨248, true, (124911/1000000)⟩⟩, ⟨.polynomial 90, [56, 62], ⟨28, true, (163731/1000000)⟩⟩, ⟨.polynomial 58, [15, 100], ⟨59, true, (1003/8000)⟩⟩, ⟨.polynomial 91, [58, 61], ⟨29, true, (6493/40000)⟩⟩, ⟨.polynomial 60, [9], ⟨134, false, (330259/500000)⟩⟩, ⟨.polynomial 92, [14], ⟨135, false, (664857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [105, 49, 129, 69, 52, 20, 11], ⟨156, true, (193353/1000000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (193353/1000000)⟩, ⟨135, false, (664857/1000000)⟩, ⟨134, false, (330259/500000)⟩, ⟨29, true, (6493/40000)⟩, ⟨59, true, (1003/8000)⟩, ⟨28, true, (163731/1000000)⟩, ⟨248, true, (124911/1000000)⟩, ⟨568, true, (337019/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [106, 50, 130, 70, 63, 19, 113], ⟨167, true, (69091/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [106, 125, 53, 71, 29, 52, 17], ⟨346, true, (24037/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [107, 126, 54, 72, 29, 66, 121], ⟨367, true, (27793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [107, 1, 133, 40, 131, 59, 13], ⟨169, true, (160653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [72, 44, 131, 71, 103, 17], ⟨568, false, (144773/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [103, 34, 48, 132, 137, 131, 64], ⟨236, true, (115403/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [100, 6, 48, 130, 132, 20, 63], ⟨368, true, (80147/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [72, 51, 130, 78, 102, 18], ⟨469, false, (145341/250000)⟩⟩]
def state22 : List Endpoint := [⟨469, false, (145341/250000)⟩, ⟨368, true, (80147/500000)⟩, ⟨236, true, (115403/1000000)⟩, ⟨568, false, (144773/250000)⟩, ⟨169, true, (160653/1000000)⟩, ⟨367, true, (27793/200000)⟩, ⟨346, true, (24037/125000)⟩, ⟨167, true, (69091/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [99, 37, 131, 47, 139, 68, 136], ⟨16, true, (115417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [99, 125, 128, 58, 3, 59, 133], ⟨267, true, (111243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [100, 126, 129, 59, 66, 20, 120], ⟨179, true, (182643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [101, 127, 130, 60, 128, 20, 56], ⟨679, true, (155553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [14, 46, 130, 10, 28, 13], ⟨356, false, (70011/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [14, 13, 131, 45, 15, 25], ⟨146, false, (349321/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [102, 123, 49, 133, 61, 113], ⟨78, false, (265503/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [103, 124, 50, 134, 41, 19, 38], ⟨79, true, (114773/500000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (114773/500000)⟩, ⟨78, false, (265503/500000)⟩, ⟨146, false, (349321/1000000)⟩, ⟨356, false, (70011/200000)⟩, ⟨679, true, (155553/1000000)⟩, ⟨179, true, (182643/1000000)⟩, ⟨267, true, (111243/1000000)⟩, ⟨16, true, (115417/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨79, true, (114773/500000)⟩, ⟨78, false, (265503/500000)⟩, ⟨146, false, (349321/1000000)⟩, ⟨356, false, (70011/200000)⟩, ⟨679, true, (155553/1000000)⟩, ⟨179, true, (182643/1000000)⟩, ⟨267, true, (111243/1000000)⟩, ⟨16, true, (115417/1000000)⟩, ⟨469, false, (145341/250000)⟩, ⟨368, true, (80147/500000)⟩, ⟨236, true, (115403/1000000)⟩, ⟨568, false, (144773/250000)⟩, ⟨169, true, (160653/1000000)⟩, ⟨367, true, (27793/200000)⟩, ⟨346, true, (24037/125000)⟩, ⟨167, true, (69091/500000)⟩, ⟨156, true, (193353/1000000)⟩, ⟨135, false, (664857/1000000)⟩, ⟨134, false, (330259/500000)⟩, ⟨29, true, (6493/40000)⟩, ⟨59, true, (1003/8000)⟩, ⟨28, true, (163731/1000000)⟩, ⟨248, true, (124911/1000000)⟩, ⟨568, true, (337019/1000000)⟩, ⟨158, true, (429449/1000000)⟩, ⟨358, true, (89691/250000)⟩, ⟨349, true, (423199/1000000)⟩, ⟨289, true, (481527/1000000)⟩, ⟨128, true, (183263/500000)⟩, ⟨259, true, (69937/200000)⟩, ⟨245, true, (53007/125000)⟩, ⟨48, true, (349091/1000000)⟩, ⟨45, true, (427807/1000000)⟩, ⟨178, true, (182967/1000000)⟩, ⟨257, true, (32807/250000)⟩, ⟨47, true, (8181/62500)⟩, ⟨378, true, (43191/250000)⟩, ⟨379, true, (2829/15625)⟩, ⟨468, true, (163091/1000000)⟩, ⟨129, true, (141693/1000000)⟩, ⟨234, true, (56781/500000)⟩, ⟨56, true, (88291/500000)⟩, ⟨15, true, (2839/25000)⟩, ⟨456, true, (306369/1000000)⟩, ⟨138, true, (167253/500000)⟩, ⟨239, true, (299207/1000000)⟩, ⟨18, true, (299219/1000000)⟩, ⟨27, true, (34281/100000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨247, true, (49957/250000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨145, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30, 31, 33, 34, 36, 38, 40, 41, 46, 47, 49, 51, 52, 57, 62, 67, 68, 69, 71, 73, 75, 76, 78, 82, 85, 88, 92, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [60, 81, 36, 91, 17, 59], ⟨137, false, (108851/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [61, 82, 37, 92, 93, 25], ⟨157, true, (157543/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 17, 15, 92, 106, 105, 49], ⟨26, true, (67843/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 1, 88, 91, 105, 44, 10], ⟨67, true, (111323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [62, 2, 89, 92, 97, 29, 48], ⟨378, true, (180687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [63, 3, 90, 93, 43, 28, 84], ⟨678, true, (77853/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [63, 11, 89, 91, 28, 34, 33], ⟨278, true, (114161/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [64, 12, 90, 92, 74, 46], ⟨279, false, (535253/1000000)⟩⟩]
def state24 : List Endpoint := [⟨279, false, (535253/1000000)⟩, ⟨278, true, (114161/500000)⟩, ⟨678, true, (77853/500000)⟩, ⟨378, true, (180687/1000000)⟩, ⟨67, true, (111323/1000000)⟩, ⟨26, true, (67843/500000)⟩, ⟨157, true, (157543/1000000)⟩, ⟨137, false, (108851/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [65, 13, 91, 93, 102, 34], ⟨347, true, (153017/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [17, 13, 92, 59, 49, 19, 54], ⟨237, true, (5913/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [21, 4, 91, 61, 52, 17, 56], ⟨17, true, (463/3125)⟩⟩, ⟨.polynomial 63, [8, 7, 17], ⟨27, true, (89563/250000)⟩⟩, ⟨.polynomial 65, [47, 12, 95], ⟨49, true, (226721/500000)⟩⟩, ⟨.polynomial 66, [20, 112, 92], ⟨18, true, (301417/1000000)⟩⟩, ⟨.polynomial 67, [24, 109, 103], ⟨239, true, (301403/1000000)⟩⟩, ⟨.polynomial 68, [49, 8, 96], ⟨258, true, (9051/20000)⟩⟩]
def state25 : List Endpoint := [⟨258, true, (9051/20000)⟩, ⟨239, true, (301403/1000000)⟩, ⟨18, true, (301417/1000000)⟩, ⟨49, true, (226721/500000)⟩, ⟨27, true, (89563/250000)⟩, ⟨17, true, (463/3125)⟩, ⟨237, true, (5913/40000)⟩, ⟨347, true, (153017/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [7, 53, 99], ⟨349, true, (427073/1000000)⟩⟩, ⟨.polynomial 1, [108, 12, 98], ⟨358, true, (366687/1000000)⟩⟩, ⟨.polynomial 1, [78, 109, 13], ⟨578, false, (51383/200000)⟩⟩, ⟨.polynomial 71, [109, 28, 98], ⟨138, true, (173147/500000)⟩⟩, ⟨.polynomial 72, [110, 109, 32], ⟨139, true, (346653/1000000)⟩⟩, ⟨.polynomial 3, [106, 104, 26], ⟨149, true, (368643/1000000)⟩⟩, ⟨.polynomial 93, [72, 105, 26], ⟨469, true, (354929/1000000)⟩⟩, ⟨.polynomial 74, [21, 104, 56], ⟨158, true, (43351/100000)⟩⟩]
def state26 : List Endpoint := [⟨158, true, (43351/100000)⟩, ⟨469, true, (354929/1000000)⟩, ⟨149, true, (368643/1000000)⟩, ⟨139, true, (346653/1000000)⟩, ⟨138, true, (173147/500000)⟩, ⟨578, false, (51383/200000)⟩, ⟨358, true, (366687/1000000)⟩, ⟨349, true, (427073/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [75, 105, 18], ⟨568, true, (355699/1000000)⟩⟩, ⟨.polynomial 6, [126, 125, 45, 11, 95], ⟨15, true, (59773/500000)⟩⟩, ⟨.polynomial 75, [78, 125, 127, 22, 27], ⟨56, true, (90603/500000)⟩⟩, ⟨.polynomial 8, [125, 124, 12, 49, 90], ⟨234, true, (14931/125000)⟩⟩, ⟨.polynomial 76, [81, 123, 125, 34, 20], ⟨246, true, (35791/200000)⟩⟩, ⟨.polynomial 13, [123, 112, 12, 114, 86], ⟨347, true, (153687/1000000)⟩⟩, ⟨.polynomial 15, [122, 111, 121, 6, 90], ⟨157, true, (31651/200000)⟩⟩, ⟨.polynomial 18, [52, 13, 132, 129, 96], ⟨38, true, (154043/1000000)⟩⟩]
def state27 : List Endpoint := [⟨38, true, (154043/1000000)⟩, ⟨157, true, (31651/200000)⟩, ⟨347, true, (153687/1000000)⟩, ⟨246, true, (35791/200000)⟩, ⟨234, true, (14931/125000)⟩, ⟨56, true, (90603/500000)⟩, ⟨15, true, (59773/500000)⟩, ⟨568, true, (355699/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨38, true, (154043/1000000)⟩, ⟨157, true, (31651/200000)⟩, ⟨347, true, (153687/1000000)⟩, ⟨246, true, (35791/200000)⟩, ⟨234, true, (14931/125000)⟩, ⟨56, true, (90603/500000)⟩, ⟨15, true, (59773/500000)⟩, ⟨568, true, (355699/1000000)⟩, ⟨158, true, (43351/100000)⟩, ⟨469, true, (354929/1000000)⟩, ⟨149, true, (368643/1000000)⟩, ⟨139, true, (346653/1000000)⟩, ⟨138, true, (173147/500000)⟩, ⟨578, false, (51383/200000)⟩, ⟨358, true, (366687/1000000)⟩, ⟨349, true, (427073/1000000)⟩, ⟨258, true, (9051/20000)⟩, ⟨239, true, (301403/1000000)⟩, ⟨18, true, (301417/1000000)⟩, ⟨49, true, (226721/500000)⟩, ⟨27, true, (89563/250000)⟩, ⟨17, true, (463/3125)⟩, ⟨237, true, (5913/40000)⟩, ⟨279, false, (535253/1000000)⟩, ⟨678, true, (77853/500000)⟩, ⟨378, true, (180687/1000000)⟩, ⟨67, true, (111323/1000000)⟩, ⟨26, true, (67843/500000)⟩, ⟨78, false, (265503/500000)⟩, ⟨146, false, (349321/1000000)⟩, ⟨356, false, (70011/200000)⟩, ⟨679, true, (155553/1000000)⟩, ⟨267, true, (111243/1000000)⟩, ⟨16, true, (115417/1000000)⟩, ⟨368, true, (80147/500000)⟩, ⟨236, true, (115403/1000000)⟩, ⟨367, true, (27793/200000)⟩, ⟨346, true, (24037/125000)⟩, ⟨167, true, (69091/500000)⟩, ⟨156, true, (193353/1000000)⟩, ⟨134, false, (330259/500000)⟩, ⟨29, true, (6493/40000)⟩, ⟨259, true, (69937/200000)⟩, ⟨245, true, (53007/125000)⟩, ⟨48, true, (349091/1000000)⟩, ⟨45, true, (427807/1000000)⟩, ⟨456, true, (306369/1000000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨124, false, (4916928299/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨35, false, (390481/500000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 33, 34, 35, 36, 38, 39, 41, 42, 45, 46, 47, 48, 50, 51, 61, 62, 63, 64, 75, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [41, 10, 96, 93, 69], ⟨129, true, (76773/500000)⟩⟩, ⟨.polynomial 78, [18, 84, 43, 16, 65], ⟨359, true, (8293/40000)⟩⟩, ⟨.polynomial 20, [94, 21, 93, 47, 44, 100, 77], ⟨569, true, (87127/500000)⟩⟩, ⟨.polynomial 21, [13, 30, 2, 101, 96, 36, 68], ⟨69, true, (45887/250000)⟩⟩, ⟨.polynomial 23, [102, 20, 99, 47, 48, 96, 78], ⟨468, true, (43427/250000)⟩⟩, ⟨.polynomial 25, [19, 32, 102, 40, 5, 97, 77], ⟨268, true, (36921/200000)⟩⟩, ⟨.polynomial 27, [88, 4, 86, 95, 16, 94, 65], ⟨179, true, (22903/125000)⟩⟩, ⟨.polynomial 82, [106, 43, 28, 42, 27, 94, 54], ⟨36, true, (105373/1000000)⟩⟩]
def state28 : List Endpoint := [⟨36, true, (105373/1000000)⟩, ⟨179, true, (22903/125000)⟩, ⟨268, true, (36921/200000)⟩, ⟨468, true, (43427/250000)⟩, ⟨69, true, (45887/250000)⟩, ⟨569, true, (87127/500000)⟩, ⟨359, true, (8293/40000)⟩, ⟨129, true, (76773/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [91, 30, 50, 10, 101, 96, 74], ⟨379, true, (3827/20000)⟩⟩, ⟨.polynomial 95, [108, 18, 8, 107, 105, 12, 38], ⟨29, true, (36603/200000)⟩⟩, ⟨.polynomial 31, [16, 5, 18, 108, 28, 56, 78], ⟨146, true, (44809/250000)⟩⟩, ⟨.polynomial 32, [17, 92, 29, 96, 108, 93, 65], ⟨47, true, (16483/125000)⟩⟩, ⟨.polynomial 96, [112, 19, 106, 17, 12, 104, 42], ⟨28, true, (36713/200000)⟩⟩, ⟨.polynomial 83, [17, 10, 28, 105, 30, 59, 77], ⟨356, true, (178689/1000000)⟩⟩, ⟨.polynomial 33, [18, 91, 107, 102, 31, 99, 72], ⟨257, true, (132187/1000000)⟩⟩, ⟨.polynomial 97, [115, 53, 37, 48, 35, 102, 63], ⟨126, true, (53131/500000)⟩⟩]
def state29 : List Endpoint := [⟨126, true, (53131/500000)⟩, ⟨257, true, (132187/1000000)⟩, ⟨356, true, (178689/1000000)⟩, ⟨28, true, (36713/200000)⟩, ⟨47, true, (16483/125000)⟩, ⟨146, true, (44809/250000)⟩, ⟨29, true, (36603/200000)⟩, ⟨379, true, (3827/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [100, 37, 113, 98, 60, 17, 86], ⟨178, true, (96787/500000)⟩⟩, ⟨.polynomial 84, [27, 51, 28, 12, 32, 93, 57], ⟨689, true, (120379/500000)⟩⟩, ⟨.polynomial 39, [10, 116, 55], ⟨34, true, (390669/1000000)⟩⟩, ⟨.polynomial 85, [11, 45, 55], ⟨37, true, (355661/1000000)⟩⟩, ⟨.polynomial 40, [12, 16, 106], ⟨39, true, (381921/1000000)⟩⟩, ⟨.polynomial 41, [9, 72, 106], ⟨45, true, (17151/40000)⟩⟩, ⟨.polynomial 42, [120, 117, 17], ⟨48, true, (89927/250000)⟩⟩, ⟨.polynomial 86, [118, 19, 5], ⟨89, true, (258653/500000)⟩⟩]
def state30 : List Endpoint := [⟨89, true, (258653/500000)⟩, ⟨48, true, (89927/250000)⟩, ⟨45, true, (17151/40000)⟩, ⟨39, true, (381921/1000000)⟩, ⟨37, true, (355661/1000000)⟩, ⟨34, true, (390669/1000000)⟩, ⟨689, true, (120379/500000)⟩, ⟨178, true, (96787/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 98, [27, 8, 13], ⟨124, true, (464453/1000000)⟩⟩, ⟨.polynomial 87, [117, 9, 64], ⟨125, true, (78523/200000)⟩⟩, ⟨.polynomial 45, [118, 117, 23], ⟨259, true, (180127/500000)⟩⟩, ⟨.polynomial 88, [11, 59, 65], ⟨127, true, (355687/1000000)⟩⟩, ⟨.polynomial 47, [12, 22, 104], ⟨128, true, (383867/1000000)⟩⟩, ⟨.polynomial 89, [23, 120, 11], ⟨289, true, (518363/1000000)⟩⟩, ⟨.polynomial 49, [32, 118, 115], ⟨345, true, (339687/1000000)⟩⟩, ⟨.polynomial 99, [68, 118, 20], ⟨134, true, (116133/250000)⟩⟩]
def state31 : List Endpoint := [⟨134, true, (116133/250000)⟩, ⟨345, true, (339687/1000000)⟩, ⟨289, true, (518363/1000000)⟩, ⟨128, true, (383867/1000000)⟩, ⟨127, true, (355687/1000000)⟩, ⟨259, true, (180127/500000)⟩, ⟨125, true, (78523/200000)⟩, ⟨124, true, (464453/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 50, [34, 23, 112], ⟨349, true, (438037/1000000)⟩⟩, ⟨.polynomial 52, [118, 115, 34], ⟨145, true, (68851/200000)⟩⟩, ⟨.polynomial 53, [116, 89, 27], ⟨479, false, (16361/62500)⟩⟩, ⟨.polynomial 53, [117, 115, 28], ⟨149, true, (46153/125000)⟩⟩, ⟨.polynomial 55, [37, 114, 19], ⟨158, true, (444829/1000000)⟩⟩, ⟨.polynomial 57, [14, 112], ⟨248, true, (128709/1000000)⟩⟩, ⟨.polynomial 58, [11, 112], ⟨59, true, (25833/200000)⟩⟩, ⟨.polynomial 59, [43], ⟨123, true, (14931/125000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (14931/125000)⟩, ⟨59, true, (25833/200000)⟩, ⟨248, true, (128709/1000000)⟩, ⟨158, true, (444829/1000000)⟩, ⟨149, true, (46153/125000)⟩, ⟨479, false, (16361/62500)⟩, ⟨145, true, (68851/200000)⟩, ⟨349, true, (438037/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 60, [6], ⟨134, false, (131149/200000)⟩⟩, ⟨.polynomial 60, [9], ⟨145, false, (133867/250000)⟩⟩, ⟨.polynomial 92, [11], ⟨135, false, (660313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [118, 46, 141, 70, 49, 17, 9], ⟨156, true, (204613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [119, 47, 142, 71, 65, 16, 126], ⟨167, true, (36303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [119, 137, 50, 72, 26, 49, 14], ⟨346, true, (8137/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [120, 138, 51, 73, 26, 68, 134], ⟨367, true, (36341/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [120, 1, 145, 39, 143, 58, 11], ⟨169, true, (165741/1000000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (165741/1000000)⟩, ⟨367, true, (36341/250000)⟩, ⟨346, true, (8137/40000)⟩, ⟨167, true, (36303/250000)⟩, ⟨156, true, (204613/1000000)⟩, ⟨135, false, (660313/1000000)⟩, ⟨145, false, (133867/250000)⟩, ⟨134, false, (131149/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨169, true, (165741/1000000)⟩, ⟨367, true, (36341/250000)⟩, ⟨346, true, (8137/40000)⟩, ⟨167, true, (36303/250000)⟩, ⟨156, true, (204613/1000000)⟩, ⟨135, false, (660313/1000000)⟩, ⟨145, false, (133867/250000)⟩, ⟨134, false, (131149/200000)⟩, ⟨123, true, (14931/125000)⟩, ⟨59, true, (25833/200000)⟩, ⟨248, true, (128709/1000000)⟩, ⟨158, true, (444829/1000000)⟩, ⟨149, true, (46153/125000)⟩, ⟨479, false, (16361/62500)⟩, ⟨145, true, (68851/200000)⟩, ⟨349, true, (438037/1000000)⟩, ⟨134, true, (116133/250000)⟩, ⟨345, true, (339687/1000000)⟩, ⟨289, true, (518363/1000000)⟩, ⟨128, true, (383867/1000000)⟩, ⟨259, true, (180127/500000)⟩, ⟨124, true, (464453/1000000)⟩, ⟨89, true, (258653/500000)⟩, ⟨48, true, (89927/250000)⟩, ⟨45, true, (17151/40000)⟩, ⟨39, true, (381921/1000000)⟩, ⟨689, true, (120379/500000)⟩, ⟨178, true, (96787/500000)⟩, ⟨126, true, (53131/500000)⟩, ⟨257, true, (132187/1000000)⟩, ⟨356, true, (178689/1000000)⟩, ⟨28, true, (36713/200000)⟩, ⟨47, true, (16483/125000)⟩, ⟨146, true, (44809/250000)⟩, ⟨29, true, (36603/200000)⟩, ⟨379, true, (3827/20000)⟩, ⟨36, true, (105373/1000000)⟩, ⟨268, true, (36921/200000)⟩, ⟨468, true, (43427/250000)⟩, ⟨69, true, (45887/250000)⟩, ⟨569, true, (87127/500000)⟩, ⟨38, true, (154043/1000000)⟩, ⟨347, true, (153687/1000000)⟩, ⟨234, true, (14931/125000)⟩, ⟨15, true, (59773/500000)⟩, ⟨568, true, (355699/1000000)⟩, ⟨469, true, (354929/1000000)⟩, ⟨139, true, (346653/1000000)⟩, ⟨138, true, (173147/500000)⟩, ⟨578, false, (51383/200000)⟩, ⟨358, true, (366687/1000000)⟩, ⟨239, true, (301403/1000000)⟩, ⟨18, true, (301417/1000000)⟩, ⟨27, true, (89563/250000)⟩, ⟨279, false, (535253/1000000)⟩, ⟨678, true, (77853/500000)⟩, ⟨378, true, (180687/1000000)⟩, ⟨67, true, (111323/1000000)⟩, ⟨78, false, (265503/500000)⟩, ⟨679, true, (155553/1000000)⟩, ⟨267, true, (111243/1000000)⟩, ⟨456, true, (306369/1000000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨138, false, (80203343887/125000000000)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (234699/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 48, 50, 52, 54, 55, 57, 59, 60, 61, 62, 65, 66, 68, 71, 72, 73, 74, 76, 79, 80, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [58, 55, 108, 57, 82, 49], ⟨568, false, (71453/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 27, 40, 109, 114, 108, 52], ⟨236, true, (115641/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [80, 6, 30, 107, 109, 52, 50], ⟨368, true, (4139/25000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [57, 62, 107, 63, 82, 16], ⟨469, false, (574553/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [79, 30, 108, 41, 116, 56, 113], ⟨16, true, (14457/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [79, 103, 106, 47, 52, 17, 97], ⟨179, true, (11617/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [80, 104, 107, 48, 105, 52, 46], ⟨679, true, (162443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [14, 40, 107, 9, 24, 12], ⟨356, false, (67601/200000)⟩⟩]
def state34 : List Endpoint := [⟨356, false, (67601/200000)⟩, ⟨679, true, (162443/1000000)⟩, ⟨179, true, (11617/62500)⟩, ⟨16, true, (14457/125000)⟩, ⟨469, false, (574553/1000000)⟩, ⟨368, true, (4139/25000)⟩, ⟨236, true, (115641/1000000)⟩, ⟨568, false, (71453/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [13, 12, 108, 38, 15, 22], ⟨146, false, (6749/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [81, 100, 65, 110, 50, 91], ⟨78, false, (264469/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [82, 101, 66, 111, 35, 19, 32], ⟨79, true, (30187/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [83, 102, 67, 112, 9, 116, 48], ⟨267, true, (1766/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [84, 103, 68, 113, 17, 83], ⟨137, false, (67663/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [85, 104, 69, 114, 115, 24], ⟨157, true, (80119/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 17, 15, 114, 127, 126, 67], ⟨26, true, (34643/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 1, 110, 113, 38, 125, 67], ⟨78, true, (96761/250000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (96761/250000)⟩, ⟨26, true, (34643/250000)⟩, ⟨157, true, (80119/500000)⟩, ⟨137, false, (67663/125000)⟩, ⟨267, true, (1766/15625)⟩, ⟨79, true, (30187/125000)⟩, ⟨78, false, (264469/500000)⟩, ⟨146, false, (6749/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [22, 2, 111, 114, 119, 66, 64], ⟨378, true, (7381/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [23, 3, 112, 115, 55, 62, 106], ⟨678, true, (162777/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [88, 12, 111, 113, 129, 13, 57], ⟨67, true, (14071/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [89, 13, 112, 114, 40, 125], ⟨247, true, (200253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [90, 14, 113, 115, 30, 39, 38], ⟨278, true, (60043/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [91, 15, 114, 116, 37, 36], ⟨347, true, (7801/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [18, 15, 115, 86, 65, 20, 73], ⟨237, true, (15111/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [22, 5, 114, 88, 67, 18, 75], ⟨17, true, (151533/1000000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (151533/1000000)⟩, ⟨237, true, (15111/100000)⟩, ⟨347, true, (7801/50000)⟩, ⟨278, true, (60043/250000)⟩, ⟨247, true, (200253/1000000)⟩, ⟨67, true, (14071/125000)⟩, ⟨678, true, (162777/1000000)⟩, ⟨378, true, (7381/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨17, true, (151533/1000000)⟩, ⟨237, true, (15111/100000)⟩, ⟨347, true, (7801/50000)⟩, ⟨278, true, (60043/250000)⟩, ⟨247, true, (200253/1000000)⟩, ⟨67, true, (14071/125000)⟩, ⟨678, true, (162777/1000000)⟩, ⟨378, true, (7381/40000)⟩, ⟨78, true, (96761/250000)⟩, ⟨26, true, (34643/250000)⟩, ⟨157, true, (80119/500000)⟩, ⟨267, true, (1766/15625)⟩, ⟨79, true, (30187/125000)⟩, ⟨78, false, (264469/500000)⟩, ⟨146, false, (6749/20000)⟩, ⟨356, false, (67601/200000)⟩, ⟨679, true, (162443/1000000)⟩, ⟨179, true, (11617/62500)⟩, ⟨16, true, (14457/125000)⟩, ⟨368, true, (4139/25000)⟩, ⟨236, true, (115641/1000000)⟩, ⟨169, true, (165741/1000000)⟩, ⟨367, true, (36341/250000)⟩, ⟨346, true, (8137/40000)⟩, ⟨167, true, (36303/250000)⟩, ⟨156, true, (204613/1000000)⟩, ⟨135, false, (660313/1000000)⟩, ⟨134, false, (131149/200000)⟩, ⟨123, true, (14931/125000)⟩, ⟨59, true, (25833/200000)⟩, ⟨248, true, (128709/1000000)⟩, ⟨259, true, (180127/500000)⟩, ⟨48, true, (89927/250000)⟩, ⟨45, true, (17151/40000)⟩, ⟨178, true, (96787/500000)⟩, ⟨257, true, (132187/1000000)⟩, ⟨356, true, (178689/1000000)⟩, ⟨28, true, (36713/200000)⟩, ⟨47, true, (16483/125000)⟩, ⟨146, true, (44809/250000)⟩, ⟨29, true, (36603/200000)⟩, ⟨379, true, (3827/20000)⟩, ⟨36, true, (105373/1000000)⟩, ⟨456, true, (306369/1000000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨467, true, (13297/125000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨345, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 44, 47, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [9, 5, 11], ⟨27, true, (91041/250000)⟩⟩, ⟨.polynomial 100, [43, 6, 23], ⟨37, true, (72661/200000)⟩⟩, ⟨.polynomial 65, [40, 14, 76], ⟨49, true, (11659/25000)⟩⟩, ⟨.polynomial 101, [66, 11, 75], ⟨57, false, (375961/1000000)⟩⟩, ⟨.polynomial 66, [22, 92, 74], ⟨18, true, (37707/125000)⟩⟩, ⟨.polynomial 67, [25, 89, 85], ⟨239, true, (301641/1000000)⟩⟩, ⟨.polynomial 102, [10, 41, 85], ⟨245, true, (2659/6250)⟩⟩, ⟨.polynomial 68, [42, 10, 79], ⟨258, true, (465359/1000000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (465359/1000000)⟩, ⟨245, true, (2659/6250)⟩, ⟨239, true, (301641/1000000)⟩, ⟨18, true, (37707/125000)⟩, ⟨57, false, (375961/1000000)⟩, ⟨49, true, (11659/25000)⟩, ⟨37, true, (72661/200000)⟩, ⟨27, true, (91041/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 0, [10, 90, 87], ⟨345, true, (17101/50000)⟩⟩, ⟨.polynomial 103, [32, 90, 48], ⟨134, true, (475661/1000000)⟩⟩, ⟨.polynomial 70, [12, 51, 84], ⟨349, true, (44037/100000)⟩⟩, ⟨.polynomial 104, [47, 92, 36], ⟨135, true, (238151/500000)⟩⟩, ⟨.polynomial 1, [94, 19, 84], ⟨358, true, (14821/40000)⟩⟩, ⟨.polynomial 71, [94, 32, 83], ⟨138, true, (8789/25000)⟩⟩, ⟨.polynomial 72, [95, 94, 35], ⟨139, true, (351741/1000000)⟩⟩, ⟨.polynomial 2, [94, 91, 25], ⟨145, true, (173119/500000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (173119/500000)⟩, ⟨139, true, (351741/1000000)⟩, ⟨138, true, (8789/25000)⟩, ⟨358, true, (14821/40000)⟩, ⟨135, true, (238151/500000)⟩, ⟨349, true, (44037/100000)⟩, ⟨134, true, (475661/1000000)⟩, ⟨345, true, (17101/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 3, [92, 90, 33], ⟨149, true, (11621/31250)⟩⟩, ⟨.polynomial 93, [63, 91, 33], ⟨469, true, (361819/1000000)⟩⟩, ⟨.polynomial 74, [28, 90, 52], ⟨158, true, (111703/250000)⟩⟩, ⟨.polynomial 94, [66, 91, 25], ⟨568, true, (36277/100000)⟩⟩, ⟨.polynomial 6, [110, 109, 49, 15, 82], ⟨15, true, (30229/250000)⟩⟩, ⟨.polynomial 75, [69, 109, 111, 26, 34], ⟨56, true, (45887/250000)⟩⟩, ⟨.polynomial 8, [109, 108, 16, 52, 78], ⟨234, true, (60411/500000)⟩⟩, ⟨.polynomial 105, [110, 54, 17, 15, 79], ⟨235, true, (101619/500000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (101619/500000)⟩, ⟨234, true, (60411/500000)⟩, ⟨56, true, (45887/250000)⟩, ⟨15, true, (30229/250000)⟩, ⟨568, true, (36277/100000)⟩, ⟨158, true, (111703/250000)⟩, ⟨469, true, (361819/1000000)⟩, ⟨149, true, (11621/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [14, 98, 13, 100, 76], ⟨347, true, (158347/1000000)⟩⟩, ⟨.polynomial 15, [13, 97, 107, 6, 78], ⟨157, true, (40449/250000)⟩⟩, ⟨.polynomial 106, [24, 98, 34, 108, 22], ⟨378, true, (18561/100000)⟩⟩, ⟨.polynomial 18, [64, 14, 117, 114, 85], ⟨38, true, (163907/1000000)⟩⟩, ⟨.polynomial 77, [60, 9, 23, 106, 91], ⟨148, true, (220531/1000000)⟩⟩, ⟨.polynomial 19, [69, 12, 118, 115, 93], ⟨129, true, (163691/1000000)⟩⟩, ⟨.polynomial 78, [24, 107, 61, 19, 90], ⟨359, true, (218227/1000000)⟩⟩, ⟨.polynomial 20, [116, 28, 115, 64, 62, 122, 100], ⟨569, true, (44429/250000)⟩⟩]
def state40 : List Endpoint := [⟨569, true, (44429/250000)⟩, ⟨359, true, (218227/1000000)⟩, ⟨129, true, (163691/1000000)⟩, ⟨148, true, (220531/1000000)⟩, ⟨38, true, (163907/1000000)⟩, ⟨378, true, (18561/100000)⟩, ⟨157, true, (40449/250000)⟩, ⟨347, true, (158347/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 107, [8, 120, 19, 41, 119, 10, 90], ⟨36, true, (21593/200000)⟩⟩, ⟨.polynomial 108, [24, 51, 17, 0, 21, 124, 60], ⟨56, true, (2311/12500)⟩⟩, ⟨.polynomial 109, [17, 1, 19, 125, 23, 52, 61], ⟨69, true, (188781/1000000)⟩⟩, ⟨.polynomial 80, [63, 40, 116, 34, 55, 35, 80], ⟨126, true, (108963/1000000)⟩⟩, ⟨.polynomial 23, [127, 28, 124, 29, 68, 121, 104], ⟨468, true, (22153/125000)⟩⟩, ⟨.polynomial 110, [28, 1, 21, 57, 27, 122, 63], ⟨246, true, (184069/1000000)⟩⟩, ⟨.polynomial 111, [19, 58, 24, 123, 25, 2, 64], ⟨268, true, (188907/1000000)⟩⟩, ⟨.polynomial 27, [115, 8, 113, 27, 22, 121, 94], ⟨179, true, (18691/100000)⟩⟩]
def state41 : List Endpoint := [⟨179, true, (18691/100000)⟩, ⟨268, true, (188907/1000000)⟩, ⟨246, true, (184069/1000000)⟩, ⟨468, true, (22153/125000)⟩, ⟨126, true, (108963/1000000)⟩, ⟨69, true, (188781/1000000)⟩, ⟨56, true, (2311/12500)⟩, ⟨36, true, (21593/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨179, true, (18691/100000)⟩, ⟨268, true, (188907/1000000)⟩, ⟨246, true, (184069/1000000)⟩, ⟨468, true, (22153/125000)⟩, ⟨69, true, (188781/1000000)⟩, ⟨56, true, (2311/12500)⟩, ⟨569, true, (44429/250000)⟩, ⟨359, true, (218227/1000000)⟩, ⟨129, true, (163691/1000000)⟩, ⟨148, true, (220531/1000000)⟩, ⟨38, true, (163907/1000000)⟩, ⟨378, true, (18561/100000)⟩, ⟨157, true, (40449/250000)⟩, ⟨347, true, (158347/1000000)⟩, ⟨234, true, (60411/500000)⟩, ⟨15, true, (30229/250000)⟩, ⟨568, true, (36277/100000)⟩, ⟨158, true, (111703/250000)⟩, ⟨469, true, (361819/1000000)⟩, ⟨149, true, (11621/31250)⟩, ⟨139, true, (351741/1000000)⟩, ⟨138, true, (8789/25000)⟩, ⟨349, true, (44037/100000)⟩, ⟨239, true, (301641/1000000)⟩, ⟨18, true, (37707/125000)⟩, ⟨27, true, (91041/250000)⟩, ⟨17, true, (151533/1000000)⟩, ⟨237, true, (15111/100000)⟩, ⟨247, true, (200253/1000000)⟩, ⟨67, true, (14071/125000)⟩, ⟨78, true, (96761/250000)⟩, ⟨26, true, (34643/250000)⟩, ⟨267, true, (1766/15625)⟩, ⟨146, false, (6749/20000)⟩, ⟨356, false, (67601/200000)⟩, ⟨16, true, (14457/125000)⟩, ⟨368, true, (4139/25000)⟩, ⟨236, true, (115641/1000000)⟩, ⟨367, true, (36341/250000)⟩, ⟨346, true, (8137/40000)⟩, ⟨167, true, (36303/250000)⟩, ⟨156, true, (204613/1000000)⟩, ⟨134, false, (131149/200000)⟩, ⟨259, true, (180127/500000)⟩, ⟨48, true, (89927/250000)⟩, ⟨456, true, (306369/1000000)⟩, ⟨127, false, (601093/1000000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨57, true, (203911/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 29, 34, 35, 39, 40, 41, 44, 45, 48, 49, 51, 54, 55, 58, 59, 60, 62, 63, 64, 65, 67, 71, 72, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [92, 38, 26, 37, 25, 81, 46], ⟨36, true, (21597/200000)⟩⟩, ⟨.polynomial 28, [78, 28, 44, 14, 87, 83, 62], ⟨379, true, (9829/50000)⟩⟩, ⟨.polynomial 95, [94, 20, 10, 93, 91, 4, 35], ⟨29, true, (195557/1000000)⟩⟩, ⟨.polynomial 31, [18, 6, 20, 94, 27, 48, 66], ⟨146, true, (181541/1000000)⟩⟩, ⟨.polynomial 32, [19, 79, 28, 83, 94, 80, 56], ⟨47, true, (66027/500000)⟩⟩, ⟨.polynomial 96, [98, 21, 92, 10, 15, 90, 39], ⟨28, true, (9789/50000)⟩⟩, ⟨.polynomial 83, [20, 12, 28, 91, 29, 51, 66], ⟨356, true, (180989/1000000)⟩⟩, ⟨.polynomial 33, [21, 78, 93, 89, 30, 86, 62], ⟨257, true, (66189/500000)⟩⟩]
def state42 : List Endpoint := [⟨257, true, (66189/500000)⟩, ⟨356, true, (180989/1000000)⟩, ⟨28, true, (9789/50000)⟩, ⟨47, true, (66027/500000)⟩, ⟨146, true, (181541/1000000)⟩, ⟨29, true, (195557/1000000)⟩, ⟨379, true, (9829/50000)⟩, ⟨36, true, (21597/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 97, [101, 48, 35, 43, 33, 89, 55], ⟨126, true, (108983/1000000)⟩⟩, ⟨.polynomial 34, [87, 35, 99, 85, 53, 21, 74], ⟨178, true, (198309/1000000)⟩⟩, ⟨.polynomial 84, [29, 46, 30, 13, 32, 80, 52], ⟨689, true, (125703/500000)⟩⟩, ⟨.polynomial 39, [10, 102, 50], ⟨34, true, (40441/100000)⟩⟩, ⟨.polynomial 112, [11, 17, 5], ⟨35, true, (236927/500000)⟩⟩, ⟨.polynomial 85, [12, 42, 51], ⟨37, true, (365917/1000000)⟩⟩, ⟨.polynomial 40, [13, 18, 94], ⟨39, true, (194883/500000)⟩⟩, ⟨.polynomial 42, [106, 103, 18], ⟨48, true, (45403/125000)⟩⟩]
def state43 : List Endpoint := [⟨48, true, (45403/125000)⟩, ⟨39, true, (194883/500000)⟩, ⟨37, true, (365917/1000000)⟩, ⟨35, true, (236927/500000)⟩, ⟨34, true, (40441/100000)⟩, ⟨689, true, (125703/500000)⟩, ⟨178, true, (198309/1000000)⟩, ⟨126, true, (108983/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 86, [104, 20, 5], ⟨89, true, (533187/1000000)⟩⟩, ⟨.polynomial 98, [19, 8, 13], ⟨124, true, (474593/1000000)⟩⟩, ⟨.polynomial 87, [103, 9, 59], ⟨125, true, (101649/250000)⟩⟩, ⟨.polynomial 45, [104, 103, 25], ⟨259, true, (90929/250000)⟩⟩, ⟨.polynomial 88, [11, 52, 60], ⟨127, true, (367219/1000000)⟩⟩, ⟨.polynomial 47, [12, 22, 91], ⟨128, true, (39089/100000)⟩⟩, ⟨.polynomial 89, [23, 106, 11], ⟨289, true, (533313/1000000)⟩⟩, ⟨.polynomial 49, [36, 105, 102], ⟨345, true, (344347/1000000)⟩⟩]
def state44 : List Endpoint := [⟨345, true, (344347/1000000)⟩, ⟨289, true, (533313/1000000)⟩, ⟨128, true, (39089/100000)⟩, ⟨127, true, (367219/1000000)⟩, ⟨259, true, (90929/250000)⟩, ⟨125, true, (101649/250000)⟩, ⟨124, true, (474593/1000000)⟩, ⟨89, true, (533187/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 99, [63, 105, 20], ⟨134, true, (238983/500000)⟩⟩, ⟨.polynomial 50, [38, 23, 99], ⟨349, true, (447927/1000000)⟩⟩, ⟨.polynomial 113, [19, 107, 67], ⟨135, true, (239301/500000)⟩⟩, ⟨.polynomial 51, [109, 38, 99], ⟨358, true, (37161/100000)⟩⟩, ⟨.polynomial 52, [107, 104, 40], ⟨145, true, (86949/250000)⟩⟩, ⟨.polynomial 53, [105, 103, 29], ⟨149, true, (37291/100000)⟩⟩, ⟨.polynomial 55, [42, 102, 20], ⟨158, true, (90621/200000)⟩⟩, ⟨.polynomial 57, [15, 100], ⟨248, true, (8123/62500)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (8123/62500)⟩, ⟨158, true, (90621/200000)⟩, ⟨149, true, (37291/100000)⟩, ⟨145, true, (86949/250000)⟩, ⟨358, true, (37161/100000)⟩, ⟨135, true, (239301/500000)⟩, ⟨349, true, (447927/1000000)⟩, ⟨134, true, (238983/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [12, 100], ⟨59, true, (65203/500000)⟩⟩, ⟨.polynomial 59, [47], ⟨123, true, (60411/500000)⟩⟩, ⟨.polynomial 114, [49], ⟨13, true, (30229/250000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (163051/250000)⟩⟩, ⟨.polynomial 60, [11], ⟨145, false, (261017/500000)⟩⟩, ⟨.polynomial 92, [13], ⟨135, false, (655653/1000000)⟩⟩, ⟨.polynomial 92, [11], ⟨345, false, (260699/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [108, 41, 130, 70, 54, 20, 10], ⟨156, true, (209213/1000000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (209213/1000000)⟩, ⟨345, false, (260699/500000)⟩, ⟨135, false, (655653/1000000)⟩, ⟨145, false, (261017/500000)⟩, ⟨134, false, (163051/250000)⟩, ⟨13, true, (30229/250000)⟩, ⟨123, true, (60411/500000)⟩, ⟨59, true, (65203/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [109, 42, 131, 71, 66, 19, 116], ⟨167, true, (148219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [109, 126, 46, 72, 29, 55, 17], ⟨346, true, (104107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [110, 127, 47, 73, 28, 69, 124], ⟨367, true, (2961/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [110, 1, 134, 42, 132, 63, 13], ⟨169, true, (8397/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [107, 116, 74, 93, 54, 16], ⟨378, true, (185831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [107, 34, 49, 133, 138, 132, 68], ⟨236, true, (115667/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [105, 6, 37, 131, 133, 18, 67], ⟨368, true, (168001/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [104, 117, 48, 38, 75, 123, 122], ⟨467, true, (106429/1000000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (106429/1000000)⟩, ⟨368, true, (168001/1000000)⟩, ⟨236, true, (115667/1000000)⟩, ⟨378, true, (185831/1000000)⟩, ⟨169, true, (8397/50000)⟩, ⟨367, true, (2961/20000)⟩, ⟨346, true, (104107/500000)⟩, ⟨167, true, (148219/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨467, true, (106429/1000000)⟩, ⟨368, true, (168001/1000000)⟩, ⟨236, true, (115667/1000000)⟩, ⟨378, true, (185831/1000000)⟩, ⟨169, true, (8397/50000)⟩, ⟨367, true, (2961/20000)⟩, ⟨346, true, (104107/500000)⟩, ⟨167, true, (148219/1000000)⟩, ⟨156, true, (209213/1000000)⟩, ⟨345, false, (260699/500000)⟩, ⟨135, false, (655653/1000000)⟩, ⟨145, false, (261017/500000)⟩, ⟨134, false, (163051/250000)⟩, ⟨13, true, (30229/250000)⟩, ⟨123, true, (60411/500000)⟩, ⟨59, true, (65203/500000)⟩, ⟨248, true, (8123/62500)⟩, ⟨158, true, (90621/200000)⟩, ⟨149, true, (37291/100000)⟩, ⟨145, true, (86949/250000)⟩, ⟨358, true, (37161/100000)⟩, ⟨135, true, (239301/500000)⟩, ⟨349, true, (447927/1000000)⟩, ⟨134, true, (238983/500000)⟩, ⟨345, true, (344347/1000000)⟩, ⟨289, true, (533313/1000000)⟩, ⟨128, true, (39089/100000)⟩, ⟨259, true, (90929/250000)⟩, ⟨124, true, (474593/1000000)⟩, ⟨89, true, (533187/1000000)⟩, ⟨48, true, (45403/125000)⟩, ⟨39, true, (194883/500000)⟩, ⟨35, true, (236927/500000)⟩, ⟨689, true, (125703/500000)⟩, ⟨178, true, (198309/1000000)⟩, ⟨257, true, (66189/500000)⟩, ⟨356, true, (180989/1000000)⟩, ⟨28, true, (9789/50000)⟩, ⟨47, true, (66027/500000)⟩, ⟨146, true, (181541/1000000)⟩, ⟨29, true, (195557/1000000)⟩, ⟨379, true, (9829/50000)⟩, ⟨36, true, (21597/200000)⟩, ⟨268, true, (188907/1000000)⟩, ⟨468, true, (22153/125000)⟩, ⟨69, true, (188781/1000000)⟩, ⟨569, true, (44429/250000)⟩, ⟨359, true, (218227/1000000)⟩, ⟨129, true, (163691/1000000)⟩, ⟨148, true, (220531/1000000)⟩, ⟨38, true, (163907/1000000)⟩, ⟨347, true, (158347/1000000)⟩, ⟨234, true, (60411/500000)⟩, ⟨15, true, (30229/250000)⟩, ⟨568, true, (36277/100000)⟩, ⟨469, true, (361819/1000000)⟩, ⟨139, true, (351741/1000000)⟩, ⟨138, true, (8789/25000)⟩, ⟨239, true, (301641/1000000)⟩, ⟨18, true, (37707/125000)⟩, ⟨27, true, (91041/250000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 54, 55, 56, 57, 58, 61, 62, 63, 64, 66, 68, 69, 71, 72, 73, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [69, 33, 97, 43, 105, 59, 102], ⟨16, true, (57841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 93, 96, 52, 13, 11], ⟨137, false, (134523/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 94, 97, 53, 58, 20, 88], ⟨179, true, (189077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 95, 98, 54, 96, 58, 49], ⟨679, true, (41669/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [16, 43, 98, 10, 28, 14], ⟨356, false, (330559/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 13, 99, 41, 17, 24], ⟨146, false, (82581/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [73, 91, 9, 101, 38, 109], ⟨57, true, (51173/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [74, 92, 10, 102, 20, 60, 66], ⟨17, true, (76297/500000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (76297/500000)⟩, ⟨57, true, (51173/250000)⟩, ⟨146, false, (82581/250000)⟩, ⟨356, false, (330559/1000000)⟩, ⟨679, true, (41669/250000)⟩, ⟨179, true, (189077/1000000)⟩, ⟨137, false, (134523/250000)⟩, ⟨16, true, (57841/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [75, 93, 11, 103, 58, 84], ⟨78, false, (527209/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [76, 94, 12, 104, 40, 24, 38], ⟨79, true, (246461/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [77, 95, 13, 105, 12, 108, 53], ⟨267, true, (56891/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [78, 96, 14, 106, 20, 107], ⟨347, false, (12893/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [79, 97, 15, 107, 33, 29], ⟨157, true, (81651/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [11, 20, 18, 107, 119, 118, 73], ⟨26, true, (69933/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [25, 1, 103, 106, 44, 117, 73], ⟨78, true, (390811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [26, 2, 104, 107, 111, 35, 72], ⟨378, true, (23587/125000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (23587/125000)⟩, ⟨78, true, (390811/1000000)⟩, ⟨26, true, (69933/500000)⟩, ⟨157, true, (81651/500000)⟩, ⟨347, false, (12893/40000)⟩, ⟨267, true, (56891/500000)⟩, ⟨79, true, (246461/1000000)⟩, ⟨78, false, (527209/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [27, 3, 105, 108, 60, 70, 99], ⟨678, true, (83703/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [83, 14, 104, 106, 121, 16, 62], ⟨67, true, (113477/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [84, 15, 105, 107, 70, 32, 76], ⟨237, true, (76039/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [85, 16, 106, 108, 47, 118], ⟨247, true, (40401/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [86, 17, 107, 109, 36, 46, 45], ⟨278, true, (122397/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [87, 18, 108, 110, 94, 69], ⟨279, false, (10629/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [88, 19, 109, 111, 45, 44], ⟨347, true, (40013/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [89, 20, 110, 112, 34, 109], ⟨157, false, (162739/500000)⟩⟩]
def state50 : List Endpoint := [⟨157, false, (162739/500000)⟩, ⟨347, true, (40013/250000)⟩, ⟨279, false, (10629/20000)⟩, ⟨278, true, (122397/500000)⟩, ⟨247, true, (40401/200000)⟩, ⟨237, true, (76039/500000)⟩, ⟨67, true, (113477/1000000)⟩, ⟨678, true, (83703/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨157, false, (162739/500000)⟩, ⟨347, true, (40013/250000)⟩, ⟨279, false, (10629/20000)⟩, ⟨278, true, (122397/500000)⟩, ⟨247, true, (40401/200000)⟩, ⟨237, true, (76039/500000)⟩, ⟨67, true, (113477/1000000)⟩, ⟨678, true, (83703/500000)⟩, ⟨378, true, (23587/125000)⟩, ⟨78, true, (390811/1000000)⟩, ⟨26, true, (69933/500000)⟩, ⟨157, true, (81651/500000)⟩, ⟨347, false, (12893/40000)⟩, ⟨267, true, (56891/500000)⟩, ⟨79, true, (246461/1000000)⟩, ⟨78, false, (527209/1000000)⟩, ⟨17, true, (76297/500000)⟩, ⟨57, true, (51173/250000)⟩, ⟨146, false, (82581/250000)⟩, ⟨356, false, (330559/1000000)⟩, ⟨679, true, (41669/250000)⟩, ⟨179, true, (189077/1000000)⟩, ⟨16, true, (57841/500000)⟩, ⟨467, true, (106429/1000000)⟩, ⟨368, true, (168001/1000000)⟩, ⟨236, true, (115667/1000000)⟩, ⟨169, true, (8397/50000)⟩, ⟨367, true, (2961/20000)⟩, ⟨346, true, (104107/500000)⟩, ⟨167, true, (148219/1000000)⟩, ⟨156, true, (209213/1000000)⟩, ⟨345, false, (260699/500000)⟩, ⟨135, false, (655653/1000000)⟩, ⟨145, false, (261017/500000)⟩, ⟨134, false, (163051/250000)⟩, ⟨123, true, (60411/500000)⟩, ⟨59, true, (65203/500000)⟩, ⟨248, true, (8123/62500)⟩, ⟨259, true, (90929/250000)⟩, ⟨48, true, (45403/125000)⟩, ⟨178, true, (198309/1000000)⟩, ⟨257, true, (66189/500000)⟩, ⟨356, true, (180989/1000000)⟩, ⟨28, true, (9789/50000)⟩, ⟨47, true, (66027/500000)⟩, ⟨146, true, (181541/1000000)⟩, ⟨29, true, (195557/1000000)⟩, ⟨379, true, (9829/50000)⟩, ⟨36, true, (21597/200000)⟩, ⟨359, true, (218227/1000000)⟩, ⟨148, true, (220531/1000000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨567, true, (106993/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 51, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 71, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 63, [10, 6, 13], ⟨27, true, (2937/8000)⟩⟩, ⟨.polynomial 100, [49, 7, 28], ⟨37, true, (46189/125000)⟩⟩, ⟨.polynomial 115, [46, 19, 84], ⟨45, true, (214873/500000)⟩⟩, ⟨.polynomial 65, [47, 17, 80], ⟨49, true, (94303/200000)⟩⟩, ⟨.polynomial 66, [26, 95, 77], ⟨18, true, (150841/500000)⟩⟩, ⟨.polynomial 67, [30, 92, 88], ⟨239, true, (301667/1000000)⟩⟩, ⟨.polynomial 102, [10, 47, 88], ⟨245, true, (427383/1000000)⟩⟩, ⟨.polynomial 68, [48, 10, 82], ⟨258, true, (117543/250000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (117543/250000)⟩, ⟨245, true, (427383/1000000)⟩, ⟨239, true, (301667/1000000)⟩, ⟨18, true, (150841/500000)⟩, ⟨49, true, (94303/200000)⟩, ⟨45, true, (214873/500000)⟩, ⟨37, true, (46189/125000)⟩, ⟨27, true, (2937/8000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 0, [9, 93, 90], ⟨345, true, (86513/250000)⟩⟩, ⟨.polynomial 103, [37, 93, 54], ⟨134, true, (96551/200000)⟩⟩, ⟨.polynomial 70, [11, 57, 87], ⟨349, true, (14051/31250)⟩⟩, ⟨.polynomial 104, [53, 95, 41], ⟨135, true, (241601/500000)⟩⟩, ⟨.polynomial 1, [97, 20, 87], ⟨358, true, (46837/125000)⟩⟩, ⟨.polynomial 116, [97, 40, 42], ⟨137, true, (389269/1000000)⟩⟩, ⟨.polynomial 71, [98, 38, 87], ⟨138, true, (354001/1000000)⟩⟩, ⟨.polynomial 72, [99, 98, 41], ⟨139, true, (17697/50000)⟩⟩]
def state52 : List Endpoint := [⟨139, true, (17697/50000)⟩, ⟨138, true, (354001/1000000)⟩, ⟨137, true, (389269/1000000)⟩, ⟨358, true, (46837/125000)⟩, ⟨135, true, (241601/500000)⟩, ⟨349, true, (14051/31250)⟩, ⟨134, true, (96551/200000)⟩, ⟨345, true, (86513/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 2, [98, 95, 27], ⟨145, true, (174651/500000)⟩⟩, ⟨.polynomial 3, [96, 94, 38], ⟨149, true, (375077/1000000)⟩⟩, ⟨.polynomial 93, [41, 95, 38], ⟨469, true, (73221/200000)⟩⟩, ⟨.polynomial 74, [30, 94, 59], ⟨158, true, (454611/1000000)⟩⟩, ⟨.polynomial 94, [72, 95, 27], ⟨568, true, (367399/1000000)⟩⟩, ⟨.polynomial 6, [114, 113, 57, 16, 86], ⟨15, true, (60679/500000)⟩⟩, ⟨.polynomial 75, [39, 113, 115, 28, 37], ⟨56, true, (37097/200000)⟩⟩, ⟨.polynomial 8, [113, 112, 17, 60, 82], ⟨234, true, (12127/100000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (12127/100000)⟩, ⟨56, true, (37097/200000)⟩, ⟨15, true, (60679/500000)⟩, ⟨568, true, (367399/1000000)⟩, ⟨158, true, (454611/1000000)⟩, ⟨469, true, (73221/200000)⟩, ⟨149, true, (375077/1000000)⟩, ⟨145, true, (174651/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 105, [114, 62, 18, 16, 83], ⟨235, true, (102663/500000)⟩⟩, ⟨.polynomial 117, [12, 9, 74, 10, 57], ⟨389, true, (10003/31250)⟩⟩, ⟨.polynomial 13, [16, 103, 15, 105, 82], ⟨347, true, (80587/500000)⟩⟩, ⟨.polynomial 15, [15, 102, 112, 7, 84], ⟨157, true, (41093/250000)⟩⟩, ⟨.polynomial 118, [13, 10, 12, 78, 62], ⟨189, true, (323261/1000000)⟩⟩, ⟨.polynomial 106, [27, 104, 38, 114, 83], ⟨57, true, (205193/1000000)⟩⟩, ⟨.polynomial 119, [42, 83, 77, 109, 16], ⟨479, false, (244501/1000000)⟩⟩, ⟨.polynomial 120, [85, 31, 116, 71, 17], ⟨578, false, (240753/1000000)⟩⟩]
def state54 : List Endpoint := [⟨578, false, (240753/1000000)⟩, ⟨479, false, (244501/1000000)⟩, ⟨57, true, (205193/1000000)⟩, ⟨189, true, (323261/1000000)⟩, ⟨157, true, (41093/250000)⟩, ⟨347, true, (80587/500000)⟩, ⟨389, true, (10003/31250)⟩, ⟨235, true, (102663/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 18, [75, 19, 125, 122, 93], ⟨38, true, (170513/1000000)⟩⟩, ⟨.polynomial 77, [72, 13, 28, 114, 99], ⟨148, true, (112839/500000)⟩⟩, ⟨.polynomial 19, [80, 16, 126, 123, 101], ⟨129, true, (170223/1000000)⟩⟩, ⟨.polynomial 78, [29, 115, 73, 24, 98], ⟨359, true, (223949/1000000)⟩⟩, ⟨.polynomial 20, [124, 32, 123, 33, 74, 130, 108], ⟨569, true, (179073/1000000)⟩⟩, ⟨.polynomial 107, [12, 128, 24, 47, 127, 14, 98], ⟨36, true, (54871/500000)⟩⟩, ⟨.polynomial 108, [29, 60, 21, 0, 26, 132, 72], ⟨56, true, (37811/200000)⟩⟩, ⟨.polynomial 109, [21, 1, 23, 133, 28, 61, 73], ⟨69, true, (48333/250000)⟩⟩]
def state55 : List Endpoint := [⟨69, true, (48333/250000)⟩, ⟨56, true, (37811/200000)⟩, ⟨36, true, (54871/500000)⟩, ⟨569, true, (179073/1000000)⟩, ⟨359, true, (223949/1000000)⟩, ⟨129, true, (170223/1000000)⟩, ⟨148, true, (112839/500000)⟩, ⟨38, true, (170513/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨69, true, (48333/250000)⟩, ⟨56, true, (37811/200000)⟩, ⟨36, true, (54871/500000)⟩, ⟨569, true, (179073/1000000)⟩, ⟨359, true, (223949/1000000)⟩, ⟨129, true, (170223/1000000)⟩, ⟨148, true, (112839/500000)⟩, ⟨38, true, (170513/1000000)⟩, ⟨578, false, (240753/1000000)⟩, ⟨479, false, (244501/1000000)⟩, ⟨57, true, (205193/1000000)⟩, ⟨189, true, (323261/1000000)⟩, ⟨157, true, (41093/250000)⟩, ⟨347, true, (80587/500000)⟩, ⟨389, true, (10003/31250)⟩, ⟨234, true, (12127/100000)⟩, ⟨15, true, (60679/500000)⟩, ⟨568, true, (367399/1000000)⟩, ⟨158, true, (454611/1000000)⟩, ⟨469, true, (73221/200000)⟩, ⟨149, true, (375077/1000000)⟩, ⟨145, true, (174651/500000)⟩, ⟨139, true, (17697/50000)⟩, ⟨138, true, (354001/1000000)⟩, ⟨358, true, (46837/125000)⟩, ⟨135, true, (241601/500000)⟩, ⟨349, true, (14051/31250)⟩, ⟨134, true, (96551/200000)⟩, ⟨345, true, (86513/250000)⟩, ⟨258, true, (117543/250000)⟩, ⟨245, true, (427383/1000000)⟩, ⟨239, true, (301667/1000000)⟩, ⟨18, true, (150841/500000)⟩, ⟨27, true, (2937/8000)⟩, ⟨279, false, (10629/20000)⟩, ⟨247, true, (40401/200000)⟩, ⟨237, true, (76039/500000)⟩, ⟨67, true, (113477/1000000)⟩, ⟨678, true, (83703/500000)⟩, ⟨26, true, (69933/500000)⟩, ⟨267, true, (56891/500000)⟩, ⟨78, false, (527209/1000000)⟩, ⟨17, true, (76297/500000)⟩, ⟨146, false, (82581/250000)⟩, ⟨356, false, (330559/1000000)⟩, ⟨679, true, (41669/250000)⟩, ⟨16, true, (57841/500000)⟩, ⟨368, true, (168001/1000000)⟩, ⟨236, true, (115667/1000000)⟩, ⟨367, true, (2961/20000)⟩, ⟨346, true, (104107/500000)⟩, ⟨167, true, (148219/1000000)⟩, ⟨156, true, (209213/1000000)⟩, ⟨345, false, (260699/500000)⟩, ⟨135, false, (655653/1000000)⟩, ⟨145, false, (261017/500000)⟩, ⟨134, false, (163051/250000)⟩, ⟨123, true, (60411/500000)⟩, ⟨259, true, (90929/250000)⟩, ⟨48, true, (45403/125000)⟩, ⟨37, false, (595033/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 42, 44, 45, 46, 47, 50, 53, 55, 56, 58, 59, 60, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 80, [57, 37, 92, 33, 48, 42, 60], ⟨126, true, (110083/1000000)⟩⟩, ⟨.polynomial 23, [103, 30, 100, 31, 60, 97, 80], ⟨468, true, (4467/25000)⟩⟩, ⟨.polynomial 110, [30, 1, 23, 50, 29, 98, 56], ⟨246, true, (188199/1000000)⟩⟩, ⟨.polynomial 111, [21, 51, 26, 99, 27, 2, 57], ⟨268, true, (193323/1000000)⟩⟩, ⟨.polynomial 27, [91, 8, 89, 29, 24, 97, 57], ⟨179, true, (193033/1000000)⟩⟩, ⟨.polynomial 28, [93, 41, 63, 18, 102, 98, 77], ⟨379, true, (39799/200000)⟩⟩, ⟨.polynomial 30, [99, 12, 89, 33, 30, 93, 61], ⟨378, true, (96479/500000)⟩⟩, ⟨.polynomial 95, [110, 26, 12, 109, 107, 4, 50], ⟨29, true, (12749/62500)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (12749/62500)⟩, ⟨378, true, (96479/500000)⟩, ⟨379, true, (39799/200000)⟩, ⟨179, true, (193033/1000000)⟩, ⟨268, true, (193323/1000000)⟩, ⟨246, true, (188199/1000000)⟩, ⟨468, true, (4467/25000)⟩, ⟨126, true, (110083/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 121, [40, 27, 19, 110, 108, 6, 81], ⟨146, true, (183559/1000000)⟩⟩, ⟨.polynomial 32, [25, 95, 41, 99, 110, 96, 72], ⟨47, true, (13211/100000)⟩⟩, ⟨.polynomial 96, [114, 27, 108, 11, 17, 106, 54], ⟨28, true, (102263/500000)⟩⟩, ⟨.polynomial 122, [109, 14, 25, 107, 42, 28, 78], ⟨356, true, (45953/250000)⟩⟩, ⟨.polynomial 33, [27, 94, 109, 105, 43, 102, 78], ⟨257, true, (66217/500000)⟩⟩, ⟨.polynomial 97, [117, 64, 49, 59, 46, 105, 73], ⟨126, true, (110111/1000000)⟩⟩, ⟨.polynomial 34, [103, 56, 115, 101, 73, 26, 90], ⟨178, true, (200633/1000000)⟩⟩, ⟨.polynomial 84, [35, 62, 37, 13, 41, 96, 71], ⟨689, true, (257697/1000000)⟩⟩]
def state57 : List Endpoint := [⟨689, true, (257697/1000000)⟩, ⟨178, true, (200633/1000000)⟩, ⟨126, true, (110111/1000000)⟩, ⟨257, true, (66217/500000)⟩, ⟨356, true, (45953/250000)⟩, ⟨28, true, (102263/500000)⟩, ⟨47, true, (13211/100000)⟩, ⟨146, true, (183559/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 39, [18, 118, 66], ⟨34, true, (102739/250000)⟩⟩, ⟨.polynomial 112, [19, 18, 5], ⟨35, true, (482609/1000000)⟩⟩, ⟨.polynomial 85, [20, 55, 67], ⟨37, true, (371269/1000000)⟩⟩, ⟨.polynomial 40, [21, 19, 110], ⟨39, true, (198037/500000)⟩⟩, ⟨.polynomial 42, [122, 119, 18], ⟨48, true, (9117/25000)⟩⟩, ⟨.polynomial 86, [120, 21, 5], ⟨89, true, (544029/1000000)⟩⟩, ⟨.polynomial 98, [19, 8, 13], ⟨124, true, (481869/1000000)⟩⟩, ⟨.polynomial 87, [119, 9, 75], ⟨125, true, (103081/250000)⟩⟩]
def state58 : List Endpoint := [⟨125, true, (103081/250000)⟩, ⟨124, true, (481869/1000000)⟩, ⟨89, true, (544029/1000000)⟩, ⟨48, true, (9117/25000)⟩, ⟨39, true, (198037/500000)⟩, ⟨37, true, (371269/1000000)⟩, ⟨35, true, (482609/1000000)⟩, ⟨34, true, (102739/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 45, [120, 119, 27], ⟨259, true, (365073/1000000)⟩⟩, ⟨.polynomial 88, [11, 65, 76], ⟨127, true, (23257/62500)⟩⟩, ⟨.polynomial 47, [12, 22, 107], ⟨128, true, (198217/500000)⟩⟩, ⟨.polynomial 89, [23, 122, 11], ⟨289, true, (27201/50000)⟩⟩, ⟨.polynomial 49, [41, 121, 118], ⟨345, true, (173587/500000)⟩⟩, ⟨.polynomial 99, [79, 121, 20], ⟨134, true, (484773/1000000)⟩⟩, ⟨.polynomial 50, [43, 24, 115], ⟨349, true, (453169/1000000)⟩⟩, ⟨.polynomial 113, [19, 123, 83], ⟨135, true, (19441/40000)⟩⟩]
def state59 : List Endpoint := [⟨135, true, (19441/40000)⟩, ⟨349, true, (453169/1000000)⟩, ⟨134, true, (484773/1000000)⟩, ⟨345, true, (173587/500000)⟩, ⟨289, true, (27201/50000)⟩, ⟨128, true, (198217/500000)⟩, ⟨127, true, (23257/62500)⟩, ⟨259, true, (365073/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 51, [125, 25, 115], ⟨358, true, (189479/500000)⟩⟩, ⟨.polynomial 52, [123, 120, 45], ⟨145, true, (87593/250000)⟩⟩, ⟨.polynomial 53, [121, 119, 29], ⟨149, true, (379033/1000000)⟩⟩, ⟨.polynomial 55, [47, 118, 20], ⟨158, true, (91601/200000)⟩⟩, ⟨.polynomial 57, [15, 116], ⟨248, true, (130489/1000000)⟩⟩, ⟨.polynomial 58, [12, 116], ⟨59, true, (130893/1000000)⟩⟩, ⟨.polynomial 59, [53], ⟨123, true, (12127/100000)⟩⟩, ⟨.polynomial 114, [55], ⟨13, true, (60679/500000)⟩⟩]
def state60 : List Endpoint := [⟨13, true, (60679/500000)⟩, ⟨123, true, (12127/100000)⟩, ⟨59, true, (130893/1000000)⟩, ⟨248, true, (130489/1000000)⟩, ⟨158, true, (91601/200000)⟩, ⟨149, true, (379033/1000000)⟩, ⟨145, true, (87593/250000)⟩, ⟨358, true, (189479/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [6], ⟨134, false, (162407/250000)⟩⟩, ⟨.polynomial 60, [11], ⟨145, false, (515227/1000000)⟩⟩, ⟨.polynomial 92, [13], ⟨135, false, (326413/500000)⟩⟩, ⟨.polynomial 92, [11], ⟨345, false, (20559/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [124, 41, 146, 83, 60, 20, 10], ⟨156, true, (42261/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [125, 42, 147, 84, 87, 19, 132], ⟨167, true, (149583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [125, 142, 47, 85, 29, 61, 17], ⟨346, true, (105237/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [126, 143, 48, 86, 28, 83, 140], ⟨367, true, (149457/1000000)⟩⟩]
def state61 : List Endpoint := [⟨367, true, (149457/1000000)⟩, ⟨346, true, (105237/500000)⟩, ⟨167, true, (149583/1000000)⟩, ⟨156, true, (42261/200000)⟩, ⟨345, false, (20559/40000)⟩, ⟨135, false, (326413/500000)⟩, ⟨145, false, (515227/1000000)⟩, ⟨134, false, (162407/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨367, true, (149457/1000000)⟩, ⟨346, true, (105237/500000)⟩, ⟨167, true, (149583/1000000)⟩, ⟨156, true, (42261/200000)⟩, ⟨345, false, (20559/40000)⟩, ⟨135, false, (326413/500000)⟩, ⟨145, false, (515227/1000000)⟩, ⟨134, false, (162407/250000)⟩, ⟨13, true, (60679/500000)⟩, ⟨123, true, (12127/100000)⟩, ⟨59, true, (130893/1000000)⟩, ⟨248, true, (130489/1000000)⟩, ⟨158, true, (91601/200000)⟩, ⟨149, true, (379033/1000000)⟩, ⟨145, true, (87593/250000)⟩, ⟨358, true, (189479/500000)⟩, ⟨135, true, (19441/40000)⟩, ⟨349, true, (453169/1000000)⟩, ⟨134, true, (484773/1000000)⟩, ⟨345, true, (173587/500000)⟩, ⟨289, true, (27201/50000)⟩, ⟨128, true, (198217/500000)⟩, ⟨259, true, (365073/1000000)⟩, ⟨124, true, (481869/1000000)⟩, ⟨89, true, (544029/1000000)⟩, ⟨48, true, (9117/25000)⟩, ⟨39, true, (198037/500000)⟩, ⟨35, true, (482609/1000000)⟩, ⟨689, true, (257697/1000000)⟩, ⟨178, true, (200633/1000000)⟩, ⟨126, true, (110111/1000000)⟩, ⟨257, true, (66217/500000)⟩, ⟨356, true, (45953/250000)⟩, ⟨28, true, (102263/500000)⟩, ⟨47, true, (13211/100000)⟩, ⟨146, true, (183559/1000000)⟩, ⟨29, true, (12749/62500)⟩, ⟨378, true, (96479/500000)⟩, ⟨379, true, (39799/200000)⟩, ⟨179, true, (193033/1000000)⟩, ⟨268, true, (193323/1000000)⟩, ⟨246, true, (188199/1000000)⟩, ⟨468, true, (4467/25000)⟩, ⟨69, true, (48333/250000)⟩, ⟨56, true, (37811/200000)⟩, ⟨36, true, (54871/500000)⟩, ⟨569, true, (179073/1000000)⟩, ⟨359, true, (223949/1000000)⟩, ⟨129, true, (170223/1000000)⟩, ⟨148, true, (112839/500000)⟩, ⟨38, true, (170513/1000000)⟩, ⟨578, false, (240753/1000000)⟩, ⟨479, false, (244501/1000000)⟩, ⟨57, true, (205193/1000000)⟩, ⟨347, true, (80587/500000)⟩, ⟨234, true, (12127/100000)⟩, ⟨15, true, (60679/500000)⟩, ⟨568, true, (367399/1000000)⟩, ⟨469, true, (73221/200000)⟩, ⟨139, true, (17697/50000)⟩, ⟨138, true, (354001/1000000)⟩, ⟨239, true, (301667/1000000)⟩, ⟨18, true, (150841/500000)⟩, ⟨27, true, (2937/8000)⟩, ⟨279, false, (10629/20000)⟩, ⟨247, true, (40401/200000)⟩, ⟨67, true, (113477/1000000)⟩, ⟨678, true, (83703/500000)⟩, ⟨267, true, (56891/500000)⟩, ⟨78, false, (527209/1000000)⟩, ⟨679, true, (41669/250000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨125, false, (362724487991/500000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨34, false, (362215569847/500000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 63, 64, 65, 67, 70, 71, 79, 80, 81, 82, 83, 85, 86, 88, 89, 93, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [88, 1, 112, 45, 110, 59, 13], ⟨169, true, (42457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [88, 102, 44, 46, 54, 104, 93], ⟨567, true, (53577/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [71, 69, 111, 68, 86, 53], ⟨568, false, (563227/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [86, 31, 46, 112, 117, 111, 64], ⟨236, true, (11567/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [84, 7, 34, 110, 112, 19, 64], ⟨368, true, (169863/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [83, 96, 45, 35, 70, 102, 101], ⟨467, true, (106649/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [70, 76, 111, 74, 87, 58], ⟨469, false, (70679/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [84, 35, 112, 47, 120, 69, 117], ⟨16, true, (28921/250000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (28921/250000)⟩, ⟨469, false, (70679/125000)⟩, ⟨467, true, (106649/1000000)⟩, ⟨368, true, (169863/1000000)⟩, ⟨236, true, (11567/100000)⟩, ⟨568, false, (563227/1000000)⟩, ⟨567, true, (53577/500000)⟩, ⟨169, true, (42457/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 108, 111, 62, 15, 13], ⟨137, false, (133531/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 109, 112, 63, 110, 67, 55], ⟨679, true, (169407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 45, 112, 11, 29, 15], ⟨356, false, (65041/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 14, 113, 43, 18, 25], ⟨146, false, (324259/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [87, 105, 49, 115, 39, 123], ⟨57, true, (206227/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [88, 106, 50, 116, 21, 69, 75], ⟨17, true, (152963/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [89, 107, 51, 117, 64, 98], ⟨78, false, (526051/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [90, 108, 52, 118, 41, 25, 39], ⟨79, true, (249783/1000000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (249783/1000000)⟩, ⟨78, false, (526051/1000000)⟩, ⟨17, true, (152963/1000000)⟩, ⟨57, true, (206227/1000000)⟩, ⟨146, false, (324259/1000000)⟩, ⟨356, false, (65041/200000)⟩, ⟨679, true, (169407/1000000)⟩, ⟨137, false, (133531/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [91, 109, 53, 119, 12, 122, 56], ⟨267, true, (114557/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [92, 110, 54, 120, 21, 121], ⟨347, false, (4961/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [93, 111, 55, 121, 34, 30], ⟨157, true, (82731/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [10, 21, 19, 121, 133, 132, 82], ⟨26, true, (140729/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 1, 117, 120, 132, 64, 12], ⟨67, true, (1788/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [27, 2, 118, 121, 46, 132, 83], ⟨78, true, (392727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [28, 3, 119, 122, 64, 79, 113], ⟨678, true, (34009/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [97, 62, 118, 120, 78, 32, 84], ⟨237, true, (152453/1000000)⟩⟩]
def state64 : List Endpoint := [⟨237, true, (152453/1000000)⟩, ⟨678, true, (34009/200000)⟩, ⟨78, true, (392727/1000000)⟩, ⟨67, true, (1788/15625)⟩, ⟨26, true, (140729/1000000)⟩, ⟨157, true, (82731/500000)⟩, ⟨347, false, (4961/15625)⟩, ⟨267, true, (114557/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨237, true, (152453/1000000)⟩, ⟨678, true, (34009/200000)⟩, ⟨78, true, (392727/1000000)⟩, ⟨67, true, (1788/15625)⟩, ⟨26, true, (140729/1000000)⟩, ⟨157, true, (82731/500000)⟩, ⟨347, false, (4961/15625)⟩, ⟨267, true, (114557/1000000)⟩, ⟨79, true, (249783/1000000)⟩, ⟨78, false, (526051/1000000)⟩, ⟨17, true, (152963/1000000)⟩, ⟨57, true, (206227/1000000)⟩, ⟨146, false, (324259/1000000)⟩, ⟨356, false, (65041/200000)⟩, ⟨679, true, (169407/1000000)⟩, ⟨16, true, (28921/250000)⟩, ⟨469, false, (70679/125000)⟩, ⟨467, true, (106649/1000000)⟩, ⟨368, true, (169863/1000000)⟩, ⟨236, true, (11567/100000)⟩, ⟨568, false, (563227/1000000)⟩, ⟨567, true, (53577/500000)⟩, ⟨169, true, (42457/250000)⟩, ⟨367, true, (149457/1000000)⟩, ⟨346, true, (105237/500000)⟩, ⟨167, true, (149583/1000000)⟩, ⟨156, true, (42261/200000)⟩, ⟨345, false, (20559/40000)⟩, ⟨135, false, (326413/500000)⟩, ⟨145, false, (515227/1000000)⟩, ⟨134, false, (162407/250000)⟩, ⟨59, true, (130893/1000000)⟩, ⟨248, true, (130489/1000000)⟩, ⟨149, true, (379033/1000000)⟩, ⟨358, true, (189479/500000)⟩, ⟨349, true, (453169/1000000)⟩, ⟨134, true, (484773/1000000)⟩, ⟨289, true, (27201/50000)⟩, ⟨128, true, (198217/500000)⟩, ⟨259, true, (365073/1000000)⟩, ⟨124, true, (481869/1000000)⟩, ⟨48, true, (9117/25000)⟩, ⟨178, true, (200633/1000000)⟩, ⟨257, true, (66217/500000)⟩, ⟨356, true, (45953/250000)⟩, ⟨28, true, (102263/500000)⟩, ⟨47, true, (13211/100000)⟩, ⟨146, true, (183559/1000000)⟩, ⟨29, true, (12749/62500)⟩, ⟨379, true, (39799/200000)⟩, ⟨179, true, (193033/1000000)⟩, ⟨246, true, (188199/1000000)⟩, ⟨56, true, (37811/200000)⟩, ⟨36, true, (54871/500000)⟩, ⟨359, true, (223949/1000000)⟩, ⟨129, true, (170223/1000000)⟩, ⟨148, true, (112839/500000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 39, 41, 42, 44, 45, 46, 47, 49, 53, 55, 56, 57, 58, 59, 60, 62, 63, 65, 68, 69, 71, 72, 73, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [60, 50, 79, 81, 40, 91], ⟨247, true, (203263/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 51, 80, 82, 33, 39, 38], ⟨278, true, (30993/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [62, 52, 81, 83, 68, 57], ⟨279, false, (530321/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [63, 53, 82, 84, 39, 38], ⟨347, true, (81067/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [64, 54, 83, 85, 33, 82], ⟨157, false, (5016/15625)⟩⟩, ⟨.polynomial 63, [9, 8, 12], ⟨27, true, (184859/500000)⟩⟩, ⟨.polynomial 100, [59, 9, 29], ⟨37, true, (373631/1000000)⟩⟩, ⟨.polynomial 115, [53, 18, 91], ⟨45, true, (431337/1000000)⟩⟩]
def state65 : List Endpoint := [⟨45, true, (431337/1000000)⟩, ⟨37, true, (373631/1000000)⟩, ⟨27, true, (184859/500000)⟩, ⟨157, false, (5016/15625)⟩, ⟨347, true, (81067/500000)⟩, ⟨279, false, (530321/1000000)⟩, ⟨278, true, (30993/125000)⟩, ⟨247, true, (203263/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [54, 16, 87], ⟨49, true, (474893/1000000)⟩⟩, ⟨.polynomial 66, [24, 102, 84], ⟨18, true, (75421/250000)⟩⟩, ⟨.polynomial 67, [29, 99, 95], ⟨239, true, (30167/100000)⟩⟩, ⟨.polynomial 102, [10, 54, 95], ⟨245, true, (428697/1000000)⟩⟩, ⟨.polynomial 68, [55, 10, 89], ⟨258, true, (236689/500000)⟩⟩, ⟨.polynomial 0, [9, 100, 97], ⟨345, true, (174067/500000)⟩⟩, ⟨.polynomial 103, [38, 100, 61], ⟨134, true, (487033/1000000)⟩⟩, ⟨.polynomial 70, [11, 64, 94], ⟨349, true, (454129/1000000)⟩⟩]
def state66 : List Endpoint := [⟨349, true, (454129/1000000)⟩, ⟨134, true, (487033/1000000)⟩, ⟨345, true, (174067/500000)⟩, ⟨258, true, (236689/500000)⟩, ⟨245, true, (428697/1000000)⟩, ⟨239, true, (30167/100000)⟩, ⟨18, true, (75421/250000)⟩, ⟨49, true, (474893/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 104, [60, 102, 42], ⟨135, true, (488117/1000000)⟩⟩, ⟨.polynomial 116, [103, 40, 42], ⟨137, true, (9801/25000)⟩⟩, ⟨.polynomial 71, [104, 36, 93], ⟨138, true, (355863/1000000)⟩⟩, ⟨.polynomial 72, [105, 104, 41], ⟨139, true, (88957/250000)⟩⟩, ⟨.polynomial 2, [104, 101, 25], ⟨145, true, (175731/500000)⟩⟩, ⟨.polynomial 93, [38, 100, 35], ⟨469, true, (11533/31250)⟩⟩, ⟨.polynomial 74, [27, 99, 64], ⟨158, true, (91819/200000)⟩⟩, ⟨.polynomial 94, [44, 100, 24], ⟨568, true, (370199/1000000)⟩⟩]
def state67 : List Endpoint := [⟨568, true, (370199/1000000)⟩, ⟨158, true, (91819/200000)⟩, ⟨469, true, (11533/31250)⟩, ⟨145, true, (175731/500000)⟩, ⟨139, true, (88957/250000)⟩, ⟨138, true, (355863/1000000)⟩, ⟨137, true, (9801/25000)⟩, ⟨135, true, (488117/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 123, [65, 118, 15, 14, 92], ⟨14, true, (51747/250000)⟩⟩, ⟨.polynomial 6, [120, 119, 56, 15, 93], ⟨15, true, (12153/100000)⟩⟩, ⟨.polynomial 8, [118, 117, 15, 58, 89], ⟨234, true, (60727/500000)⟩⟩, ⟨.polynomial 105, [119, 66, 16, 14, 90], ⟨235, true, (103303/500000)⟩⟩, ⟨.polynomial 117, [62, 8, 82, 9, 56], ⟨389, true, (328631/1000000)⟩⟩, ⟨.polynomial 13, [14, 108, 13, 110, 89], ⟨347, true, (162691/1000000)⟩⟩, ⟨.polynomial 15, [13, 107, 117, 7, 91], ⟨157, true, (8301/50000)⟩⟩, ⟨.polynomial 118, [12, 64, 11, 87, 61], ⟨189, true, (66249/200000)⟩⟩]
def state68 : List Endpoint := [⟨189, true, (66249/200000)⟩, ⟨157, true, (8301/50000)⟩, ⟨347, true, (162691/1000000)⟩, ⟨389, true, (328631/1000000)⟩, ⟨235, true, (103303/500000)⟩, ⟨234, true, (60727/500000)⟩, ⟨15, true, (12153/100000)⟩, ⟨14, true, (51747/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 106, [25, 109, 34, 119, 90], ⟨57, true, (103411/500000)⟩⟩, ⟨.polynomial 119, [39, 90, 82, 114, 15], ⟨479, false, (237871/1000000)⟩⟩, ⟨.polynomial 120, [92, 29, 121, 76, 16], ⟨578, false, (46917/200000)⟩⟩, ⟨.polynomial 18, [80, 69, 130, 127, 100], ⟨38, true, (175643/1000000)⟩⟩, ⟨.polynomial 77, [77, 13, 26, 119, 105], ⟨148, true, (114181/500000)⟩⟩, ⟨.polynomial 19, [85, 70, 131, 128, 107], ⟨129, true, (175121/1000000)⟩⟩, ⟨.polynomial 78, [27, 120, 77, 22, 104], ⟨359, true, (113291/500000)⟩⟩, ⟨.polynomial 20, [129, 30, 128, 31, 78, 135, 113], ⟨569, true, (179969/1000000)⟩⟩]
def state69 : List Endpoint := [⟨569, true, (179969/1000000)⟩, ⟨359, true, (113291/500000)⟩, ⟨129, true, (175121/1000000)⟩, ⟨148, true, (114181/500000)⟩, ⟨38, true, (175643/1000000)⟩, ⟨578, false, (46917/200000)⟩, ⟨479, false, (237871/1000000)⟩, ⟨57, true, (103411/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨569, true, (179969/1000000)⟩, ⟨359, true, (113291/500000)⟩, ⟨129, true, (175121/1000000)⟩, ⟨148, true, (114181/500000)⟩, ⟨38, true, (175643/1000000)⟩, ⟨578, false, (46917/200000)⟩, ⟨479, false, (237871/1000000)⟩, ⟨57, true, (103411/500000)⟩, ⟨189, true, (66249/200000)⟩, ⟨157, true, (8301/50000)⟩, ⟨347, true, (162691/1000000)⟩, ⟨389, true, (328631/1000000)⟩, ⟨235, true, (103303/500000)⟩, ⟨234, true, (60727/500000)⟩, ⟨15, true, (12153/100000)⟩, ⟨14, true, (51747/250000)⟩, ⟨568, true, (370199/1000000)⟩, ⟨158, true, (91819/200000)⟩, ⟨469, true, (11533/31250)⟩, ⟨145, true, (175731/500000)⟩, ⟨139, true, (88957/250000)⟩, ⟨138, true, (355863/1000000)⟩, ⟨135, true, (488117/1000000)⟩, ⟨349, true, (454129/1000000)⟩, ⟨134, true, (487033/1000000)⟩, ⟨345, true, (174067/500000)⟩, ⟨258, true, (236689/500000)⟩, ⟨245, true, (428697/1000000)⟩, ⟨239, true, (30167/100000)⟩, ⟨18, true, (75421/250000)⟩, ⟨27, true, (184859/500000)⟩, ⟨279, false, (530321/1000000)⟩, ⟨247, true, (203263/1000000)⟩, ⟨237, true, (152453/1000000)⟩, ⟨678, true, (34009/200000)⟩, ⟨67, true, (1788/15625)⟩, ⟨26, true, (140729/1000000)⟩, ⟨267, true, (114557/1000000)⟩, ⟨78, false, (526051/1000000)⟩, ⟨17, true, (152963/1000000)⟩, ⟨146, false, (324259/1000000)⟩, ⟨356, false, (65041/200000)⟩, ⟨679, true, (169407/1000000)⟩, ⟨16, true, (28921/250000)⟩, ⟨469, false, (70679/125000)⟩, ⟨368, true, (169863/1000000)⟩, ⟨236, true, (11567/100000)⟩, ⟨568, false, (563227/1000000)⟩, ⟨367, true, (149457/1000000)⟩, ⟨346, true, (105237/500000)⟩, ⟨167, true, (149583/1000000)⟩, ⟨156, true, (42261/200000)⟩, ⟨345, false, (20559/40000)⟩, ⟨135, false, (326413/500000)⟩, ⟨145, false, (515227/1000000)⟩, ⟨134, false, (162407/250000)⟩, ⟨149, true, (379033/1000000)⟩, ⟨358, true, (189479/500000)⟩, ⟨259, true, (365073/1000000)⟩, ⟨48, true, (9117/25000)⟩, ⟨246, true, (188199/1000000)⟩, ⟨56, true, (37811/200000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 34, 37, 39, 40, 41, 43, 44, 47, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 79, 81, 91, 92, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 107, [12, 98, 57, 36, 97, 61, 70], ⟨36, true, (111441/1000000)⟩⟩, ⟨.polynomial 108, [26, 44, 20, 0, 23, 102, 56], ⟨56, true, (48041/250000)⟩⟩, ⟨.polynomial 109, [58, 1, 22, 103, 25, 45, 57], ⟨69, true, (196831/1000000)⟩⟩, ⟨.polynomial 23, [104, 29, 101, 30, 62, 98, 81], ⟨468, true, (179527/1000000)⟩⟩, ⟨.polynomial 124, [19, 98, 60, 40, 103, 64, 79], ⟨126, true, (55609/500000)⟩⟩, ⟨.polynomial 110, [30, 0, 24, 51, 29, 100, 58], ⟨246, true, (47741/250000)⟩⟩, ⟨.polynomial 111, [23, 52, 27, 101, 63, 1, 59], ⟨268, true, (983/5000)⟩⟩, ⟨.polynomial 27, [93, 8, 91, 29, 63, 99, 59], ⟨179, true, (98951/500000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (98951/500000)⟩, ⟨268, true, (983/5000)⟩, ⟨246, true, (47741/250000)⟩, ⟨126, true, (55609/500000)⟩, ⟨468, true, (179527/1000000)⟩, ⟨69, true, (196831/1000000)⟩, ⟨56, true, (48041/250000)⟩, ⟨36, true, (111441/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 28, [95, 41, 66, 18, 104, 100, 80], ⟨379, true, (40033/200000)⟩⟩, ⟨.polynomial 30, [101, 12, 91, 33, 66, 95, 63], ⟨378, true, (197533/1000000)⟩⟩, ⟨.polynomial 95, [112, 28, 12, 111, 109, 4, 50], ⟨29, true, (52711/250000)⟩⟩, ⟨.polynomial 121, [40, 29, 19, 112, 110, 7, 84], ⟨146, true, (185559/1000000)⟩⟩, ⟨.polynomial 32, [26, 97, 41, 101, 112, 98, 76], ⟨47, true, (13213/100000)⟩⟩, ⟨.polynomial 96, [116, 29, 110, 11, 17, 108, 54], ⟨28, true, (4221/20000)⟩⟩, ⟨.polynomial 122, [111, 14, 25, 109, 42, 30, 82], ⟨356, true, (7433/40000)⟩⟩, ⟨.polynomial 33, [28, 96, 111, 107, 43, 104, 82], ⟨257, true, (16557/125000)⟩⟩]
def state71 : List Endpoint := [⟨257, true, (16557/125000)⟩, ⟨356, true, (7433/40000)⟩, ⟨28, true, (4221/20000)⟩, ⟨47, true, (13213/100000)⟩, ⟨146, true, (185559/1000000)⟩, ⟨29, true, (52711/250000)⟩, ⟨378, true, (197533/1000000)⟩, ⟨379, true, (40033/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 34, [104, 55, 116, 102, 75, 25, 92], ⟨178, true, (201901/1000000)⟩⟩, ⟨.polynomial 84, [73, 62, 37, 13, 40, 97, 72], ⟨689, true, (52491/200000)⟩⟩, ⟨.polynomial 39, [17, 119, 67], ⟨34, true, (82983/200000)⟩⟩, ⟨.polynomial 112, [18, 17, 4], ⟨35, true, (48943/100000)⟩⟩, ⟨.polynomial 85, [19, 55, 68], ⟨37, true, (37533/100000)⟩⟩, ⟨.polynomial 40, [20, 18, 111], ⟨39, true, (50159/125000)⟩⟩, ⟨.polynomial 42, [123, 120, 18], ⟨48, true, (365527/1000000)⟩⟩, ⟨.polynomial 86, [121, 20, 5], ⟨89, true, (276143/500000)⟩⟩]
def state72 : List Endpoint := [⟨89, true, (276143/500000)⟩, ⟨48, true, (365527/1000000)⟩, ⟨39, true, (50159/125000)⟩, ⟨37, true, (37533/100000)⟩, ⟨35, true, (48943/100000)⟩, ⟨34, true, (82983/200000)⟩, ⟨689, true, (52491/200000)⟩, ⟨178, true, (201901/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 98, [18, 19, 12], ⟨124, true, (487741/1000000)⟩⟩, ⟨.polynomial 87, [120, 20, 76], ⟨125, true, (415523/1000000)⟩⟩, ⟨.polynomial 45, [121, 120, 26], ⟨259, true, (365969/1000000)⟩⟩, ⟨.polynomial 88, [22, 64, 77], ⟨127, true, (187679/500000)⟩⟩, ⟨.polynomial 47, [23, 21, 108], ⟨128, true, (200409/500000)⟩⟩, ⟨.polynomial 89, [22, 123, 11], ⟨289, true, (110411/200000)⟩⟩, ⟨.polynomial 49, [40, 122, 119], ⟨345, true, (348691/1000000)⟩⟩, ⟨.polynomial 99, [80, 122, 19], ⟨134, true, (489033/1000000)⟩⟩]
def state73 : List Endpoint := [⟨134, true, (489033/1000000)⟩, ⟨345, true, (348691/1000000)⟩, ⟨289, true, (110411/200000)⟩, ⟨128, true, (200409/500000)⟩, ⟨127, true, (187679/500000)⟩, ⟨259, true, (365969/1000000)⟩, ⟨125, true, (415523/1000000)⟩, ⟨124, true, (487741/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 50, [42, 23, 116], ⟨349, true, (28491/62500)⟩⟩, ⟨.polynomial 113, [18, 124, 84], ⟨135, true, (49013/100000)⟩⟩, ⟨.polynomial 51, [126, 24, 116], ⟨358, true, (383533/1000000)⟩⟩, ⟨.polynomial 52, [124, 121, 44], ⟨145, true, (17601/50000)⟩⟩, ⟨.polynomial 53, [122, 120, 28], ⟨149, true, (191951/500000)⟩⟩, ⟨.polynomial 55, [46, 119, 20], ⟨158, true, (460921/1000000)⟩⟩, ⟨.polynomial 57, [15, 117], ⟨248, true, (16349/125000)⟩⟩, ⟨.polynomial 58, [12, 117], ⟨59, true, (65607/500000)⟩⟩]
def state74 : List Endpoint := [⟨59, true, (65607/500000)⟩, ⟨248, true, (16349/125000)⟩, ⟨158, true, (460921/1000000)⟩, ⟨149, true, (191951/500000)⟩, ⟨145, true, (17601/50000)⟩, ⟨358, true, (383533/1000000)⟩, ⟨135, true, (49013/100000)⟩, ⟨349, true, (28491/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨59, true, (65607/500000)⟩, ⟨248, true, (16349/125000)⟩, ⟨158, true, (460921/1000000)⟩, ⟨149, true, (191951/500000)⟩, ⟨145, true, (17601/50000)⟩, ⟨358, true, (383533/1000000)⟩, ⟨135, true, (49013/100000)⟩, ⟨349, true, (28491/62500)⟩, ⟨134, true, (489033/1000000)⟩, ⟨345, true, (348691/1000000)⟩, ⟨289, true, (110411/200000)⟩, ⟨128, true, (200409/500000)⟩, ⟨127, true, (187679/500000)⟩, ⟨259, true, (365969/1000000)⟩, ⟨125, true, (415523/1000000)⟩, ⟨124, true, (487741/1000000)⟩, ⟨89, true, (276143/500000)⟩, ⟨48, true, (365527/1000000)⟩, ⟨39, true, (50159/125000)⟩, ⟨37, true, (37533/100000)⟩, ⟨35, true, (48943/100000)⟩, ⟨34, true, (82983/200000)⟩, ⟨689, true, (52491/200000)⟩, ⟨178, true, (201901/1000000)⟩, ⟨257, true, (16557/125000)⟩, ⟨356, true, (7433/40000)⟩, ⟨28, true, (4221/20000)⟩, ⟨47, true, (13213/100000)⟩, ⟨146, true, (185559/1000000)⟩, ⟨29, true, (52711/250000)⟩, ⟨378, true, (197533/1000000)⟩, ⟨379, true, (40033/200000)⟩, ⟨179, true, (98951/500000)⟩, ⟨268, true, (983/5000)⟩, ⟨246, true, (47741/250000)⟩, ⟨126, true, (55609/500000)⟩, ⟨468, true, (179527/1000000)⟩, ⟨69, true, (196831/1000000)⟩, ⟨56, true, (48041/250000)⟩, ⟨36, true, (111441/1000000)⟩, ⟨569, true, (179969/1000000)⟩, ⟨359, true, (113291/500000)⟩, ⟨129, true, (175121/1000000)⟩, ⟨148, true, (114181/500000)⟩, ⟨38, true, (175643/1000000)⟩, ⟨578, false, (46917/200000)⟩, ⟨479, false, (237871/1000000)⟩, ⟨57, true, (103411/500000)⟩, ⟨347, true, (162691/1000000)⟩, ⟨234, true, (60727/500000)⟩, ⟨15, true, (12153/100000)⟩, ⟨568, true, (370199/1000000)⟩, ⟨469, true, (11533/31250)⟩, ⟨239, true, (30167/100000)⟩, ⟨18, true, (75421/250000)⟩, ⟨27, true, (184859/500000)⟩, ⟨279, false, (530321/1000000)⟩, ⟨247, true, (203263/1000000)⟩, ⟨237, true, (152453/1000000)⟩, ⟨678, true, (34009/200000)⟩, ⟨67, true, (1788/15625)⟩, ⟨26, true, (140729/1000000)⟩, ⟨267, true, (114557/1000000)⟩, ⟨78, false, (526051/1000000)⟩, ⟨17, true, (152963/1000000)⟩, ⟨679, true, (169407/1000000)⟩, ⟨469, false, (70679/125000)⟩, ⟨236, true, (11567/100000)⟩, ⟨568, false, (563227/1000000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 53, 54, 56, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 84, 86, 87, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 125, [3, 66], ⟨169, true, (171711/1000000)⟩⟩, ⟨.polynomial 126, [6, 69], ⟨368, true, (172373/1000000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (32399/50000)⟩⟩, ⟨.polynomial 60, [11], ⟨145, false, (510967/1000000)⟩⟩, ⟨.polynomial 92, [13], ⟨135, false, (651309/1000000)⟩⟩, ⟨.polynomial 92, [11], ⟨345, false, (50987/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [92, 40, 114, 67, 56, 20, 10], ⟨156, true, (106261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [93, 41, 115, 68, 71, 19, 100], ⟨167, true, (150401/1000000)⟩⟩]
def state75 : List Endpoint := [⟨167, true, (150401/1000000)⟩, ⟨156, true, (106261/500000)⟩, ⟨345, false, (50987/100000)⟩, ⟨135, false, (651309/1000000)⟩, ⟨145, false, (510967/1000000)⟩, ⟨134, false, (32399/50000)⟩, ⟨368, true, (172373/1000000)⟩, ⟨169, true, (171711/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [93, 110, 46, 69, 29, 57, 17], ⟨346, true, (3309/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [94, 111, 47, 70, 28, 67, 108], ⟨367, true, (75211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [94, 107, 47, 49, 57, 109, 98], ⟨567, true, (671/6250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [74, 70, 116, 71, 92, 56], ⟨568, false, (279969/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [88, 99, 45, 47, 69, 105, 104], ⟨467, true, (53403/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [69, 78, 114, 75, 91, 59], ⟨469, false, (562401/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [89, 36, 115, 47, 123, 68, 120], ⟨16, true, (23137/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 111, 114, 63, 12, 10], ⟨137, false, (8311/15625)⟩⟩]
def state76 : List Endpoint := [⟨137, false, (8311/15625)⟩, ⟨16, true, (23137/200000)⟩, ⟨469, false, (562401/1000000)⟩, ⟨467, true, (53403/500000)⟩, ⟨568, false, (279969/500000)⟩, ⟨567, true, (671/6250)⟩, ⟨367, true, (75211/500000)⟩, ⟨346, true, (3309/15625)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [10, 112, 115, 64, 113, 68, 56], ⟨679, true, (85551/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [14, 45, 115, 8, 26, 12], ⟨356, false, (160637/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [13, 11, 116, 43, 15, 22], ⟨146, false, (80079/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [92, 108, 49, 118, 39, 126], ⟨57, true, (103711/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [93, 109, 50, 119, 64, 101], ⟨78, false, (16411/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [94, 110, 51, 120, 39, 21, 37], ⟨79, true, (5047/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [95, 111, 52, 121, 89, 124, 55], ⟨267, true, (115131/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [96, 112, 53, 122, 17, 123], ⟨347, false, (157419/500000)⟩⟩]
def state77 : List Endpoint := [⟨347, false, (157419/500000)⟩, ⟨267, true, (115131/1000000)⟩, ⟨79, true, (5047/20000)⟩, ⟨78, false, (16411/31250)⟩, ⟨57, true, (103711/500000)⟩, ⟨146, false, (80079/250000)⟩, ⟨356, false, (160637/500000)⟩, ⟨679, true, (85551/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨347, false, (157419/500000)⟩, ⟨267, true, (115131/1000000)⟩, ⟨79, true, (5047/20000)⟩, ⟨78, false, (16411/31250)⟩, ⟨57, true, (103711/500000)⟩, ⟨146, false, (80079/250000)⟩, ⟨356, false, (160637/500000)⟩, ⟨679, true, (85551/500000)⟩, ⟨137, false, (8311/15625)⟩, ⟨16, true, (23137/200000)⟩, ⟨469, false, (562401/1000000)⟩, ⟨467, true, (53403/500000)⟩, ⟨568, false, (279969/500000)⟩, ⟨567, true, (671/6250)⟩, ⟨367, true, (75211/500000)⟩, ⟨346, true, (3309/15625)⟩, ⟨167, true, (150401/1000000)⟩, ⟨156, true, (106261/500000)⟩, ⟨345, false, (50987/100000)⟩, ⟨135, false, (651309/1000000)⟩, ⟨145, false, (510967/1000000)⟩, ⟨134, false, (32399/50000)⟩, ⟨368, true, (172373/1000000)⟩, ⟨169, true, (171711/1000000)⟩, ⟨59, true, (65607/500000)⟩, ⟨248, true, (16349/125000)⟩, ⟨158, true, (460921/1000000)⟩, ⟨149, true, (191951/500000)⟩, ⟨358, true, (383533/1000000)⟩, ⟨135, true, (49013/100000)⟩, ⟨349, true, (28491/62500)⟩, ⟨134, true, (489033/1000000)⟩, ⟨289, true, (110411/200000)⟩, ⟨128, true, (200409/500000)⟩, ⟨259, true, (365969/1000000)⟩, ⟨124, true, (487741/1000000)⟩, ⟨48, true, (365527/1000000)⟩, ⟨178, true, (201901/1000000)⟩, ⟨257, true, (16557/125000)⟩, ⟨356, true, (7433/40000)⟩, ⟨28, true, (4221/20000)⟩, ⟨47, true, (13213/100000)⟩, ⟨146, true, (185559/1000000)⟩, ⟨29, true, (52711/250000)⟩, ⟨378, true, (197533/1000000)⟩, ⟨379, true, (40033/200000)⟩, ⟨179, true, (98951/500000)⟩, ⟨246, true, (47741/250000)⟩, ⟨468, true, (179527/1000000)⟩, ⟨56, true, (48041/250000)⟩, ⟨36, true, (111441/1000000)⟩, ⟨359, true, (113291/500000)⟩, ⟨129, true, (175121/1000000)⟩, ⟨148, true, (114181/500000)⟩, ⟨234, true, (60727/500000)⟩, ⟨15, true, (12153/100000)⟩, ⟨568, true, (370199/1000000)⟩, ⟨239, true, (30167/100000)⟩, ⟨18, true, (75421/250000)⟩, ⟨27, true, (184859/500000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 37, 39, 41, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 62, 63, 65, 66, 67, 73, 74, 75, 77, 78, 79, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [65, 81, 44, 91, 29, 26], ⟨157, true, (166693/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 17, 15, 91, 103, 102, 60], ⟨26, true, (70691/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 1, 87, 90, 102, 51, 11], ⟨67, true, (115177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [23, 2, 88, 91, 39, 102, 61], ⟨78, true, (98479/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 3, 89, 92, 52, 60, 83], ⟨678, true, (1073/6250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [69, 51, 88, 90, 40, 100], ⟨247, true, (102139/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [70, 52, 89, 91, 31, 39, 38], ⟨278, true, (250289/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [71, 53, 90, 92, 77, 59], ⟨279, false, (264737/500000)⟩⟩]
def state78 : List Endpoint := [⟨279, false, (264737/500000)⟩, ⟨278, true, (250289/1000000)⟩, ⟨247, true, (102139/500000)⟩, ⟨678, true, (1073/6250)⟩, ⟨78, true, (98479/250000)⟩, ⟨67, true, (115177/1000000)⟩, ⟨26, true, (70691/500000)⟩, ⟨157, true, (166693/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [72, 54, 91, 93, 39, 38], ⟨347, true, (32667/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [73, 55, 92, 94, 29, 91], ⟨157, false, (318237/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [20, 17, 93, 21, 64, 70, 67], ⟨237, true, (152753/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [23, 6, 92, 24, 66, 20, 69], ⟨17, true, (153139/1000000)⟩⟩, ⟨.polynomial 63, [10, 9, 13], ⟨27, true, (37169/100000)⟩⟩, ⟨.polynomial 100, [63, 10, 27], ⟨37, true, (4713/12500)⟩⟩, ⟨.polynomial 115, [55, 18, 102], ⟨45, true, (54069/125000)⟩⟩, ⟨.polynomial 65, [56, 17, 98], ⟨49, true, (11937/25000)⟩⟩]
def state79 : List Endpoint := [⟨49, true, (11937/25000)⟩, ⟨45, true, (54069/125000)⟩, ⟨37, true, (4713/12500)⟩, ⟨27, true, (37169/100000)⟩, ⟨17, true, (153139/1000000)⟩, ⟨237, true, (152753/1000000)⟩, ⟨157, false, (318237/1000000)⟩, ⟨347, true, (32667/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 101, [20, 12, 97], ⟨58, true, (347169/500000)⟩⟩, ⟨.polynomial 66, [26, 114, 96], ⟨18, true, (60337/200000)⟩⟩, ⟨.polynomial 102, [12, 56, 106], ⟨245, true, (214867/500000)⟩⟩, ⟨.polynomial 68, [57, 12, 100], ⟨258, true, (95149/200000)⟩⟩, ⟨.polynomial 0, [11, 111, 108], ⟨345, true, (69867/200000)⟩⟩, ⟨.polynomial 103, [36, 111, 63], ⟨134, true, (98067/200000)⟩⟩, ⟨.polynomial 70, [13, 67, 105], ⟨349, true, (913/2000)⟩⟩, ⟨.polynomial 104, [62, 113, 40], ⟨135, true, (491347/1000000)⟩⟩]
def state80 : List Endpoint := [⟨135, true, (491347/1000000)⟩, ⟨349, true, (913/2000)⟩, ⟨134, true, (98067/200000)⟩, ⟨345, true, (69867/200000)⟩, ⟨258, true, (95149/200000)⟩, ⟨245, true, (214867/500000)⟩, ⟨18, true, (60337/200000)⟩, ⟨58, true, (347169/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 116, [114, 38, 40], ⟨137, true, (393823/1000000)⟩⟩, ⟨.polynomial 71, [115, 47, 104], ⟨138, true, (358373/1000000)⟩⟩, ⟨.polynomial 72, [116, 115, 49], ⟨139, true, (357711/1000000)⟩⟩, ⟨.polynomial 2, [115, 112, 26], ⟨145, true, (352693/1000000)⟩⟩, ⟨.polynomial 93, [39, 111, 35], ⟨469, true, (92727/250000)⟩⟩, ⟨.polynomial 74, [28, 110, 66], ⟨158, true, (230797/500000)⟩⟩, ⟨.polynomial 94, [43, 111, 25], ⟨568, true, (9301/25000)⟩⟩, ⟨.polynomial 123, [67, 129, 15, 13, 103], ⟨14, true, (25999/125000)⟩⟩]
def state81 : List Endpoint := [⟨14, true, (25999/125000)⟩, ⟨568, true, (9301/25000)⟩, ⟨158, true, (230797/500000)⟩, ⟨469, true, (92727/250000)⟩, ⟨145, true, (352693/1000000)⟩, ⟨139, true, (357711/1000000)⟩, ⟨138, true, (358373/1000000)⟩, ⟨137, true, (393823/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 6, [15, 130, 56, 14, 104], ⟨15, true, (1521/12500)⟩⟩, ⟨.polynomial 8, [129, 128, 90, 58, 100], ⟨234, true, (121561/1000000)⟩⟩, ⟨.polynomial 105, [130, 68, 91, 14, 101], ⟨235, true, (103769/500000)⟩⟩, ⟨.polynomial 117, [63, 8, 86, 9, 54], ⟨389, true, (83829/250000)⟩⟩, ⟨.polynomial 13, [14, 119, 13, 121, 100], ⟨347, true, (20459/125000)⟩⟩, ⟨.polynomial 15, [13, 118, 128, 7, 102], ⟨157, true, (10439/62500)⟩⟩, ⟨.polynomial 118, [12, 65, 11, 91, 59], ⟨189, true, (169193/500000)⟩⟩, ⟨.polynomial 106, [25, 120, 35, 130, 101], ⟨57, true, (104031/500000)⟩⟩]
def state82 : List Endpoint := [⟨57, true, (104031/500000)⟩, ⟨189, true, (169193/500000)⟩, ⟨157, true, (10439/62500)⟩, ⟨347, true, (20459/125000)⟩, ⟨389, true, (83829/250000)⟩, ⟨235, true, (103769/500000)⟩, ⟨234, true, (121561/1000000)⟩, ⟨15, true, (1521/12500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨57, true, (104031/500000)⟩, ⟨189, true, (169193/500000)⟩, ⟨157, true, (10439/62500)⟩, ⟨347, true, (20459/125000)⟩, ⟨389, true, (83829/250000)⟩, ⟨235, true, (103769/500000)⟩, ⟨234, true, (121561/1000000)⟩, ⟨15, true, (1521/12500)⟩, ⟨14, true, (25999/125000)⟩, ⟨568, true, (9301/25000)⟩, ⟨158, true, (230797/500000)⟩, ⟨469, true, (92727/250000)⟩, ⟨145, true, (352693/1000000)⟩, ⟨139, true, (357711/1000000)⟩, ⟨138, true, (358373/1000000)⟩, ⟨137, true, (393823/1000000)⟩, ⟨135, true, (491347/1000000)⟩, ⟨349, true, (913/2000)⟩, ⟨134, true, (98067/200000)⟩, ⟨345, true, (69867/200000)⟩, ⟨258, true, (95149/200000)⟩, ⟨245, true, (214867/500000)⟩, ⟨18, true, (60337/200000)⟩, ⟨58, true, (347169/500000)⟩, ⟨49, true, (11937/25000)⟩, ⟨45, true, (54069/125000)⟩, ⟨27, true, (37169/100000)⟩, ⟨17, true, (153139/1000000)⟩, ⟨237, true, (152753/1000000)⟩, ⟨157, false, (318237/1000000)⟩, ⟨279, false, (264737/500000)⟩, ⟨247, true, (102139/500000)⟩, ⟨678, true, (1073/6250)⟩, ⟨78, true, (98479/250000)⟩, ⟨67, true, (115177/1000000)⟩, ⟨26, true, (70691/500000)⟩, ⟨347, false, (157419/500000)⟩, ⟨267, true, (115131/1000000)⟩, ⟨78, false, (16411/31250)⟩, ⟨146, false, (80079/250000)⟩, ⟨356, false, (160637/500000)⟩, ⟨679, true, (85551/500000)⟩, ⟨16, true, (23137/200000)⟩, ⟨469, false, (562401/1000000)⟩, ⟨568, false, (279969/500000)⟩, ⟨367, true, (75211/500000)⟩, ⟨346, true, (3309/15625)⟩, ⟨167, true, (150401/1000000)⟩, ⟨156, true, (106261/500000)⟩, ⟨345, false, (50987/100000)⟩, ⟨135, false, (651309/1000000)⟩, ⟨145, false, (510967/1000000)⟩, ⟨134, false, (32399/50000)⟩, ⟨368, true, (172373/1000000)⟩, ⟨149, true, (191951/500000)⟩, ⟨358, true, (383533/1000000)⟩, ⟨259, true, (365969/1000000)⟩, ⟨48, true, (365527/1000000)⟩, ⟨178, true, (201901/1000000)⟩, ⟨28, true, (4221/20000)⟩, ⟨29, true, (52711/250000)⟩, ⟨379, true, (40033/200000)⟩, ⟨246, true, (47741/250000)⟩, ⟨56, true, (48041/250000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 67, 68, 74, 76, 77, 80, 83, 85, 87, 89, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141, 142] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 119, [36, 66, 61, 90, 15], ⟨479, false, (46827/200000)⟩⟩, ⟨.polynomial 120, [68, 30, 97, 59, 16], ⟨578, false, (46157/200000)⟩⟩, ⟨.polynomial 18, [61, 57, 25, 103, 76], ⟨38, true, (179933/1000000)⟩⟩, ⟨.polynomial 77, [60, 13, 25, 95, 81], ⟨148, true, (229883/1000000)⟩⟩, ⟨.polynomial 19, [64, 58, 107, 104, 83], ⟨129, true, (89799/500000)⟩⟩, ⟨.polynomial 78, [69, 96, 61, 22, 80], ⟨359, true, (28509/125000)⟩⟩, ⟨.polynomial 20, [105, 30, 104, 31, 62, 110, 89], ⟨569, true, (90317/500000)⟩⟩, ⟨.polynomial 107, [12, 109, 62, 42, 108, 70, 81], ⟨36, true, (28253/250000)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (28253/250000)⟩, ⟨569, true, (90317/500000)⟩, ⟨359, true, (28509/125000)⟩, ⟨129, true, (89799/500000)⟩, ⟨148, true, (229883/1000000)⟩, ⟨38, true, (179933/1000000)⟩, ⟨578, false, (46157/200000)⟩, ⟨479, false, (46827/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 108, [27, 50, 20, 0, 24, 112, 60], ⟨56, true, (97199/500000)⟩⟩, ⟨.polynomial 109, [63, 1, 22, 113, 26, 51, 61], ⟨69, true, (99897/500000)⟩⟩, ⟨.polynomial 23, [114, 30, 112, 31, 67, 109, 92], ⟨468, true, (180129/1000000)⟩⟩, ⟨.polynomial 124, [19, 109, 65, 46, 114, 73, 90], ⟨126, true, (56403/500000)⟩⟩, ⟨.polynomial 110, [31, 0, 24, 77, 30, 111, 62], ⟨246, true, (38631/200000)⟩⟩, ⟨.polynomial 111, [23, 78, 27, 112, 68, 1, 63], ⟨268, true, (24947/125000)⟩⟩, ⟨.polynomial 27, [104, 8, 102, 30, 68, 110, 63], ⟨179, true, (40249/200000)⟩⟩, ⟨.polynomial 28, [106, 43, 71, 18, 115, 111, 91], ⟨379, true, (200937/1000000)⟩⟩]
def state84 : List Endpoint := [⟨379, true, (200937/1000000)⟩, ⟨179, true, (40249/200000)⟩, ⟨268, true, (24947/125000)⟩, ⟨246, true, (38631/200000)⟩, ⟨126, true, (56403/500000)⟩, ⟨468, true, (180129/1000000)⟩, ⟨69, true, (99897/500000)⟩, ⟨56, true, (97199/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 30, [112, 12, 102, 34, 71, 106, 67], ⟨378, true, (200891/1000000)⟩⟩, ⟨.polynomial 95, [122, 28, 12, 121, 120, 4, 56], ⟨29, true, (215913/1000000)⟩⟩, ⟨.polynomial 121, [40, 29, 19, 122, 121, 7, 95], ⟨146, true, (93527/500000)⟩⟩, ⟨.polynomial 32, [26, 108, 41, 112, 42, 109, 87], ⟨47, true, (33047/250000)⟩⟩, ⟨.polynomial 96, [126, 29, 121, 11, 17, 119, 60], ⟨28, true, (216053/1000000)⟩⟩, ⟨.polynomial 122, [122, 14, 25, 120, 85, 30, 93], ⟨356, true, (93637/500000)⟩⟩, ⟨.polynomial 33, [28, 107, 122, 118, 86, 115, 93], ⟨257, true, (132469/1000000)⟩⟩, ⟨.polynomial 34, [115, 50, 46, 113, 80, 25, 103], ⟨178, true, (101353/500000)⟩⟩]
def state85 : List Endpoint := [⟨178, true, (101353/500000)⟩, ⟨257, true, (132469/1000000)⟩, ⟨356, true, (93637/500000)⟩, ⟨28, true, (216053/1000000)⟩, ⟨47, true, (33047/250000)⟩, ⟨146, true, (93527/500000)⟩, ⟨29, true, (215913/1000000)⟩, ⟨378, true, (200891/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨178, true, (101353/500000)⟩, ⟨257, true, (132469/1000000)⟩, ⟨356, true, (93637/500000)⟩, ⟨28, true, (216053/1000000)⟩, ⟨47, true, (33047/250000)⟩, ⟨146, true, (93527/500000)⟩, ⟨29, true, (215913/1000000)⟩, ⟨378, true, (200891/1000000)⟩, ⟨379, true, (200937/1000000)⟩, ⟨179, true, (40249/200000)⟩, ⟨268, true, (24947/125000)⟩, ⟨246, true, (38631/200000)⟩, ⟨126, true, (56403/500000)⟩, ⟨468, true, (180129/1000000)⟩, ⟨69, true, (99897/500000)⟩, ⟨56, true, (97199/500000)⟩, ⟨36, true, (28253/250000)⟩, ⟨569, true, (90317/500000)⟩, ⟨359, true, (28509/125000)⟩, ⟨129, true, (89799/500000)⟩, ⟨148, true, (229883/1000000)⟩, ⟨38, true, (179933/1000000)⟩, ⟨578, false, (46157/200000)⟩, ⟨479, false, (46827/200000)⟩, ⟨57, true, (104031/500000)⟩, ⟨157, true, (10439/62500)⟩, ⟨347, true, (20459/125000)⟩, ⟨234, true, (121561/1000000)⟩, ⟨15, true, (1521/12500)⟩, ⟨568, true, (9301/25000)⟩, ⟨469, true, (92727/250000)⟩, ⟨139, true, (357711/1000000)⟩, ⟨349, true, (913/2000)⟩, ⟨18, true, (60337/200000)⟩, ⟨27, true, (37169/100000)⟩, ⟨17, true, (153139/1000000)⟩, ⟨237, true, (152753/1000000)⟩, ⟨279, false, (264737/500000)⟩, ⟨247, true, (102139/500000)⟩, ⟨678, true, (1073/6250)⟩, ⟨78, true, (98479/250000)⟩, ⟨67, true, (115177/1000000)⟩, ⟨26, true, (70691/500000)⟩, ⟨267, true, (115131/1000000)⟩, ⟨78, false, (16411/31250)⟩, ⟨679, true, (85551/500000)⟩, ⟨16, true, (23137/200000)⟩, ⟨469, false, (562401/1000000)⟩, ⟨568, false, (279969/500000)⟩, ⟨367, true, (75211/500000)⟩, ⟨346, true, (3309/15625)⟩, ⟨167, true, (150401/1000000)⟩, ⟨156, true, (106261/500000)⟩, ⟨134, false, (32399/50000)⟩, ⟨368, true, (172373/1000000)⟩, ⟨149, true, (191951/500000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 33, 35, 37, 41, 46, 50, 51, 52, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 84, [55, 54, 31, 13, 32, 74, 53], ⟨689, true, (6677/25000)⟩⟩, ⟨.polynomial 39, [17, 95, 51], ⟨34, true, (104447/250000)⟩⟩, ⟨.polynomial 112, [18, 17, 4], ⟨35, true, (123671/250000)⟩⟩, ⟨.polynomial 85, [19, 44, 52], ⟨37, true, (378611/1000000)⟩⟩, ⟨.polynomial 40, [20, 18, 88], ⟨39, true, (202903/500000)⟩⟩, ⟨.polynomial 42, [99, 97, 18], ⟨48, true, (366129/1000000)⟩⟩, ⟨.polynomial 127, [30, 46, 82], ⟨58, true, (347489/500000)⟩⟩, ⟨.polynomial 86, [99, 21, 6], ⟨89, true, (279937/500000)⟩⟩]
def state86 : List Endpoint := [⟨89, true, (279937/500000)⟩, ⟨58, true, (347489/500000)⟩, ⟨48, true, (366129/1000000)⟩, ⟨39, true, (202903/500000)⟩, ⟨37, true, (378611/1000000)⟩, ⟨35, true, (123671/250000)⟩, ⟨34, true, (104447/250000)⟩, ⟨689, true, (6677/25000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 98, [19, 20, 13], ⟨124, true, (98603/200000)⟩⟩, ⟨.polynomial 87, [98, 21, 61], ⟨125, true, (52291/125000)⟩⟩, ⟨.polynomial 45, [99, 98, 27], ⟨259, true, (183317/500000)⟩⟩, ⟨.polynomial 88, [23, 54, 62], ⟨127, true, (189169/500000)⟩⟩, ⟨.polynomial 47, [24, 22, 86], ⟨128, true, (202691/500000)⟩⟩, ⟨.polynomial 89, [23, 101, 12], ⟨289, true, (69957/125000)⟩⟩, ⟨.polynomial 49, [40, 100, 97], ⟨345, true, (43709/125000)⟩⟩, ⟨.polynomial 99, [65, 100, 20], ⟨134, true, (49183/100000)⟩⟩]
def state87 : List Endpoint := [⟨134, true, (49183/100000)⟩, ⟨345, true, (43709/125000)⟩, ⟨289, true, (69957/125000)⟩, ⟨128, true, (202691/500000)⟩, ⟨127, true, (189169/500000)⟩, ⟨259, true, (183317/500000)⟩, ⟨125, true, (52291/125000)⟩, ⟨124, true, (98603/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 50, [42, 24, 94], ⟨349, true, (457609/1000000)⟩⟩, ⟨.polynomial 113, [19, 102, 69], ⟨135, true, (123199/250000)⟩⟩, ⟨.polynomial 51, [104, 25, 94], ⟨358, true, (386891/1000000)⟩⟩, ⟨.polynomial 52, [102, 99, 44], ⟨145, true, (5516/15625)⟩⟩, ⟨.polynomial 53, [100, 98, 29], ⟨149, true, (77449/200000)⟩⟩, ⟨.polynomial 55, [46, 97, 21], ⟨158, true, (46273/100000)⟩⟩, ⟨.polynomial 57, [16, 95], ⟨248, true, (131007/1000000)⟩⟩, ⟨.polynomial 58, [12, 95], ⟨59, true, (32863/250000)⟩⟩]
def state88 : List Endpoint := [⟨59, true, (32863/250000)⟩, ⟨248, true, (131007/1000000)⟩, ⟨158, true, (46273/100000)⟩, ⟨149, true, (77449/200000)⟩, ⟨145, true, (5516/15625)⟩, ⟨358, true, (386891/1000000)⟩, ⟨135, true, (123199/250000)⟩, ⟨349, true, (457609/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 125, [3, 71], ⟨169, true, (87177/500000)⟩⟩, ⟨.polynomial 126, [6, 73], ⟨368, true, (87563/500000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (10109/15625)⟩⟩, ⟨.polynomial 60, [11], ⟨145, false, (50817/100000)⟩⟩, ⟨.polynomial 92, [13], ⟨135, false, (81291/125000)⟩⟩, ⟨.polynomial 92, [11], ⟨345, false, (126801/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [103, 41, 124, 72, 58, 20, 10], ⟨156, true, (213461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [104, 42, 125, 73, 66, 19, 111], ⟨167, true, (6043/40000)⟩⟩]
def state89 : List Endpoint := [⟨167, true, (6043/40000)⟩, ⟨156, true, (213461/1000000)⟩, ⟨345, false, (126801/250000)⟩, ⟨135, false, (81291/125000)⟩, ⟨145, false, (50817/100000)⟩, ⟨134, false, (10109/15625)⟩, ⟨368, true, (87563/500000)⟩, ⟨169, true, (87177/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [104, 121, 47, 74, 30, 59, 17], ⟨346, true, (212689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [105, 122, 48, 75, 29, 69, 119], ⟨367, true, (75589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [105, 118, 48, 50, 58, 120, 109], ⟨567, true, (26879/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [79, 74, 127, 76, 104, 57], ⟨568, false, (69693/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [101, 110, 46, 48, 74, 116, 115], ⟨467, true, (106933/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [74, 82, 125, 80, 104, 60], ⟨469, false, (560349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [8, 121, 124, 64, 11, 9], ⟨137, false, (530471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [9, 122, 125, 65, 123, 69, 56], ⟨679, true, (34447/200000)⟩⟩]
def state90 : List Endpoint := [⟨679, true, (34447/200000)⟩, ⟨137, false, (530471/1000000)⟩, ⟨469, false, (560349/1000000)⟩, ⟨467, true, (106933/1000000)⟩, ⟨568, false, (69693/125000)⟩, ⟨567, true, (26879/250000)⟩, ⟨367, true, (75589/500000)⟩, ⟨346, true, (212689/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨679, true, (34447/200000)⟩, ⟨137, false, (530471/1000000)⟩, ⟨469, false, (560349/1000000)⟩, ⟨467, true, (106933/1000000)⟩, ⟨568, false, (69693/125000)⟩, ⟨567, true, (26879/250000)⟩, ⟨367, true, (75589/500000)⟩, ⟨346, true, (212689/1000000)⟩, ⟨167, true, (6043/40000)⟩, ⟨156, true, (213461/1000000)⟩, ⟨345, false, (126801/250000)⟩, ⟨135, false, (81291/125000)⟩, ⟨145, false, (50817/100000)⟩, ⟨134, false, (10109/15625)⟩, ⟨368, true, (87563/500000)⟩, ⟨169, true, (87177/500000)⟩, ⟨59, true, (32863/250000)⟩, ⟨248, true, (131007/1000000)⟩, ⟨158, true, (46273/100000)⟩, ⟨149, true, (77449/200000)⟩, ⟨358, true, (386891/1000000)⟩, ⟨135, true, (123199/250000)⟩, ⟨349, true, (457609/1000000)⟩, ⟨134, true, (49183/100000)⟩, ⟨289, true, (69957/125000)⟩, ⟨128, true, (202691/500000)⟩, ⟨259, true, (183317/500000)⟩, ⟨124, true, (98603/200000)⟩, ⟨89, true, (279937/500000)⟩, ⟨58, true, (347489/500000)⟩, ⟨48, true, (366129/1000000)⟩, ⟨39, true, (202903/500000)⟩, ⟨35, true, (123671/250000)⟩, ⟨178, true, (101353/500000)⟩, ⟨257, true, (132469/1000000)⟩, ⟨356, true, (93637/500000)⟩, ⟨28, true, (216053/1000000)⟩, ⟨47, true, (33047/250000)⟩, ⟨146, true, (93527/500000)⟩, ⟨29, true, (215913/1000000)⟩, ⟨378, true, (200891/1000000)⟩, ⟨379, true, (200937/1000000)⟩, ⟨179, true, (40249/200000)⟩, ⟨268, true, (24947/125000)⟩, ⟨246, true, (38631/200000)⟩, ⟨468, true, (180129/1000000)⟩, ⟨56, true, (97199/500000)⟩, ⟨36, true, (28253/250000)⟩, ⟨359, true, (28509/125000)⟩, ⟨129, true, (89799/500000)⟩, ⟨148, true, (229883/1000000)⟩, ⟨38, true, (179933/1000000)⟩, ⟨234, true, (121561/1000000)⟩, ⟨15, true, (1521/12500)⟩, ⟨568, true, (9301/25000)⟩, ⟨18, true, (60337/200000)⟩, ⟨27, true, (37169/100000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34, 35, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 58, 59, 60, 61, 67, 68, 69, 73, 74, 86, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [64, 78, 40, 88, 32, 29], ⟨57, true, (41703/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [65, 79, 41, 89, 52, 72], ⟨78, false, (1311/2500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [66, 80, 42, 90, 33, 18, 30], ⟨79, true, (254629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [67, 81, 43, 91, 62, 94, 46], ⟨267, true, (115653/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [68, 82, 44, 92, 14, 93], ⟨347, false, (156553/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [69, 83, 45, 93, 26, 23], ⟨157, true, (167477/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 14, 12, 93, 104, 103, 62], ⟨26, true, (70929/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 1, 89, 92, 103, 53, 64], ⟨67, true, (28927/250000)⟩⟩]
def state91 : List Endpoint := [⟨67, true, (28927/250000)⟩, ⟨26, true, (70929/500000)⟩, ⟨157, true, (167477/1000000)⟩, ⟨347, false, (156553/500000)⟩, ⟨267, true, (115653/1000000)⟩, ⟨79, true, (254629/1000000)⟩, ⟨78, false, (1311/2500)⟩, ⟨57, true, (41703/200000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 2, 90, 93, 38, 37, 63], ⟨78, true, (3949/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [21, 3, 91, 94, 54, 63, 85], ⟨678, true, (86391/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [73, 52, 90, 92, 37, 102], ⟨247, true, (20519/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [74, 53, 91, 93, 28, 36, 35], ⟨278, true, (252533/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [75, 54, 92, 94, 81, 61], ⟨279, false, (5287/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [76, 55, 93, 95, 36, 35], ⟨347, true, (82061/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [77, 56, 94, 96, 26, 93], ⟨157, false, (316407/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [17, 15, 95, 18, 67, 74, 73], ⟨237, true, (6119/40000)⟩⟩]
def state92 : List Endpoint := [⟨237, true, (6119/40000)⟩, ⟨157, false, (316407/1000000)⟩, ⟨347, true, (82061/500000)⟩, ⟨279, false, (5287/10000)⟩, ⟨278, true, (252533/1000000)⟩, ⟨247, true, (20519/100000)⟩, ⟨678, true, (86391/500000)⟩, ⟨78, true, (3949/10000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [20, 6, 94, 21, 69, 73, 71], ⟨17, true, (15341/100000)⟩⟩, ⟨.polynomial 63, [10, 9, 13], ⟨27, true, (373219/1000000)⟩⟩, ⟨.polynomial 100, [65, 10, 24], ⟨37, true, (189949/500000)⟩⟩, ⟨.polynomial 115, [56, 18, 104], ⟨45, true, (433703/1000000)⟩⟩, ⟨.polynomial 65, [57, 17, 100], ⟨49, true, (479817/1000000)⟩⟩, ⟨.polynomial 101, [20, 12, 99], ⟨58, true, (139283/200000)⟩⟩, ⟨.polynomial 102, [11, 56, 107], ⟨245, true, (430659/1000000)⟩⟩, ⟨.polynomial 68, [57, 11, 101], ⟨258, true, (239001/500000)⟩⟩]
def state93 : List Endpoint := [⟨258, true, (239001/500000)⟩, ⟨245, true, (430659/1000000)⟩, ⟨58, true, (139283/200000)⟩, ⟨49, true, (479817/1000000)⟩, ⟨45, true, (433703/1000000)⟩, ⟨37, true, (189949/500000)⟩, ⟨27, true, (373219/1000000)⟩, ⟨17, true, (15341/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 0, [10, 112, 109], ⟨345, true, (175061/500000)⟩⟩, ⟨.polynomial 103, [32, 112, 63], ⟨134, true, (492743/1000000)⟩⟩, ⟨.polynomial 70, [12, 67, 106], ⟨349, true, (458059/1000000)⟩⟩, ⟨.polynomial 104, [62, 114, 36], ⟨135, true, (98747/200000)⟩⟩, ⟨.polynomial 116, [115, 34, 36], ⟨137, true, (395253/1000000)⟩⟩, ⟨.polynomial 71, [116, 43, 105], ⟨138, true, (180563/500000)⟩⟩, ⟨.polynomial 72, [117, 116, 45], ⟨139, true, (180177/500000)⟩⟩, ⟨.polynomial 2, [116, 113, 25], ⟨145, true, (353477/1000000)⟩⟩]
def state94 : List Endpoint := [⟨145, true, (353477/1000000)⟩, ⟨139, true, (180177/500000)⟩, ⟨138, true, (180563/500000)⟩, ⟨137, true, (395253/1000000)⟩, ⟨135, true, (98747/200000)⟩, ⟨349, true, (458059/1000000)⟩, ⟨134, true, (492743/1000000)⟩, ⟨345, true, (175061/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨145, true, (353477/1000000)⟩, ⟨139, true, (180177/500000)⟩, ⟨138, true, (180563/500000)⟩, ⟨137, true, (395253/1000000)⟩, ⟨135, true, (98747/200000)⟩, ⟨349, true, (458059/1000000)⟩, ⟨134, true, (492743/1000000)⟩, ⟨345, true, (175061/500000)⟩, ⟨258, true, (239001/500000)⟩, ⟨245, true, (430659/1000000)⟩, ⟨58, true, (139283/200000)⟩, ⟨49, true, (479817/1000000)⟩, ⟨45, true, (433703/1000000)⟩, ⟨37, true, (189949/500000)⟩, ⟨27, true, (373219/1000000)⟩, ⟨17, true, (15341/100000)⟩, ⟨237, true, (6119/40000)⟩, ⟨157, false, (316407/1000000)⟩, ⟨279, false, (5287/10000)⟩, ⟨247, true, (20519/100000)⟩, ⟨678, true, (86391/500000)⟩, ⟨78, true, (3949/10000)⟩, ⟨67, true, (28927/250000)⟩, ⟨26, true, (70929/500000)⟩, ⟨157, true, (167477/1000000)⟩, ⟨347, false, (156553/500000)⟩, ⟨267, true, (115653/1000000)⟩, ⟨78, false, (1311/2500)⟩, ⟨679, true, (34447/200000)⟩, ⟨469, false, (560349/1000000)⟩, ⟨467, true, (106933/1000000)⟩, ⟨568, false, (69693/125000)⟩, ⟨567, true, (26879/250000)⟩, ⟨367, true, (75589/500000)⟩, ⟨346, true, (212689/1000000)⟩, ⟨167, true, (6043/40000)⟩, ⟨156, true, (213461/1000000)⟩, ⟨345, false, (126801/250000)⟩, ⟨135, false, (81291/125000)⟩, ⟨145, false, (50817/100000)⟩, ⟨134, false, (10109/15625)⟩, ⟨368, true, (87563/500000)⟩, ⟨59, true, (32863/250000)⟩, ⟨248, true, (131007/1000000)⟩, ⟨149, true, (77449/200000)⟩, ⟨358, true, (386891/1000000)⟩, ⟨259, true, (183317/500000)⟩, ⟨48, true, (366129/1000000)⟩, ⟨178, true, (101353/500000)⟩, ⟨28, true, (216053/1000000)⟩, ⟨29, true, (215913/1000000)⟩, ⟨379, true, (200937/1000000)⟩, ⟨246, true, (38631/200000)⟩, ⟨56, true, (97199/500000)⟩, ⟨359, true, (28509/125000)⟩, ⟨148, true, (229883/1000000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 58, 62, 65, 68, 71, 73, 76, 78, 80, 82, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 93, [30, 80, 28], ⟨469, true, (46521/125000)⟩⟩, ⟨.polynomial 74, [25, 79, 49], ⟨158, true, (463183/1000000)⟩⟩, ⟨.polynomial 94, [34, 80, 22], ⟨568, true, (186649/500000)⟩⟩, ⟨.polynomial 123, [50, 98, 14, 59, 73], ⟨14, true, (208881/1000000)⟩⟩, ⟨.polynomial 6, [14, 99, 46, 60, 74], ⟨15, true, (121989/1000000)⟩⟩, ⟨.polynomial 8, [98, 97, 63, 48, 71], ⟨234, true, (30409/250000)⟩⟩, ⟨.polynomial 105, [99, 52, 64, 14, 72], ⟨235, true, (104203/500000)⟩⟩, ⟨.polynomial 117, [52, 8, 61, 9, 45], ⟨389, true, (85257/250000)⟩⟩]
def state95 : List Endpoint := [⟨389, true, (85257/250000)⟩, ⟨235, true, (104203/500000)⟩, ⟨234, true, (30409/250000)⟩, ⟨15, true, (121989/1000000)⟩, ⟨14, true, (208881/1000000)⟩, ⟨568, true, (186649/500000)⟩, ⟨158, true, (463183/1000000)⟩, ⟨469, true, (46521/125000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 13, [14, 88, 13, 90, 71], ⟨347, true, (164357/1000000)⟩⟩, ⟨.polynomial 15, [13, 87, 97, 7, 73], ⟨157, true, (167721/1000000)⟩⟩, ⟨.polynomial 118, [12, 54, 11, 65, 50], ⟨189, true, (344191/1000000)⟩⟩, ⟨.polynomial 106, [24, 89, 32, 99, 72], ⟨57, true, (209099/1000000)⟩⟩, ⟨.polynomial 119, [37, 72, 63, 94, 15], ⟨479, false, (57891/250000)⟩⟩, ⟨.polynomial 120, [74, 30, 101, 61, 16], ⟨578, false, (45633/200000)⟩⟩, ⟨.polynomial 18, [63, 59, 24, 107, 82], ⟨38, true, (183441/1000000)⟩⟩, ⟨.polynomial 77, [62, 13, 71, 99, 86], ⟨148, true, (28861/125000)⟩⟩]
def state96 : List Endpoint := [⟨148, true, (28861/125000)⟩, ⟨38, true, (183441/1000000)⟩, ⟨578, false, (45633/200000)⟩, ⟨479, false, (57891/250000)⟩, ⟨57, true, (209099/1000000)⟩, ⟨189, true, (344191/1000000)⟩, ⟨157, true, (167721/1000000)⟩, ⟨347, true, (164357/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 19, [66, 60, 111, 108, 88], ⟨129, true, (182891/1000000)⟩⟩, ⟨.polynomial 78, [75, 100, 63, 22, 86], ⟨359, true, (114547/500000)⟩⟩, ⟨.polynomial 20, [109, 29, 108, 30, 64, 114, 93], ⟨569, true, (90611/500000)⟩⟩, ⟨.polynomial 107, [12, 113, 64, 42, 112, 72, 87], ⟨36, true, (114183/1000000)⟩⟩, ⟨.polynomial 108, [27, 77, 20, 0, 24, 116, 60], ⟨56, true, (195961/1000000)⟩⟩, ⟨.polynomial 109, [65, 1, 22, 117, 26, 78, 61], ⟨69, true, (3157/15625)⟩⟩, ⟨.polynomial 23, [118, 30, 116, 31, 69, 113, 96], ⟨468, true, (36133/200000)⟩⟩, ⟨.polynomial 124, [19, 113, 67, 46, 118, 75, 95], ⟨126, true, (11397/100000)⟩⟩]
def state97 : List Endpoint := [⟨126, true, (11397/100000)⟩, ⟨468, true, (36133/200000)⟩, ⟨69, true, (3157/15625)⟩, ⟨56, true, (195961/1000000)⟩, ⟨36, true, (114183/1000000)⟩, ⟨569, true, (90611/500000)⟩, ⟨359, true, (114547/500000)⟩, ⟨129, true, (182891/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 110, [31, 0, 24, 83, 30, 115, 62], ⟨246, true, (97347/500000)⟩⟩, ⟨.polynomial 111, [23, 84, 27, 116, 70, 1, 63], ⟨268, true, (201829/1000000)⟩⟩, ⟨.polynomial 128, [108, 71, 107, 30, 10, 114, 63], ⟨178, true, (40761/200000)⟩⟩, ⟨.polynomial 27, [109, 9, 107, 31, 71, 115, 64], ⟨179, true, (203541/1000000)⟩⟩, ⟨.polynomial 30, [116, 12, 106, 34, 73, 110, 67], ⟨378, true, (50809/250000)⟩⟩, ⟨.polynomial 129, [117, 73, 106, 35, 11, 111, 68], ⟨379, true, (50743/250000)⟩⟩, ⟨.polynomial 121, [86, 29, 19, 126, 125, 7, 100], ⟨146, true, (188187/1000000)⟩⟩, ⟨.polynomial 32, [26, 112, 87, 116, 41, 113, 93], ⟨47, true, (13247/100000)⟩⟩]
def state98 : List Endpoint := [⟨47, true, (13247/100000)⟩, ⟨146, true, (188187/1000000)⟩, ⟨379, true, (50743/250000)⟩, ⟨378, true, (50809/250000)⟩, ⟨179, true, (203541/1000000)⟩, ⟨178, true, (40761/200000)⟩, ⟨268, true, (201829/1000000)⟩, ⟨246, true, (97347/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨47, true, (13247/100000)⟩, ⟨146, true, (188187/1000000)⟩, ⟨379, true, (50743/250000)⟩, ⟨378, true, (50809/250000)⟩, ⟨179, true, (203541/1000000)⟩, ⟨178, true, (40761/200000)⟩, ⟨268, true, (201829/1000000)⟩, ⟨246, true, (97347/500000)⟩, ⟨126, true, (11397/100000)⟩, ⟨468, true, (36133/200000)⟩, ⟨69, true, (3157/15625)⟩, ⟨56, true, (195961/1000000)⟩, ⟨36, true, (114183/1000000)⟩, ⟨569, true, (90611/500000)⟩, ⟨359, true, (114547/500000)⟩, ⟨129, true, (182891/1000000)⟩, ⟨148, true, (28861/125000)⟩, ⟨38, true, (183441/1000000)⟩, ⟨578, false, (45633/200000)⟩, ⟨479, false, (57891/250000)⟩, ⟨57, true, (209099/1000000)⟩, ⟨157, true, (167721/1000000)⟩, ⟨347, true, (164357/1000000)⟩, ⟨389, true, (85257/250000)⟩, ⟨234, true, (30409/250000)⟩, ⟨15, true, (121989/1000000)⟩, ⟨568, true, (186649/500000)⟩, ⟨469, true, (46521/125000)⟩, ⟨139, true, (180177/500000)⟩, ⟨349, true, (458059/1000000)⟩, ⟨27, true, (373219/1000000)⟩, ⟨17, true, (15341/100000)⟩, ⟨237, true, (6119/40000)⟩, ⟨279, false, (5287/10000)⟩, ⟨247, true, (20519/100000)⟩, ⟨678, true, (86391/500000)⟩, ⟨78, true, (3949/10000)⟩, ⟨67, true, (28927/250000)⟩, ⟨26, true, (70929/500000)⟩, ⟨267, true, (115653/1000000)⟩, ⟨78, false, (1311/2500)⟩, ⟨679, true, (34447/200000)⟩, ⟨469, false, (560349/1000000)⟩, ⟨568, false, (69693/125000)⟩, ⟨367, true, (75589/500000)⟩, ⟨346, true, (212689/1000000)⟩, ⟨167, true, (6043/40000)⟩, ⟨156, true, (213461/1000000)⟩, ⟨134, false, (10109/15625)⟩, ⟨368, true, (87563/500000)⟩, ⟨149, true, (77449/200000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31, 33, 37, 46, 47, 48, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 65, 66, 67, 68, 72, 73, 76, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 122, [88, 13, 23, 86, 53, 26, 61], ⟨356, true, (94201/500000)⟩⟩, ⟨.polynomial 33, [25, 73, 88, 84, 54, 81, 61], ⟨257, true, (66239/500000)⟩⟩, ⟨.polynomial 84, [52, 51, 30, 11, 31, 73, 50], ⟨689, true, (67823/250000)⟩⟩, ⟨.polynomial 39, [15, 94, 48], ⟨34, true, (13121/31250)⟩⟩, ⟨.polynomial 112, [16, 15, 3], ⟨35, true, (249273/500000)⟩⟩, ⟨.polynomial 85, [17, 42, 49], ⟨37, true, (381069/1000000)⟩⟩, ⟨.polynomial 40, [18, 16, 87], ⟨39, true, (409231/1000000)⟩⟩, ⟨.polynomial 42, [98, 96, 16], ⟨48, true, (73333/200000)⟩⟩]
def state99 : List Endpoint := [⟨48, true, (73333/200000)⟩, ⟨39, true, (409231/1000000)⟩, ⟨37, true, (381069/1000000)⟩, ⟨35, true, (249273/500000)⟩, ⟨34, true, (13121/31250)⟩, ⟨689, true, (67823/250000)⟩, ⟨257, true, (66239/500000)⟩, ⟨356, true, (94201/500000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 127, [28, 44, 81], ⟨58, true, (696999/1000000)⟩⟩, ⟨.polynomial 86, [98, 19, 6], ⟨89, true, (28317/50000)⟩⟩, ⟨.polynomial 98, [17, 18, 11], ⟨124, true, (496851/1000000)⟩⟩, ⟨.polynomial 87, [97, 19, 58], ⟨125, true, (420431/1000000)⟩⟩, ⟨.polynomial 45, [98, 97, 25], ⟨259, true, (183611/500000)⟩⟩, ⟨.polynomial 88, [21, 52, 59], ⟨127, true, (190349/500000)⟩⟩, ⟨.polynomial 47, [22, 20, 85], ⟨128, true, (408799/1000000)⟩⟩, ⟨.polynomial 89, [21, 100, 12], ⟨289, true, (566121/1000000)⟩⟩]
def state100 : List Endpoint := [⟨289, true, (566121/1000000)⟩, ⟨128, true, (408799/1000000)⟩, ⟨127, true, (190349/500000)⟩, ⟨259, true, (183611/500000)⟩, ⟨125, true, (420431/1000000)⟩, ⟨124, true, (496851/1000000)⟩, ⟨89, true, (28317/50000)⟩, ⟨58, true, (696999/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 49, [38, 99, 96], ⟨345, true, (350357/1000000)⟩⟩, ⟨.polynomial 99, [62, 99, 18], ⟨134, true, (123469/250000)⟩⟩, ⟨.polynomial 50, [40, 20, 93], ⟨349, true, (460329/1000000)⟩⟩, ⟨.polynomial 113, [18, 101, 66], ⟨135, true, (494863/1000000)⟩⟩, ⟨.polynomial 51, [103, 23, 93], ⟨358, true, (97309/250000)⟩⟩, ⟨.polynomial 52, [101, 98, 42], ⟨145, true, (353721/1000000)⟩⟩, ⟨.polynomial 53, [99, 97, 26], ⟨149, true, (389541/1000000)⟩⟩, ⟨.polynomial 55, [44, 96, 28], ⟨158, true, (232263/500000)⟩⟩]
def state101 : List Endpoint := [⟨158, true, (232263/500000)⟩, ⟨149, true, (389541/1000000)⟩, ⟨145, true, (353721/1000000)⟩, ⟨358, true, (97309/250000)⟩, ⟨135, true, (494863/1000000)⟩, ⟨349, true, (460329/1000000)⟩, ⟨134, true, (123469/250000)⟩, ⟨345, true, (350357/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 57, [16, 94], ⟨248, true, (131199/1000000)⟩⟩, ⟨.polynomial 58, [12, 94], ⟨59, true, (131663/1000000)⟩⟩, ⟨.polynomial 125, [3, 68], ⟨169, true, (176169/1000000)⟩⟩, ⟨.polynomial 126, [6, 70], ⟨368, true, (88549/500000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (646279/1000000)⟩⟩, ⟨.polynomial 60, [11], ⟨145, false, (126531/250000)⟩⟩, ⟨.polynomial 92, [13], ⟨135, false, (649643/1000000)⟩⟩, ⟨.polynomial 92, [11], ⟨345, false, (505137/1000000)⟩⟩]
def state102 : List Endpoint := [⟨345, false, (505137/1000000)⟩, ⟨135, false, (649643/1000000)⟩, ⟨145, false, (126531/250000)⟩, ⟨134, false, (646279/1000000)⟩, ⟨368, true, (88549/500000)⟩, ⟨169, true, (176169/1000000)⟩, ⟨59, true, (131663/1000000)⟩, ⟨248, true, (131199/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [102, 39, 123, 70, 57, 20, 10], ⟨156, true, (8571/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [103, 40, 124, 71, 64, 19, 110], ⟨167, true, (15163/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [103, 120, 45, 72, 30, 58, 17], ⟨346, true, (106673/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [104, 121, 46, 73, 29, 67, 118], ⟨367, true, (30347/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [104, 117, 46, 48, 56, 119, 108], ⟨567, true, (107647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [77, 72, 126, 74, 103, 55], ⟨568, false, (111157/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [100, 109, 44, 46, 72, 115, 114], ⟨467, true, (107047/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [72, 80, 124, 78, 103, 58], ⟨469, false, (27931/50000)⟩⟩]
def state103 : List Endpoint := [⟨469, false, (27931/50000)⟩, ⟨467, true, (107047/1000000)⟩, ⟨568, false, (111157/200000)⟩, ⟨567, true, (107647/1000000)⟩, ⟨367, true, (30347/200000)⟩, ⟨346, true, (106673/500000)⟩, ⟨167, true, (15163/100000)⟩, ⟨156, true, (8571/40000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨469, false, (27931/50000)⟩, ⟨467, true, (107047/1000000)⟩, ⟨568, false, (111157/200000)⟩, ⟨567, true, (107647/1000000)⟩, ⟨367, true, (30347/200000)⟩, ⟨346, true, (106673/500000)⟩, ⟨167, true, (15163/100000)⟩, ⟨156, true, (8571/40000)⟩, ⟨345, false, (505137/1000000)⟩, ⟨135, false, (649643/1000000)⟩, ⟨145, false, (126531/250000)⟩, ⟨134, false, (646279/1000000)⟩, ⟨368, true, (88549/500000)⟩, ⟨169, true, (176169/1000000)⟩, ⟨59, true, (131663/1000000)⟩, ⟨248, true, (131199/1000000)⟩, ⟨158, true, (232263/500000)⟩, ⟨149, true, (389541/1000000)⟩, ⟨358, true, (97309/250000)⟩, ⟨135, true, (494863/1000000)⟩, ⟨349, true, (460329/1000000)⟩, ⟨134, true, (123469/250000)⟩, ⟨289, true, (566121/1000000)⟩, ⟨128, true, (408799/1000000)⟩, ⟨259, true, (183611/500000)⟩, ⟨124, true, (496851/1000000)⟩, ⟨89, true, (28317/50000)⟩, ⟨58, true, (696999/1000000)⟩, ⟨48, true, (73333/200000)⟩, ⟨39, true, (409231/1000000)⟩, ⟨35, true, (249273/500000)⟩, ⟨257, true, (66239/500000)⟩, ⟨356, true, (94201/500000)⟩, ⟨47, true, (13247/100000)⟩, ⟨146, true, (188187/1000000)⟩, ⟨379, true, (50743/250000)⟩, ⟨378, true, (50809/250000)⟩, ⟨179, true, (203541/1000000)⟩, ⟨178, true, (40761/200000)⟩, ⟨268, true, (201829/1000000)⟩, ⟨246, true, (97347/500000)⟩, ⟨468, true, (36133/200000)⟩, ⟨56, true, (195961/1000000)⟩, ⟨36, true, (114183/1000000)⟩, ⟨569, true, (90611/500000)⟩, ⟨359, true, (114547/500000)⟩, ⟨129, true, (182891/1000000)⟩, ⟨148, true, (28861/125000)⟩, ⟨38, true, (183441/1000000)⟩, ⟨347, true, (164357/1000000)⟩, ⟨234, true, (30409/250000)⟩, ⟨15, true, (121989/1000000)⟩, ⟨568, true, (186649/500000)⟩, ⟨469, true, (46521/125000)⟩, ⟨27, true, (373219/1000000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 33, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 62, 64, 65, 66, 67, 70, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [8, 84, 87, 49, 57, 91, 24], ⟨279, true, (39523/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 85, 88, 50, 12, 10], ⟨137, false, (529419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [10, 86, 89, 51, 87, 55, 46], ⟨679, true, (86551/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [66, 80, 39, 90, 33, 30], ⟨57, true, (104773/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [67, 81, 40, 91, 52, 74], ⟨78, false, (104757/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [68, 82, 41, 92, 34, 19, 31], ⟨79, true, (513/2000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [69, 83, 42, 93, 64, 96, 45], ⟨267, true, (7253/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [70, 84, 43, 94, 15, 95], ⟨347, false, (77941/250000)⟩⟩]
def state104 : List Endpoint := [⟨347, false, (77941/250000)⟩, ⟨267, true, (7253/62500)⟩, ⟨79, true, (513/2000)⟩, ⟨78, false, (104757/200000)⟩, ⟨57, true, (104773/500000)⟩, ⟨679, true, (86551/500000)⟩, ⟨137, false, (529419/1000000)⟩, ⟨279, true, (39523/100000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [71, 85, 44, 95, 27, 24], ⟨157, true, (84077/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 15, 13, 95, 106, 105, 63], ⟨26, true, (8889/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 1, 91, 94, 105, 52, 66], ⟨67, true, (116087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 2, 92, 95, 39, 38, 66], ⟨78, true, (49489/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [22, 3, 93, 96, 53, 64, 87], ⟨678, true, (17363/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [75, 50, 92, 94, 38, 104], ⟨247, true, (205853/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [76, 51, 93, 95, 29, 37, 36], ⟨278, true, (254367/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [77, 52, 94, 96, 83, 61], ⟨279, false, (528131/1000000)⟩⟩]
def state105 : List Endpoint := [⟨279, false, (528131/1000000)⟩, ⟨278, true, (254367/1000000)⟩, ⟨247, true, (205853/1000000)⟩, ⟨678, true, (17363/100000)⟩, ⟨78, true, (49489/125000)⟩, ⟨67, true, (116087/1000000)⟩, ⟨26, true, (8889/62500)⟩, ⟨157, true, (84077/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [78, 53, 95, 97, 37, 36], ⟨347, true, (82473/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [79, 54, 96, 98, 27, 95], ⟨157, false, (315069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [18, 15, 97, 19, 68, 76, 75], ⟨237, true, (153161/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [21, 6, 96, 22, 70, 75, 74], ⟨17, true, (153679/1000000)⟩⟩, ⟨.polynomial 63, [10, 9, 13], ⟨27, true, (374359/1000000)⟩⟩, ⟨.polynomial 100, [64, 10, 25], ⟨37, true, (76401/200000)⟩⟩, ⟨.polynomial 115, [55, 18, 106], ⟨45, true, (54377/125000)⟩⟩, ⟨.polynomial 65, [56, 17, 102], ⟨49, true, (48197/100000)⟩⟩]
def state106 : List Endpoint := [⟨49, true, (48197/100000)⟩, ⟨45, true, (54377/125000)⟩, ⟨37, true, (76401/200000)⟩, ⟨27, true, (374359/1000000)⟩, ⟨17, true, (153679/1000000)⟩, ⟨237, true, (153161/1000000)⟩, ⟨157, false, (315069/1000000)⟩, ⟨347, true, (82473/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 101, [20, 12, 101], ⟨58, true, (349229/500000)⟩⟩, ⟨.polynomial 102, [11, 56, 109], ⟨245, true, (431331/1000000)⟩⟩, ⟨.polynomial 130, [12, 25, 105], ⟨249, true, (694083/1000000)⟩⟩, ⟨.polynomial 68, [58, 12, 104], ⟨258, true, (95969/200000)⟩⟩, ⟨.polynomial 0, [11, 115, 112], ⟨345, true, (175473/500000)⟩⟩, ⟨.polynomial 103, [34, 115, 63], ⟨134, true, (494533/1000000)⟩⟩, ⟨.polynomial 70, [13, 65, 109], ⟨349, true, (230459/500000)⟩⟩, ⟨.polynomial 104, [63, 117, 38], ⟨135, true, (495677/1000000)⟩⟩]
def state107 : List Endpoint := [⟨135, true, (495677/1000000)⟩, ⟨349, true, (230459/500000)⟩, ⟨134, true, (494533/1000000)⟩, ⟨345, true, (175473/500000)⟩, ⟨258, true, (95969/200000)⟩, ⟨249, true, (694083/1000000)⟩, ⟨245, true, (431331/1000000)⟩, ⟨58, true, (349229/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨135, true, (495677/1000000)⟩, ⟨349, true, (230459/500000)⟩, ⟨134, true, (494533/1000000)⟩, ⟨345, true, (175473/500000)⟩, ⟨258, true, (95969/200000)⟩, ⟨249, true, (694083/1000000)⟩, ⟨245, true, (431331/1000000)⟩, ⟨58, true, (349229/500000)⟩, ⟨49, true, (48197/100000)⟩, ⟨45, true, (54377/125000)⟩, ⟨37, true, (76401/200000)⟩, ⟨27, true, (374359/1000000)⟩, ⟨17, true, (153679/1000000)⟩, ⟨237, true, (153161/1000000)⟩, ⟨157, false, (315069/1000000)⟩, ⟨279, false, (528131/1000000)⟩, ⟨678, true, (17363/100000)⟩, ⟨78, true, (49489/125000)⟩, ⟨67, true, (116087/1000000)⟩, ⟨26, true, (8889/62500)⟩, ⟨157, true, (84077/500000)⟩, ⟨347, false, (77941/250000)⟩, ⟨267, true, (7253/62500)⟩, ⟨78, false, (104757/200000)⟩, ⟨679, true, (86551/500000)⟩, ⟨279, true, (39523/100000)⟩, ⟨469, false, (27931/50000)⟩, ⟨467, true, (107047/1000000)⟩, ⟨568, false, (111157/200000)⟩, ⟨567, true, (107647/1000000)⟩, ⟨367, true, (30347/200000)⟩, ⟨346, true, (106673/500000)⟩, ⟨167, true, (15163/100000)⟩, ⟨156, true, (8571/40000)⟩, ⟨345, false, (505137/1000000)⟩, ⟨135, false, (649643/1000000)⟩, ⟨145, false, (126531/250000)⟩, ⟨134, false, (646279/1000000)⟩, ⟨368, true, (88549/500000)⟩, ⟨169, true, (176169/1000000)⟩, ⟨59, true, (131663/1000000)⟩, ⟨248, true, (131199/1000000)⟩, ⟨149, true, (389541/1000000)⟩, ⟨358, true, (97309/250000)⟩, ⟨259, true, (183611/500000)⟩, ⟨124, true, (496851/1000000)⟩, ⟨48, true, (73333/200000)⟩, ⟨379, true, (50743/250000)⟩, ⟨178, true, (40761/200000)⟩, ⟨246, true, (97347/500000)⟩, ⟨56, true, (195961/1000000)⟩, ⟨359, true, (114547/500000)⟩, ⟨148, true, (28861/125000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨179, false, (44/125)⟩, ⟨378, false, (172301/500000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 56, 57, 60, 67, 70, 72, 74, 77, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 124, 125, 126, 127, 128, 129] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 116, [83, 30, 32], ⟨137, true, (79273/200000)⟩⟩, ⟨.polynomial 71, [84, 39, 74], ⟨138, true, (181549/500000)⟩⟩, ⟨.polynomial 72, [85, 84, 41], ⟨139, true, (362169/1000000)⟩⟩, ⟨.polynomial 2, [84, 81, 23], ⟨145, true, (177077/500000)⟩⟩, ⟨.polynomial 93, [31, 80, 28], ⟨469, true, (373149/1000000)⟩⟩, ⟨.polynomial 74, [25, 80, 53], ⟨158, true, (464959/1000000)⟩⟩, ⟨.polynomial 94, [35, 81, 22], ⟨568, true, (374277/1000000)⟩⟩, ⟨.polynomial 123, [53, 96, 15, 60, 74], ⟨14, true, (104849/500000)⟩⟩]
def state108 : List Endpoint := [⟨14, true, (104849/500000)⟩, ⟨568, true, (374277/1000000)⟩, ⟨158, true, (464959/1000000)⟩, ⟨469, true, (373149/1000000)⟩, ⟨145, true, (177077/500000)⟩, ⟨139, true, (362169/1000000)⟩, ⟨138, true, (181549/500000)⟩, ⟨137, true, (79273/200000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 6, [15, 97, 48, 61, 75], ⟨15, true, (24457/200000)⟩⟩, ⟨.polynomial 8, [96, 14, 64, 50, 72], ⟨234, true, (121713/1000000)⟩⟩, ⟨.polynomial 105, [97, 54, 65, 14, 73], ⟨235, true, (1307/6250)⟩⟩, ⟨.polynomial 117, [54, 8, 62, 9, 46], ⟨389, true, (345039/1000000)⟩⟩, ⟨.polynomial 11, [57, 88, 17, 90, 72], ⟨247, true, (205867/1000000)⟩⟩, ⟨.polynomial 13, [15, 89, 14, 91, 73], ⟨347, true, (165161/1000000)⟩⟩, ⟨.polynomial 15, [14, 89, 98, 8, 75], ⟨157, true, (168373/1000000)⟩⟩, ⟨.polynomial 118, [13, 57, 12, 67, 52], ⟨189, true, (174121/500000)⟩⟩]
def state109 : List Endpoint := [⟨189, true, (174121/500000)⟩, ⟨157, true, (168373/1000000)⟩, ⟨347, true, (165161/1000000)⟩, ⟨247, true, (205867/1000000)⟩, ⟨389, true, (345039/1000000)⟩, ⟨235, true, (1307/6250)⟩, ⟨234, true, (121713/1000000)⟩, ⟨15, true, (24457/200000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 106, [26, 91, 33, 100, 74], ⟨57, true, (209941/1000000)⟩⟩, ⟨.polynomial 119, [38, 74, 64, 95, 16], ⟨479, false, (45849/200000)⟩⟩, ⟨.polynomial 120, [76, 32, 102, 66, 17], ⟨578, false, (28263/125000)⟩⟩, ⟨.polynomial 77, [65, 13, 72, 99, 87], ⟨148, true, (115969/500000)⟩⟩, ⟨.polynomial 78, [75, 99, 64, 21, 86], ⟨359, true, (57659/250000)⟩⟩, ⟨.polynomial 20, [107, 29, 106, 30, 65, 111, 93], ⟨569, true, (45449/250000)⟩⟩, ⟨.polynomial 107, [11, 110, 65, 41, 109, 72, 87], ⟨36, true, (115033/1000000)⟩⟩, ⟨.polynomial 108, [26, 77, 19, 0, 23, 113, 60], ⟨56, true, (39437/200000)⟩⟩]
def state110 : List Endpoint := [⟨56, true, (39437/200000)⟩, ⟨36, true, (115033/1000000)⟩, ⟨569, true, (45449/250000)⟩, ⟨359, true, (57659/250000)⟩, ⟨148, true, (115969/500000)⟩, ⟨578, false, (28263/125000)⟩, ⟨479, false, (45849/200000)⟩, ⟨57, true, (209941/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 109, [66, 1, 21, 114, 25, 78, 61], ⟨69, true, (50989/250000)⟩⟩, ⟨.polynomial 23, [115, 29, 113, 31, 71, 111, 96], ⟨468, true, (90549/500000)⟩⟩, ⟨.polynomial 124, [18, 111, 68, 45, 115, 75, 95], ⟨126, true, (114819/1000000)⟩⟩, ⟨.polynomial 110, [30, 0, 23, 83, 29, 113, 62], ⟨246, true, (195879/1000000)⟩⟩, ⟨.polynomial 111, [22, 84, 26, 114, 71, 1, 63], ⟨268, true, (5089/25000)⟩⟩, ⟨.polynomial 128, [107, 72, 106, 29, 9, 113, 63], ⟨178, true, (205621/1000000)⟩⟩, ⟨.polynomial 27, [108, 9, 106, 30, 72, 114, 64], ⟨179, true, (102719/500000)⟩⟩, ⟨.polynomial 30, [115, 11, 106, 33, 74, 109, 67], ⟨378, true, (20501/100000)⟩⟩]
def state111 : List Endpoint := [⟨378, true, (20501/100000)⟩, ⟨179, true, (102719/500000)⟩, ⟨178, true, (205621/1000000)⟩, ⟨268, true, (5089/25000)⟩, ⟨246, true, (195879/1000000)⟩, ⟨126, true, (114819/1000000)⟩, ⟨468, true, (90549/500000)⟩, ⟨69, true, (50989/250000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨378, true, (20501/100000)⟩, ⟨179, true, (102719/500000)⟩, ⟨178, true, (205621/1000000)⟩, ⟨268, true, (5089/25000)⟩, ⟨246, true, (195879/1000000)⟩, ⟨126, true, (114819/1000000)⟩, ⟨468, true, (90549/500000)⟩, ⟨69, true, (50989/250000)⟩, ⟨56, true, (39437/200000)⟩, ⟨36, true, (115033/1000000)⟩, ⟨569, true, (45449/250000)⟩, ⟨359, true, (57659/250000)⟩, ⟨148, true, (115969/500000)⟩, ⟨578, false, (28263/125000)⟩, ⟨479, false, (45849/200000)⟩, ⟨57, true, (209941/1000000)⟩, ⟨189, true, (174121/500000)⟩, ⟨157, true, (168373/1000000)⟩, ⟨347, true, (165161/1000000)⟩, ⟨247, true, (205867/1000000)⟩, ⟨389, true, (345039/1000000)⟩, ⟨234, true, (121713/1000000)⟩, ⟨15, true, (24457/200000)⟩, ⟨568, true, (374277/1000000)⟩, ⟨469, true, (373149/1000000)⟩, ⟨139, true, (362169/1000000)⟩, ⟨349, true, (230459/500000)⟩, ⟨134, true, (494533/1000000)⟩, ⟨249, true, (694083/1000000)⟩, ⟨58, true, (349229/500000)⟩, ⟨27, true, (374359/1000000)⟩, ⟨17, true, (153679/1000000)⟩, ⟨237, true, (153161/1000000)⟩, ⟨279, false, (528131/1000000)⟩, ⟨678, true, (17363/100000)⟩, ⟨78, true, (49489/125000)⟩, ⟨67, true, (116087/1000000)⟩, ⟨26, true, (8889/62500)⟩, ⟨267, true, (7253/62500)⟩, ⟨78, false, (104757/200000)⟩, ⟨679, true, (86551/500000)⟩, ⟨279, true, (39523/100000)⟩, ⟨469, false, (27931/50000)⟩, ⟨568, false, (111157/200000)⟩, ⟨367, true, (30347/200000)⟩, ⟨346, true, (106673/500000)⟩, ⟨167, true, (15163/100000)⟩, ⟨156, true, (8571/40000)⟩, ⟨145, false, (126531/250000)⟩, ⟨134, false, (646279/1000000)⟩, ⟨368, true, (88549/500000)⟩, ⟨149, true, (389541/1000000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨158, false, (78634982081/100000000000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨349, false, (196087652779/250000000000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 29, 33, 34, 37, 39, 43, 44, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 68, 69, 70, 74, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 129, [81, 51, 71, 27, 11, 75, 48], ⟨379, true, (204827/1000000)⟩⟩, ⟨.polynomial 121, [53, 25, 17, 88, 87, 7, 65], ⟨146, true, (9451/50000)⟩⟩, ⟨.polynomial 32, [24, 76, 54, 80, 31, 77, 58], ⟨47, true, (132747/1000000)⟩⟩, ⟨.polynomial 122, [87, 13, 23, 86, 57, 26, 63], ⟨356, true, (94623/500000)⟩⟩, ⟨.polynomial 33, [25, 75, 32, 85, 58, 82, 63], ⟨257, true, (132497/1000000)⟩⟩, ⟨.polynomial 84, [56, 55, 30, 11, 31, 75, 54], ⟨689, true, (68639/250000)⟩⟩, ⟨.polynomial 39, [15, 93, 51], ⟨34, true, (421379/1000000)⟩⟩, ⟨.polynomial 112, [16, 15, 3], ⟨35, true, (62683/125000)⟩⟩]
def state112 : List Endpoint := [⟨35, true, (62683/125000)⟩, ⟨34, true, (421379/1000000)⟩, ⟨689, true, (68639/250000)⟩, ⟨257, true, (132497/1000000)⟩, ⟨356, true, (94623/500000)⟩, ⟨47, true, (132747/1000000)⟩, ⟨146, true, (9451/50000)⟩, ⟨379, true, (204827/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 85, [17, 44, 52], ⟨37, true, (76571/200000)⟩⟩, ⟨.polynomial 40, [18, 16, 88], ⟨39, true, (411989/1000000)⟩⟩, ⟨.polynomial 42, [97, 95, 16], ⟨48, true, (183549/500000)⟩⟩, ⟨.polynomial 127, [26, 46, 83], ⟨58, true, (698853/1000000)⟩⟩, ⟨.polynomial 86, [97, 19, 6], ⟨89, true, (71439/125000)⟩⟩, ⟨.polynomial 98, [17, 18, 11], ⟨124, true, (249859/500000)⟩⟩, ⟨.polynomial 131, [33, 55, 87], ⟨249, true, (694097/1000000)⟩⟩, ⟨.polynomial 87, [98, 20, 62], ⟨125, true, (211047/500000)⟩⟩]
def state113 : List Endpoint := [⟨125, true, (211047/500000)⟩, ⟨249, true, (694097/1000000)⟩, ⟨124, true, (249859/500000)⟩, ⟨89, true, (71439/125000)⟩, ⟨58, true, (698853/1000000)⟩, ⟨48, true, (183549/500000)⟩, ⟨39, true, (411989/1000000)⟩, ⟨37, true, (76571/200000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 45, [99, 98, 26], ⟨259, true, (91949/250000)⟩⟩, ⟨.polynomial 88, [22, 55, 63], ⟨127, true, (382497/1000000)⟩⟩, ⟨.polynomial 47, [23, 21, 88], ⟨128, true, (411379/1000000)⟩⟩, ⟨.polynomial 89, [22, 101, 13], ⟨289, true, (142779/250000)⟩⟩, ⟨.polynomial 49, [38, 101, 98], ⟨345, true, (351161/1000000)⟩⟩, ⟨.polynomial 99, [66, 101, 19], ⟨134, true, (247683/500000)⟩⟩, ⟨.polynomial 50, [40, 21, 95], ⟨349, true, (115747/250000)⟩⟩, ⟨.polynomial 113, [19, 103, 70], ⟨135, true, (496521/1000000)⟩⟩]
def state114 : List Endpoint := [⟨135, true, (496521/1000000)⟩, ⟨349, true, (115747/250000)⟩, ⟨134, true, (247683/500000)⟩, ⟨345, true, (351161/1000000)⟩, ⟨289, true, (142779/250000)⟩, ⟨128, true, (411379/1000000)⟩, ⟨127, true, (382497/1000000)⟩, ⟨259, true, (91949/250000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 51, [105, 24, 96], ⟨358, true, (39101/100000)⟩⟩, ⟨.polynomial 52, [103, 100, 42], ⟨145, true, (354373/1000000)⟩⟩, ⟨.polynomial 53, [101, 99, 27], ⟨149, true, (195719/500000)⟩⟩, ⟨.polynomial 55, [44, 99, 29], ⟨158, true, (233497/500000)⟩⟩, ⟨.polynomial 57, [17, 97], ⟨248, true, (65677/500000)⟩⟩, ⟨.polynomial 58, [12, 97], ⟨59, true, (131869/1000000)⟩⟩, ⟨.polynomial 125, [3, 72], ⟨169, true, (177689/1000000)⟩⟩, ⟨.polynomial 126, [6, 74], ⟨368, true, (89289/500000)⟩⟩]
def state115 : List Endpoint := [⟨368, true, (89289/500000)⟩, ⟨169, true, (177689/1000000)⟩, ⟨59, true, (131869/1000000)⟩, ⟨248, true, (65677/500000)⟩, ⟨158, true, (233497/500000)⟩, ⟨149, true, (195719/500000)⟩, ⟨145, true, (354373/1000000)⟩, ⟨358, true, (39101/100000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 60, [6], ⟨134, false, (645627/1000000)⟩⟩, ⟨.polynomial 60, [11], ⟨145, false, (252317/500000)⟩⟩, ⟨.polynomial 92, [13], ⟨135, false, (648839/1000000)⟩⟩, ⟨.polynomial 92, [11], ⟨345, false, (503479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [105, 40, 123, 73, 58, 20, 10], ⟨156, true, (214971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [106, 41, 124, 74, 68, 19, 112], ⟨167, true, (76037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [106, 121, 46, 75, 31, 59, 17], ⟨346, true, (213911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [107, 122, 47, 76, 30, 71, 120], ⟨367, true, (38039/250000)⟩⟩]
def state116 : List Endpoint := [⟨367, true, (38039/250000)⟩, ⟨346, true, (213911/1000000)⟩, ⟨167, true, (76037/500000)⟩, ⟨156, true, (214971/1000000)⟩, ⟨345, false, (503479/1000000)⟩, ⟨135, false, (648839/1000000)⟩, ⟨145, false, (252317/500000)⟩, ⟨134, false, (645627/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨367, true, (38039/250000)⟩, ⟨346, true, (213911/1000000)⟩, ⟨167, true, (76037/500000)⟩, ⟨156, true, (214971/1000000)⟩, ⟨345, false, (503479/1000000)⟩, ⟨135, false, (648839/1000000)⟩, ⟨145, false, (252317/500000)⟩, ⟨134, false, (645627/1000000)⟩, ⟨368, true, (89289/500000)⟩, ⟨169, true, (177689/1000000)⟩, ⟨59, true, (131869/1000000)⟩, ⟨248, true, (65677/500000)⟩, ⟨158, true, (233497/500000)⟩, ⟨149, true, (195719/500000)⟩, ⟨358, true, (39101/100000)⟩, ⟨135, true, (496521/1000000)⟩, ⟨349, true, (115747/250000)⟩, ⟨134, true, (247683/500000)⟩, ⟨289, true, (142779/250000)⟩, ⟨128, true, (411379/1000000)⟩, ⟨259, true, (91949/250000)⟩, ⟨249, true, (694097/1000000)⟩, ⟨124, true, (249859/500000)⟩, ⟨89, true, (71439/125000)⟩, ⟨58, true, (698853/1000000)⟩, ⟨48, true, (183549/500000)⟩, ⟨39, true, (411989/1000000)⟩, ⟨35, true, (62683/125000)⟩, ⟨257, true, (132497/1000000)⟩, ⟨356, true, (94623/500000)⟩, ⟨47, true, (132747/1000000)⟩, ⟨146, true, (9451/50000)⟩, ⟨379, true, (204827/1000000)⟩, ⟨378, true, (20501/100000)⟩, ⟨179, true, (102719/500000)⟩, ⟨178, true, (205621/1000000)⟩, ⟨268, true, (5089/25000)⟩, ⟨246, true, (195879/1000000)⟩, ⟨126, true, (114819/1000000)⟩, ⟨468, true, (90549/500000)⟩, ⟨69, true, (50989/250000)⟩, ⟨56, true, (39437/200000)⟩, ⟨36, true, (115033/1000000)⟩, ⟨569, true, (45449/250000)⟩, ⟨148, true, (115969/500000)⟩, ⟨578, false, (28263/125000)⟩, ⟨479, false, (45849/200000)⟩, ⟨57, true, (209941/1000000)⟩, ⟨347, true, (165161/1000000)⟩, ⟨247, true, (205867/1000000)⟩, ⟨234, true, (121713/1000000)⟩, ⟨15, true, (24457/200000)⟩, ⟨568, true, (374277/1000000)⟩, ⟨469, true, (373149/1000000)⟩, ⟨27, true, (374359/1000000)⟩, ⟨279, false, (528131/1000000)⟩, ⟨678, true, (17363/100000)⟩, ⟨67, true, (116087/1000000)⟩, ⟨267, true, (7253/62500)⟩, ⟨78, false, (104757/200000)⟩, ⟨679, true, (86551/500000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨149, false, (269/500)⟩, ⟨358, false, (265301/500000)⟩, ⟨289, false, (5347/6250)⟩, ⟨128, false, (2321013553/3125000000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨39, false, (73712214627/100000000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 58, 59, 61, 62, 63, 64, 70, 73, 74, 76, 78, 79, 80, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [74, 86, 40, 42, 47, 88, 78], ⟨567, true, (53877/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [60, 57, 93, 58, 73, 46], ⟨568, false, (554447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [70, 79, 38, 40, 51, 84, 83], ⟨467, true, (26783/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [58, 63, 92, 61, 73, 49], ⟨469, false, (139313/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [8, 89, 92, 52, 67, 25, 24], ⟨279, true, (49481/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 90, 93, 53, 12, 10], ⟨137, false, (132099/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [10, 91, 94, 54, 92, 59, 49], ⟨679, true, (43469/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [73, 86, 40, 95, 34, 31], ⟨57, true, (105191/500000)⟩⟩]
def state117 : List Endpoint := [⟨57, true, (105191/500000)⟩, ⟨679, true, (43469/250000)⟩, ⟨137, false, (132099/250000)⟩, ⟨279, true, (49481/125000)⟩, ⟨469, false, (139313/250000)⟩, ⟨467, true, (26783/250000)⟩, ⟨568, false, (554447/1000000)⟩, ⟨567, true, (53877/500000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [74, 87, 41, 96, 34, 18, 31], ⟨79, true, (258023/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [75, 88, 42, 97, 73, 99, 45], ⟨267, true, (116351/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [76, 89, 43, 98, 25, 22], ⟨157, true, (168877/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 13, 11, 98, 107, 106, 65], ⟨26, true, (3563/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 1, 94, 97, 106, 53, 74], ⟨67, true, (116381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [19, 2, 95, 98, 52, 65, 90], ⟨678, true, (174319/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [79, 48, 94, 96, 36, 35], ⟨247, true, (41273/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [80, 49, 95, 97, 26, 34, 33], ⟨278, true, (127889/500000)⟩⟩]
def state118 : List Endpoint := [⟨278, true, (127889/500000)⟩, ⟨247, true, (41273/200000)⟩, ⟨678, true, (174319/1000000)⟩, ⟨67, true, (116381/1000000)⟩, ⟨26, true, (3563/25000)⟩, ⟨157, true, (168877/1000000)⟩, ⟨267, true, (116351/1000000)⟩, ⟨79, true, (258023/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨278, true, (127889/500000)⟩, ⟨247, true, (41273/200000)⟩, ⟨678, true, (174319/1000000)⟩, ⟨67, true, (116381/1000000)⟩, ⟨26, true, (3563/25000)⟩, ⟨157, true, (168877/1000000)⟩, ⟨267, true, (116351/1000000)⟩, ⟨79, true, (258023/1000000)⟩, ⟨57, true, (105191/500000)⟩, ⟨679, true, (43469/250000)⟩, ⟨279, true, (49481/125000)⟩, ⟨469, false, (139313/250000)⟩, ⟨467, true, (26783/250000)⟩, ⟨568, false, (554447/1000000)⟩, ⟨567, true, (53877/500000)⟩, ⟨367, true, (38039/250000)⟩, ⟨346, true, (213911/1000000)⟩, ⟨167, true, (76037/500000)⟩, ⟨156, true, (214971/1000000)⟩, ⟨345, false, (503479/1000000)⟩, ⟨135, false, (648839/1000000)⟩, ⟨145, false, (252317/500000)⟩, ⟨134, false, (645627/1000000)⟩, ⟨368, true, (89289/500000)⟩, ⟨169, true, (177689/1000000)⟩, ⟨149, true, (195719/500000)⟩, ⟨358, true, (39101/100000)⟩, ⟨349, true, (115747/250000)⟩, ⟨134, true, (247683/500000)⟩, ⟨259, true, (91949/250000)⟩, ⟨124, true, (249859/500000)⟩, ⟨48, true, (183549/500000)⟩, ⟨257, true, (132497/1000000)⟩, ⟨356, true, (94623/500000)⟩, ⟨47, true, (132747/1000000)⟩, ⟨146, true, (9451/50000)⟩, ⟨379, true, (204827/1000000)⟩, ⟨179, true, (102719/500000)⟩, ⟨178, true, (205621/1000000)⟩, ⟨246, true, (195879/1000000)⟩, ⟨56, true, (39437/200000)⟩, ⟨148, true, (115969/500000)⟩, ⟨234, true, (121713/1000000)⟩, ⟨15, true, (24457/200000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨149, false, (269/500)⟩, ⟨289, false, (5347/6250)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨249, false, (5347/6250)⟩, ⟨89, false, (171201/200000)⟩, ⟨58, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 33, 36, 38, 41, 44, 45, 46, 47, 48, 50, 51, 53, 57, 60, 66, 67, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [48, 37, 59, 60, 28, 27], ⟨347, true, (165663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [12, 10, 60, 13, 43, 48, 47], ⟨237, true, (76657/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [15, 4, 60, 16, 45, 47, 46], ⟨17, true, (38477/250000)⟩⟩, ⟨.polynomial 63, [7, 6, 9], ⟨27, true, (93813/250000)⟩⟩, ⟨.polynomial 115, [38, 12, 67], ⟨45, true, (436129/1000000)⟩⟩, ⟨.polynomial 65, [39, 12, 64], ⟨49, true, (48377/100000)⟩⟩, ⟨.polynomial 102, [7, 38, 69], ⟨245, true, (215931/500000)⟩⟩, ⟨.polynomial 130, [8, 17, 66], ⟨249, true, (695213/1000000)⟩⟩]
def state119 : List Endpoint := [⟨249, true, (695213/1000000)⟩, ⟨245, true, (215931/500000)⟩, ⟨49, true, (48377/100000)⟩, ⟨45, true, (436129/1000000)⟩, ⟨27, true, (93813/250000)⟩, ⟨17, true, (38477/250000)⟩, ⟨237, true, (76657/500000)⟩, ⟨347, true, (165663/1000000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 68, [40, 8, 66], ⟨258, true, (19251/40000)⟩⟩, ⟨.polynomial 0, [8, 75, 72], ⟨345, true, (351663/1000000)⟩⟩, ⟨.polynomial 103, [26, 75, 45], ⟨134, true, (495931/1000000)⟩⟩, ⟨.polynomial 70, [10, 47, 70], ⟨349, true, (46349/100000)⟩⟩, ⟨.polynomial 104, [45, 77, 30], ⟨135, true, (497217/1000000)⟩⟩, ⟨.polynomial 71, [78, 36, 70], ⟨138, true, (182289/500000)⟩⟩, ⟨.polynomial 72, [79, 78, 38], ⟨139, true, (363689/1000000)⟩⟩, ⟨.polynomial 2, [78, 75, 20], ⟨145, true, (354877/1000000)⟩⟩]
def state120 : List Endpoint := [⟨145, true, (354877/1000000)⟩, ⟨139, true, (363689/1000000)⟩, ⟨138, true, (182289/500000)⟩, ⟨135, true, (497217/1000000)⟩, ⟨349, true, (46349/100000)⟩, ⟨134, true, (495931/1000000)⟩, ⟨345, true, (351663/1000000)⟩, ⟨258, true, (19251/40000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 93, [28, 75, 25], ⟨469, true, (46751/125000)⟩⟩, ⟨.polynomial 74, [22, 75, 55], ⟨158, true, (233749/500000)⟩⟩, ⟨.polynomial 123, [49, 89, 12, 62, 70], ⟨14, true, (210379/1000000)⟩⟩, ⟨.polynomial 105, [88, 48, 65, 10, 68], ⟨235, true, (104843/500000)⟩⟩, ⟨.polynomial 11, [50, 79, 12, 80, 68], ⟨247, true, (103279/500000)⟩⟩, ⟨.polynomial 118, [7, 46, 6, 62, 43], ⟨189, true, (351693/1000000)⟩⟩, ⟨.polynomial 77, [53, 4, 66, 84, 75], ⟨148, true, (116631/500000)⟩⟩, ⟨.polynomial 78, [69, 84, 52, 11, 74], ⟨359, true, (232051/1000000)⟩⟩]
def state121 : List Endpoint := [⟨359, true, (232051/1000000)⟩, ⟨148, true, (116631/500000)⟩, ⟨189, true, (351693/1000000)⟩, ⟨247, true, (103279/500000)⟩, ⟨235, true, (104843/500000)⟩, ⟨14, true, (210379/1000000)⟩, ⟨158, true, (233749/500000)⟩, ⟨469, true, (46751/125000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨359, true, (232051/1000000)⟩, ⟨148, true, (116631/500000)⟩, ⟨189, true, (351693/1000000)⟩, ⟨247, true, (103279/500000)⟩, ⟨235, true, (104843/500000)⟩, ⟨14, true, (210379/1000000)⟩, ⟨469, true, (46751/125000)⟩, ⟨145, true, (354877/1000000)⟩, ⟨135, true, (497217/1000000)⟩, ⟨134, true, (495931/1000000)⟩, ⟨345, true, (351663/1000000)⟩, ⟨258, true, (19251/40000)⟩, ⟨245, true, (215931/500000)⟩, ⟨49, true, (48377/100000)⟩, ⟨45, true, (436129/1000000)⟩, ⟨27, true, (93813/250000)⟩, ⟨17, true, (38477/250000)⟩, ⟨237, true, (76657/500000)⟩, ⟨67, true, (116381/1000000)⟩, ⟨26, true, (3563/25000)⟩, ⟨267, true, (116351/1000000)⟩, ⟨279, true, (49481/125000)⟩, ⟨367, true, (38039/250000)⟩, ⟨167, true, (76037/500000)⟩, ⟨345, false, (503479/1000000)⟩, ⟨135, false, (648839/1000000)⟩, ⟨145, false, (252317/500000)⟩, ⟨134, false, (645627/1000000)⟩, ⟨149, true, (195719/500000)⟩, ⟨358, true, (39101/100000)⟩, ⟨259, true, (91949/250000)⟩, ⟨48, true, (183549/500000)⟩, ⟨246, true, (195879/1000000)⟩, ⟨56, true, (39437/200000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨258, false, (80873343259/100000000000)⟩, ⟨89, false, (171201/200000)⟩, ⟨49, false, (1012574547/1250000000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 27, 28, 30, 34, 39, 41, 43, 44, 45, 46, 49, 50, 53, 55, 63, 64, 68, 69, 70, 71, 74, 76, 78, 79, 80, 81, 82, 83, 84, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.polynomial 20, [50, 13, 49, 14, 30, 54, 42], ⟨569, true, (182289/1000000)⟩⟩, ⟨.polynomial 107, [5, 53, 30, 20, 52, 34, 39], ⟨36, true, (57847/500000)⟩⟩, ⟨.polynomial 108, [12, 37, 9, 0, 10, 56, 29], ⟨56, true, (99113/500000)⟩⟩, ⟨.polynomial 23, [57, 14, 55, 15, 34, 53, 44], ⟨468, true, (181437/1000000)⟩⟩, ⟨.polynomial 124, [9, 53, 32, 23, 57, 36, 44], ⟨126, true, (115509/1000000)⟩⟩, ⟨.polynomial 110, [15, 0, 12, 42, 14, 55, 30], ⟨246, true, (24619/125000)⟩⟩, ⟨.polynomial 27, [52, 6, 51, 14, 34, 54, 30], ⟨179, true, (20701/100000)⟩⟩, ⟨.polynomial 30, [55, 8, 51, 16, 36, 53, 33], ⟨378, true, (51611/250000)⟩⟩]
def state122 : List Endpoint := [⟨378, true, (51611/250000)⟩, ⟨179, true, (20701/100000)⟩, ⟨246, true, (24619/125000)⟩, ⟨126, true, (115509/1000000)⟩, ⟨468, true, (181437/1000000)⟩, ⟨56, true, (99113/500000)⟩, ⟨36, true, (57847/500000)⟩, ⟨569, true, (182289/1000000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 121, [42, 14, 10, 62, 61, 4, 47], ⟨146, true, (94867/500000)⟩⟩, ⟨.polynomial 38, [28, 63, 3], ⟨24, true, (54059/125000)⟩⟩, ⟨.polynomial 132, [29, 7, 60], ⟨25, true, (216873/500000)⟩⟩, ⟨.polynomial 85, [9, 29, 33], ⟨37, true, (384231/1000000)⟩⟩, ⟨.polynomial 42, [66, 64, 8], ⟨48, true, (367437/1000000)⟩⟩, ⟨.polynomial 131, [16, 34, 58], ⟨249, true, (347703/500000)⟩⟩, ⟨.polynomial 45, [64, 63, 13], ⟨259, true, (368289/1000000)⟩⟩, ⟨.polynomial 88, [10, 35, 38], ⟨127, true, (191967/500000)⟩⟩]
def state123 : List Endpoint := [⟨127, true, (191967/500000)⟩, ⟨259, true, (368289/1000000)⟩, ⟨249, true, (347703/500000)⟩, ⟨48, true, (367437/1000000)⟩, ⟨37, true, (384231/1000000)⟩, ⟨25, true, (216873/500000)⟩, ⟨24, true, (54059/125000)⟩, ⟨146, true, (94867/500000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def kept124 : List Endpoint := [⟨127, true, (191967/500000)⟩, ⟨259, true, (368289/1000000)⟩, ⟨249, true, (347703/500000)⟩, ⟨48, true, (367437/1000000)⟩, ⟨37, true, (384231/1000000)⟩, ⟨25, true, (216873/500000)⟩, ⟨24, true, (54059/125000)⟩, ⟨146, true, (94867/500000)⟩, ⟨378, true, (51611/250000)⟩, ⟨179, true, (20701/100000)⟩, ⟨246, true, (24619/125000)⟩, ⟨56, true, (99113/500000)⟩, ⟨27, true, (93813/250000)⟩, ⟨17, true, (38477/250000)⟩, ⟨237, true, (76657/500000)⟩, ⟨26, true, (3563/25000)⟩, ⟨18, true, (60337/200000)⟩, ⟨16, true, (23137/200000)⟩, ⟨239, true, (30167/100000)⟩, ⟨236, true, (11567/100000)⟩, ⟨25, false, (2624855407/4000000000)⟩, ⟨24, false, (41059514303/62500000000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked124 : references state123 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 31, 32, 33, 35, 50, 51, 52, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] = some kept124 := by decide +kernel

def steps124 : List Step := [⟨.polynomial 51, [27, 8, 23], ⟨358, true, (98111/250000)⟩⟩, ⟨.polynomial 53, [26, 25, 10], ⟨149, true, (39301/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [23, 12, 35, 17, 15, 2, 27], ⟨167, true, (30489/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [23, 32, 14, 18, 7, 17, 30], ⟨367, true, (152493/1000000)⟩⟩]
def state124 : List Endpoint := [⟨367, true, (152493/1000000)⟩, ⟨167, true, (30489/200000)⟩, ⟨149, true, (39301/100000)⟩, ⟨358, true, (98111/250000)⟩] ++ kept124
theorem checked124 : replayWithCorners facts clauses kept124 steps124 = some state124 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-367437/1000000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-60337/200000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-30167/100000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347703/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-368289/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-98111/250000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-39301/100000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11567/100000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-23137/200000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-152493/1000000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-30489/200000),[])]
def factor15 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-94867/500000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
def factor32 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor33 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor34 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-54059/125000),[])]
def factor35 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-216873/500000),[])]
def factor36 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-93813/250000),[])]
def factor37 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state124, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨48, true, (367437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((367437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (60337/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((60337/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (30167/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((30167/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347703/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347703/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (368289/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((368289/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (98111/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((98111/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (39301/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((39301/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (11567/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11567/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (23137/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((23137/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (152493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((152493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (30489/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((30489/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (94867/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((94867/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨24, true, (54059/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((54059/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (216873/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((216873/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (93813/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((93813/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((30497/125000),(330927/1000000)), ((238621/1000000),(19781/62500)), ((289929/500000),(123961/200000)), ((272103/500000),(123961/200000)), ((289929/500000),(123961/200000)), ((548131/1000000),(317541/500000)), ((159513/500000),(418953/1000000)), ((79381/250000),(16273/40000)), ((658981/1000000),(355957/500000)), ((634139/1000000),(175051/250000)), ((471237/500000),1), ((30497/125000),(306617/1000000)), ((237787/1000000),(61153/200000)), ((93211/100000),1)]

def box0 : Box := [((29223/200000),(242997/500000)), ((72479/500000),(119823/250000)), ((234699/500000),(390481/500000)), ((254469/500000),(390481/500000)), ((234699/500000),(390481/500000)), ((231/500),(787679/1000000)), ((57027/250000),(584429/1000000)), ((228629/1000000),(588501/1000000)), ((554131/1000000),(806717/1000000)), ((548453/1000000),(201387/250000)), ((410541/500000),1), ((5849/40000),(16541/40000)), ((72479/500000),(119127/250000)), ((204311/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(29223/200000)⟩, ⟨1,1,true,(72479/500000)⟩, ⟨2,3,true,(254469/500000)⟩, ⟨2,11,false,(16541/40000)⟩, ⟨3,0,false,(242997/500000)⟩, ⟨4,12,true,(72479/500000)⟩, ⟨5,11,true,(5849/40000)⟩, ⟨6,1,false,(119823/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((29223/200000),(242997/500000)), ((72479/500000),(7461/15625)), ((234699/500000),(337027/500000)), ((254469/500000),(390481/500000)), ((513247/1000000),(390481/500000)), ((231/500),(135177/200000)), ((57027/250000),(584429/1000000)), ((228629/1000000),(588501/1000000)), ((554131/1000000),(806717/1000000)), ((548453/1000000),(201387/250000)), ((868253/1000000),1), ((5849/40000),(16541/40000)), ((72479/500000),(412673/1000000)), ((430907/500000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(458623/1000000)⟩, ⟨8,4,true,(513247/1000000)⟩, ⟨8,12,false,(412673/1000000)⟩, ⟨9,2,false,(337027/500000)⟩, ⟨9,10,true,(868253/1000000)⟩, ⟨10,5,false,(135177/200000)⟩, ⟨10,13,true,(430907/500000)⟩, ⟨11,1,false,(7461/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((29223/200000),(23897/50000)), ((72479/500000),(7461/15625)), ((234699/500000),(337027/500000)), ((254469/500000),(390481/500000)), ((513247/1000000),(390481/500000)), ((231/500),(135177/200000)), ((118979/500000),(550579/1000000)), ((11957/50000),(68409/125000)), ((554131/1000000),(806717/1000000)), ((581009/1000000),(201387/250000)), ((868253/1000000),1), ((5849/40000),(16541/40000)), ((72479/500000),(412673/1000000)), ((430907/500000),1)]
def cutGroup2 : List Cut := [⟨12,0,false,(23897/50000)⟩, ⟨13,6,false,(581669/1000000)⟩, ⟨14,7,false,(580407/1000000)⟩, ⟨15,7,false,(68409/125000)⟩, ⟨16,9,true,(581009/1000000)⟩, ⟨17,7,true,(11957/50000)⟩, ⟨18,6,false,(550579/1000000)⟩, ⟨19,6,true,(118979/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((29223/200000),(23897/50000)), ((72479/500000),(7461/15625)), ((513247/1000000),(337027/500000)), ((254469/500000),(135177/200000)), ((513247/1000000),(390481/500000)), ((254469/500000),(135177/200000)), ((118979/500000),(129637/250000)), ((11957/50000),(104091/200000)), ((293937/500000),(97441/125000)), ((581009/1000000),(777771/1000000)), ((868253/1000000),1), ((5849/40000),(16541/40000)), ((72479/500000),(412673/1000000)), ((430907/500000),1)]
def cutGroup3 : List Cut := [⟨20,8,true,(293937/500000)⟩, ⟨21,6,false,(129637/250000)⟩, ⟨22,9,false,(777771/1000000)⟩, ⟨23,8,false,(97441/125000)⟩, ⟨24,7,false,(104091/200000)⟩, ⟨25,3,false,(135177/200000)⟩, ⟨25,5,true,(254469/500000)⟩, ⟨26,2,true,(513247/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((175771/1000000),(18021/40000)), ((185957/1000000),(449159/1000000)), ((513247/1000000),(337027/500000)), ((254469/500000),(337027/500000)), ((513247/1000000),(337027/500000)), ((254469/500000),(135177/200000)), ((118979/500000),(129637/250000)), ((11957/50000),(104091/200000)), ((293937/500000),(97441/125000)), ((581009/1000000),(777771/1000000)), ((868253/1000000),1), ((175771/1000000),(16541/40000)), ((185957/1000000),(412673/1000000)), ((430907/500000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(337027/500000)⟩, ⟨27,0,true,(175771/1000000)⟩, ⟨28,1,false,(449159/1000000)⟩, ⟨28,11,true,(175771/1000000)⟩, ⟨29,0,false,(18021/40000)⟩, ⟨29,12,true,(185957/1000000)⟩, ⟨30,1,true,(185957/1000000)⟩, ⟨31,3,false,(337027/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((236313/1000000),(1871/5000)), ((238621/1000000),(112029/250000)), ((513247/1000000),(337027/500000)), ((67901/125000),(337027/500000)), ((513247/1000000),(337027/500000)), ((254469/500000),(135177/200000)), ((118979/500000),(129637/250000)), ((11957/50000),(104091/200000)), ((293937/500000),(97441/125000)), ((581009/1000000),(777771/1000000)), ((868253/1000000),1), ((175771/1000000),(306617/1000000)), ((185957/1000000),(412673/1000000)), ((430907/500000),1)]
def cutGroup5 : List Cut := [⟨32,1,false,(112029/250000)⟩, ⟨33,0,false,(112029/250000)⟩, ⟨0,0,true,(38107/200000)⟩, ⟨34,0,true,(236313/1000000)⟩, ⟨35,1,true,(238621/1000000)⟩, ⟨2,3,true,(67901/125000)⟩, ⟨2,11,false,(306617/1000000)⟩, ⟨3,0,false,(1871/5000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((236313/1000000),(1871/5000)), ((238621/1000000),(74149/200000)), ((54193/100000),(337027/500000)), ((67901/125000),(337027/500000)), ((289929/500000),(337027/500000)), ((268999/500000),(135177/200000)), ((118979/500000),(129637/250000)), ((11957/50000),(104091/200000)), ((293937/500000),(97441/125000)), ((581009/1000000),(777771/1000000)), ((868253/1000000),1), ((10679/50000),(306617/1000000)), ((211569/1000000),(45009/125000)), ((889401/1000000),1)]
def cutGroup6 : List Cut := [⟨3,5,true,(268999/500000)⟩, ⟨4,12,true,(211569/1000000)⟩, ⟨5,1,false,(74149/200000)⟩, ⟨5,2,true,(54193/100000)⟩, ⟨5,11,true,(10679/50000)⟩, ⟨7,12,false,(45009/125000)⟩, ⟨7,13,true,(889401/1000000)⟩, ⟨8,4,true,(289929/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((236313/1000000),(1871/5000)), ((238621/1000000),(74149/200000)), ((54193/100000),(123961/200000)), ((67901/125000),(337027/500000)), ((289929/500000),(337027/500000)), ((268999/500000),(317541/500000)), ((58021/200000),(129637/250000)), ((303449/1000000),(104091/200000)), ((301483/500000),(97441/125000)), ((581009/1000000),(777771/1000000)), ((471237/500000),1), ((10679/50000),(306617/1000000)), ((211569/1000000),(61153/200000)), ((93211/100000),1)]
def cutGroup7 : List Cut := [⟨8,12,false,(61153/200000)⟩, ⟨9,2,false,(123961/200000)⟩, ⟨9,10,true,(471237/500000)⟩, ⟨10,5,false,(317541/500000)⟩, ⟨10,13,true,(93211/100000)⟩, ⟨11,7,true,(303449/1000000)⟩, ⟨12,6,true,(58021/200000)⟩, ⟨36,8,true,(301483/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((236313/1000000),(1871/5000)), ((238621/1000000),(74149/200000)), ((54193/100000),(123961/200000)), ((272103/500000),(337027/500000)), ((289929/500000),(337027/500000)), ((268999/500000),(317541/500000)), ((159513/500000),(418953/1000000)), ((79381/250000),(465557/1000000)), ((658981/1000000),(97441/125000)), ((634139/1000000),(777771/1000000)), ((471237/500000),1), ((10679/50000),(306617/1000000)), ((211569/1000000),(61153/200000)), ((93211/100000),1)]
def cutGroup8 : List Cut := [⟨36,9,true,(149891/250000)⟩, ⟨15,7,false,(465557/1000000)⟩, ⟨16,9,true,(634139/1000000)⟩, ⟨17,7,true,(79381/250000)⟩, ⟨18,6,false,(418953/1000000)⟩, ⟨19,6,true,(159513/500000)⟩, ⟨20,8,true,(658981/1000000)⟩, ⟨22,3,true,(272103/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((236313/1000000),(1871/5000)), ((238621/1000000),(74149/200000)), ((289929/500000),(123961/200000)), ((272103/500000),(317541/500000)), ((289929/500000),(123961/200000)), ((272103/500000),(317541/500000)), ((159513/500000),(418953/1000000)), ((79381/250000),(16273/40000)), ((658981/1000000),(355957/500000)), ((634139/1000000),(175051/250000)), ((471237/500000),1), ((10679/50000),(306617/1000000)), ((211569/1000000),(61153/200000)), ((93211/100000),1)]
def cutGroup9 : List Cut := [⟨22,9,false,(175051/250000)⟩, ⟨23,8,false,(355957/500000)⟩, ⟨24,7,false,(218647/500000)⟩, ⟨37,7,false,(16273/40000)⟩, ⟨25,3,false,(317541/500000)⟩, ⟨25,5,true,(272103/500000)⟩, ⟨26,2,true,(289929/500000)⟩, ⟨26,4,false,(123961/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨27,0,true,(30497/125000)⟩, ⟨28,1,false,(19781/62500)⟩, ⟨28,11,true,(30497/125000)⟩, ⟨29,0,false,(330927/1000000)⟩, ⟨29,5,true,(548131/1000000)⟩, ⟨29,12,true,(237787/1000000)⟩, ⟨31,3,false,(123961/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state124, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state124, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : False := by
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hkept124 := retain_endpoints hstate123 retainChecked124
  have hstate124 := replayWithCorners_sound hs hx hr hkept124 checked124
  exact coordinate_false p hbox hs hstate124


end Stage1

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRpmmppmmmp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR hHPR
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmmpp
