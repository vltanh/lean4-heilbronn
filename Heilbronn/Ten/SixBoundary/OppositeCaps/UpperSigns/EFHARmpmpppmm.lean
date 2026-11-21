module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHABoundsRmpmpp

/-! The scalar contradiction of the EF/HA route Rmpmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpppmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,8,1) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (4,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (4,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-268042153857/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-104644072539/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((2569229491/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5809973456927/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((12599626159/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((12557067597/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-103082697801/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-64285461229/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2009242929/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12978706839/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((490904269347/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-35807520161/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-5647/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-35634006457/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb15 := (Bracket.fact (6,0,5) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,8,5) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb19 := (Bracket.fact (6,8,1) false) :: tb18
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
  exact ht22

def seeds : List Endpoint := [⟨149, false, (508129614409/1000000000000)⟩, ⟨457, false, (445281989881/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨126, false, (20982327339919/31375000000000)⟩, ⟨259, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨19, false, (185245832961/500000000000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (92366841867/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (112126051341/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (508129614409/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((508129614409/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (445281989881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((445281989881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (556006142769/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((556006142769/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (16397502959/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((16397502959/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (856887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((856887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (20982327339919/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((20982327339919/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (73223/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((73223/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875343/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875343/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (5381626813/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((5381626813/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (73223/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((73223/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (185245832961/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((185245832961/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (15981871649/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((15981871649/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (319638559401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((319638559401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (208975180901/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((208975180901/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (373023/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((373023/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (443993857231/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-443993857231/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (143113/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-143113/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (92366841867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-92366841867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (31152644511/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-31152644511/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (563493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-563493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (73721172951/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-73721172951/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (112126051341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-112126051341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11272897033/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11272897033/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (41024819099/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-41024819099/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(-1,[134, 469]), (1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(-1,[25, 457]), (1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(-1,[29, 479]), (-1,[49, 279]), (1,[79, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (1,[169, 245]), (-1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (-1,[249, 67]), (1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (-1,[(0,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (-1,[(2,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 7 0 4 1 9
def clause : Clause := [[(-1,[14, 279]), (-1,[149, 27]), (-1,[19, 247]), (1,[49, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 9 0 4 6 7
def clause : Clause := [[(-1,[46, 279]), (-1,[467, 29]), (-1,[67, 249]), (1,[47, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (1,[479]), (-1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(1,[46, 169]), (-1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.2
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 42, 23], ⟨247, false, (503343/1000000)⟩⟩, ⟨.polynomial 1, [5, 37, 23], ⟨136, false, (670887/1000000)⟩⟩, ⟨.polynomial 2, [68, 55, 66, 59, 16], ⟨29, true, (13371/125000)⟩⟩, ⟨.polynomial 3, [61, 27, 60, 31, 3], ⟨46, true, (89041/500000)⟩⟩, ⟨.polynomial 4, [52, 28, 51, 32, 4], ⟨246, true, (43649/200000)⟩⟩, ⟨.polynomial 5, [45, 29, 43, 33, 5], ⟨346, true, (5293/40000)⟩⟩, ⟨.polynomial 6, [71, 37, 62, 55, 21], ⟨257, true, (22107/200000)⟩⟩, ⟨.polynomial 7, [53, 43, 52, 44, 16], ⟨156, true, (13507/100000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (13507/100000)⟩, ⟨257, true, (22107/200000)⟩, ⟨346, true, (5293/40000)⟩, ⟨246, true, (43649/200000)⟩, ⟨46, true, (89041/500000)⟩, ⟨29, true, (13371/125000)⟩, ⟨136, false, (670887/1000000)⟩, ⟨247, false, (503343/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [45, 26, 42, 0, 6], ⟨157, true, (114927/1000000)⟩⟩, ⟨.polynomial 9, [2, 32, 51, 40, 8], ⟨579, true, (56409/500000)⟩⟩, ⟨.polynomial 10, [7, 36, 63, 57, 23], ⟨129, true, (22583/200000)⟩⟩, ⟨.polynomial 11, [8, 34, 68, 53, 18], ⟨79, true, (107827/1000000)⟩⟩, ⟨.polynomial 12, [40, 56, 36, 58, 38, 57, 20], ⟨169, true, (25043/200000)⟩⟩, ⟨.polynomial 13, [72, 55, 44, 10, 69, 60, 19], ⟨47, true, (164337/1000000)⟩⟩, ⟨.polynomial 14, [65, 42, 50, 62, 59, 54, 16], ⟨236, true, (102151/500000)⟩⟩, ⟨.polynomial 15, [51, 42, 35, 55, 50, 43, 17], ⟨367, true, (68243/500000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (68243/500000)⟩, ⟨236, true, (102151/500000)⟩, ⟨47, true, (164337/1000000)⟩, ⟨169, true, (25043/200000)⟩, ⟨79, true, (107827/1000000)⟩, ⟨129, true, (22583/200000)⟩, ⟨579, true, (56409/500000)⟩, ⟨157, true, (114927/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 40, 61, 73, 79, 45, 23], ⟨56, true, (13101/125000)⟩⟩, ⟨.polynomial 17, [82, 40, 73, 64, 79, 46, 30], ⟨257, true, (1847/12500)⟩⟩, ⟨.polynomial 18, [84, 34, 65, 70, 15, 43, 31], ⟨267, true, (10737/100000)⟩⟩, ⟨.polynomial 19, [15, 2, 51], ⟨45, true, (37589/100000)⟩⟩, ⟨.polynomial 20, [76, 8, 10], ⟨59, true, (62729/200000)⟩⟩, ⟨.polynomial 21, [6, 66, 57], ⟨235, true, (195151/500000)⟩⟩, ⟨.polynomial 22, [17, 67, 54], ⟨245, true, (80849/200000)⟩⟩, ⟨.polynomial 23, [18, 30, 47], ⟨269, false, (282049/500000)⟩⟩]
def state2 : List Endpoint := [⟨269, false, (282049/500000)⟩, ⟨245, true, (80849/200000)⟩, ⟨235, true, (195151/500000)⟩, ⟨59, true, (62729/200000)⟩, ⟨45, true, (37589/100000)⟩, ⟨267, true, (10737/100000)⟩, ⟨257, true, (1847/12500)⟩, ⟨56, true, (13101/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 66, 14], ⟨259, true, (176789/500000)⟩⟩, ⟨.polynomial 25, [6, 67, 41], ⟨269, true, (29337/100000)⟩⟩, ⟨.polynomial 26, [20, 59, 50], ⟨349, true, (12733/40000)⟩⟩, ⟨.polynomial 27, [61, 11, 45], ⟨136, true, (161243/500000)⟩⟩, ⟨.polynomial 28, [60, 56, 20], ⟨145, true, (32107/100000)⟩⟩, ⟨.polynomial 29, [57, 53, 16], ⟨149, true, (62243/200000)⟩⟩, ⟨.polynomial 30, [1], ⟨134, false, (67893/100000)⟩⟩, ⟨.polynomial 31, [68], ⟨345, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (67893/100000)⟩, ⟨149, true, (62243/200000)⟩, ⟨145, true, (32107/100000)⟩, ⟨136, true, (161243/500000)⟩, ⟨349, true, (12733/40000)⟩, ⟨269, true, (29337/100000)⟩, ⟨259, true, (176789/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 59, 86, 18, 11, 61, 53], ⟨579, true, (15063/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 24, 87, 89, 94, 74, 73], ⟨347, true, (214169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,4, false⟩, [45, 1, 22, 90, 14, 91], ⟨47, true, (82181/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [46, 2, 23, 91, 101, 12, 82], ⟨247, true, (281693/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [47, 3, 24, 92, 99, 81, 10], ⟨267, true, (62877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [45, 69, 82, 32, 99, 2, 93], ⟨67, true, (51317/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 56, 1, 81, 13, 59, 57], ⟨579, true, (32309/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [15, 55, 81, 2, 103, 94, 92], ⟨17, true, (7729/62500)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (7729/62500)⟩, ⟨579, true, (32309/250000)⟩, ⟨67, true, (51317/500000)⟩, ⟨267, true, (62877/500000)⟩, ⟨247, true, (281693/1000000)⟩, ⟨47, true, (82181/500000)⟩, ⟨347, true, (214169/1000000)⟩, ⟨579, true, (15063/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (7729/62500)⟩, ⟨579, true, (32309/250000)⟩, ⟨67, true, (51317/500000)⟩, ⟨267, true, (62877/500000)⟩, ⟨247, true, (281693/1000000)⟩, ⟨47, true, (82181/500000)⟩, ⟨347, true, (214169/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (67893/100000)⟩, ⟨149, true, (62243/200000)⟩, ⟨145, true, (32107/100000)⟩, ⟨136, true, (161243/500000)⟩, ⟨349, true, (12733/40000)⟩, ⟨235, true, (195151/500000)⟩, ⟨257, true, (1847/12500)⟩, ⟨56, true, (13101/125000)⟩, ⟨129, true, (22583/200000)⟩, ⟨247, false, (503343/1000000)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨457, false, (445281989881/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨19, false, (185245832961/500000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 18, 22, 23, 29, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 82, 83, 85, 88, 90, 93, 96, 100, 101, 104, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 38, 45, 6, 62, 61, 59], ⟨27, true, (102739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [9, 39, 46, 7, 48, 11], ⟨157, true, (34761/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [21, 35, 39, 45, 63, 62, 1], ⟨26, true, (131767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [22, 36, 40, 46, 12, 37, 33], ⟨169, true, (5543/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,1, false⟩, [22, 0, 40, 43, 33, 30], ⟨16, false, (540767/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,9, false⟩, [23, 1, 41, 44, 33, 60], ⟨69, false, (5129/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [24, 2, 42, 45, 29, 22], ⟨269, false, (534259/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [25, 3, 43, 46, 56, 19], ⟨346, true, (69761/500000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (69761/500000)⟩, ⟨269, false, (534259/1000000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨169, true, (5543/40000)⟩, ⟨26, true, (131767/1000000)⟩, ⟨157, true, (34761/250000)⟩, ⟨27, true, (102739/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [26, 4, 44, 47, 16, 29], ⟨136, false, (110091/200000)⟩⟩, ⟨.polynomial 32, [11, 46], ⟨49, true, (175621/250000)⟩⟩, ⟨.polynomial 33, [13, 47], ⟨249, true, (181401/250000)⟩⟩, ⟨.polynomial 34, [16, 11, 49], ⟨14, true, (190513/500000)⟩⟩, ⟨.polynomial 35, [12, 14, 43], ⟨16, true, (159649/500000)⟩⟩, ⟨.polynomial 36, [27, 64, 11], ⟨125, true, (94951/250000)⟩⟩, ⟨.polynomial 37, [28, 64, 15], ⟨259, true, (92499/250000)⟩⟩, ⟨.polynomial 38, [7, 59, 51], ⟨349, true, (162761/500000)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (162761/500000)⟩, ⟨259, true, (92499/250000)⟩, ⟨125, true, (94951/250000)⟩, ⟨16, true, (159649/500000)⟩, ⟨14, true, (190513/500000)⟩, ⟨249, true, (181401/250000)⟩, ⟨49, true, (175621/250000)⟩, ⟨136, false, (110091/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [55, 52, 12], ⟨149, true, (12983/40000)⟩⟩, ⟨.polynomial 2, [78, 72, 76, 7, 46], ⟨29, true, (4321/40000)⟩⟩, ⟨.polynomial 3, [6, 54, 8, 57, 36], ⟨46, true, (49577/250000)⟩⟩, ⟨.polynomial 4, [72, 55, 8, 58, 37], ⟨246, true, (22403/100000)⟩⟩, ⟨.polynomial 5, [69, 56, 4, 59, 38], ⟨346, true, (140839/1000000)⟩⟩, ⟨.polynomial 7, [7, 67, 73, 68, 46], ⟨156, true, (136383/1000000)⟩⟩, ⟨.polynomial 8, [69, 53, 67, 0, 13], ⟨157, true, (70147/500000)⟩⟩, ⟨.polynomial 9, [37, 58, 73, 65, 40], ⟨579, true, (133451/1000000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (133451/1000000)⟩, ⟨157, true, (70147/500000)⟩, ⟨156, true, (136383/1000000)⟩, ⟨346, true, (140839/1000000)⟩, ⟨246, true, (22403/100000)⟩, ⟨46, true, (49577/250000)⟩, ⟨29, true, (4321/40000)⟩, ⟨149, true, (12983/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [6, 7, 79, 13, 52], ⟨129, true, (61337/500000)⟩⟩, ⟨.polynomial 11, [7, 60, 15, 75, 48], ⟨79, true, (21813/200000)⟩⟩, ⟨.polynomial 40, [37, 82, 57, 83, 71, 41, 53], ⟨367, true, (18017/125000)⟩⟩, ⟨.polynomial 12, [66, 12, 63, 13, 10, 79, 51], ⟨169, true, (145049/1000000)⟩⟩, ⟨.polynomial 41, [65, 13, 63, 80, 64, 42, 52], ⟨679, true, (6723/62500)⟩⟩, ⟨.polynomial 42, [17, 79, 12, 28, 84, 33, 57], ⟨127, true, (909/8000)⟩⟩, ⟨.polynomial 43, [11, 80, 67, 12, 32, 19, 23], ⟨47, true, (48179/250000)⟩⟩, ⟨.polynomial 14, [44, 70, 77, 84, 83, 80, 51], ⟨236, true, (222919/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (222919/1000000)⟩, ⟨47, true, (48179/250000)⟩, ⟨127, true, (909/8000)⟩, ⟨679, true, (6723/62500)⟩, ⟨169, true, (145049/1000000)⟩, ⟨367, true, (18017/125000)⟩, ⟨79, true, (21813/200000)⟩, ⟨129, true, (61337/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [92, 68, 84, 22, 29, 72, 55], ⟨56, true, (107797/1000000)⟩⟩, ⟨.polynomial 17, [93, 68, 89, 22, 32, 73, 61], ⟨257, true, (3809/25000)⟩⟩, ⟨.polynomial 44, [3, 34, 72], ⟨14, true, (20469/50000)⟩⟩, ⟨.polynomial 45, [91, 35, 12], ⟨15, true, (178479/500000)⟩⟩, ⟨.polynomial 21, [4, 88, 82], ⟨235, true, (408919/1000000)⟩⟩, ⟨.polynomial 46, [3, 7, 14], ⟨125, true, (406279/1000000)⟩⟩, ⟨.polynomial 24, [4, 88, 14], ⟨259, true, (378811/1000000)⟩⟩, ⟨.polynomial 47, [9, 42, 70], ⟨126, true, (332379/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (332379/1000000)⟩, ⟨259, true, (378811/1000000)⟩, ⟨125, true, (406279/1000000)⟩, ⟨235, true, (408919/1000000)⟩, ⟨15, true, (178479/500000)⟩, ⟨14, true, (20469/50000)⟩, ⟨257, true, (3809/25000)⟩, ⟨56, true, (107797/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [19, 84, 76], ⟨349, true, (326839/1000000)⟩⟩, ⟨.polynomial 27, [86, 14, 72], ⟨136, true, (41267/125000)⟩⟩, ⟨.polynomial 28, [85, 81, 20], ⟨145, true, (322383/1000000)⟩⟩, ⟨.polynomial 29, [82, 79, 15], ⟨149, true, (331049/1000000)⟩⟩, ⟨.polynomial 48, [81, 80, 15], ⟨479, true, (4587/15625)⟩⟩, ⟨.polynomial 49, [9], ⟨13, true, (178479/500000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (677617/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 24, 47, 103, 44, 99, 7], ⟨267, true, (136331/1000000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (136331/1000000)⟩, ⟨134, false, (677617/1000000)⟩, ⟨13, true, (178479/500000)⟩, ⟨479, true, (4587/15625)⟩, ⟨149, true, (331049/1000000)⟩, ⟨145, true, (322383/1000000)⟩, ⟨136, true, (41267/125000)⟩, ⟨349, true, (326839/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨267, true, (136331/1000000)⟩, ⟨134, false, (677617/1000000)⟩, ⟨13, true, (178479/500000)⟩, ⟨479, true, (4587/15625)⟩, ⟨149, true, (331049/1000000)⟩, ⟨136, true, (41267/125000)⟩, ⟨349, true, (326839/1000000)⟩, ⟨259, true, (378811/1000000)⟩, ⟨125, true, (406279/1000000)⟩, ⟨235, true, (408919/1000000)⟩, ⟨14, true, (20469/50000)⟩, ⟨257, true, (3809/25000)⟩, ⟨56, true, (107797/1000000)⟩, ⟨236, true, (222919/1000000)⟩, ⟨47, true, (48179/250000)⟩, ⟨127, true, (909/8000)⟩, ⟨679, true, (6723/62500)⟩, ⟨169, true, (145049/1000000)⟩, ⟨367, true, (18017/125000)⟩, ⟨79, true, (21813/200000)⟩, ⟨129, true, (61337/500000)⟩, ⟨346, true, (140839/1000000)⟩, ⟨246, true, (22403/100000)⟩, ⟨16, true, (159649/500000)⟩, ⟨249, true, (181401/250000)⟩, ⟨49, true, (175621/250000)⟩, ⟨136, false, (110091/200000)⟩, ⟨269, false, (534259/1000000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨27, true, (102739/1000000)⟩, ⟨17, true, (7729/62500)⟩, ⟨67, true, (51317/500000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨457, false, (445281989881/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 35, 37, 38, 39, 41, 42, 43, 47, 48, 50, 55, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [29, 45, 32, 31, 69, 61, 21], ⟨347, true, (56217/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [29, 17, 20, 33, 73, 23, 25], ⟨247, true, (289203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [43, 60, 65, 15, 10, 61], ⟨156, true, (27949/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [43, 58, 66, 25, 33, 17, 70], ⟨67, true, (107777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [43, 7, 66, 2, 43], ⟨247, false, (19551/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 5,9, false⟩, [44, 8, 67, 3, 12, 57], ⟨579, true, (34231/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [33, 22, 68, 6, 76, 29, 72], ⟨17, true, (16549/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 57, 64, 6, 80, 79, 77], ⟨27, true, (51379/500000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (51379/500000)⟩, ⟨17, true, (16549/125000)⟩, ⟨579, true, (34231/250000)⟩, ⟨247, false, (19551/40000)⟩, ⟨67, true, (107777/1000000)⟩, ⟨156, true, (27949/200000)⟩, ⟨247, true, (289203/1000000)⟩, ⟨347, true, (56217/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [34, 53, 26, 65, 67, 5], ⟨157, true, (70431/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [44, 56, 58, 64, 81, 80, 1], ⟨26, true, (65889/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [44, 27, 58, 61, 20, 35], ⟨46, true, (203497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [45, 28, 59, 62, 50, 31], ⟨269, false, (532473/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [46, 29, 60, 63, 73, 18], ⟨346, true, (141081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [47, 30, 61, 64, 14, 50], ⟨136, false, (274811/500000)⟩⟩, ⟨.polynomial 32, [10, 63], ⟨49, true, (707627/1000000)⟩⟩, ⟨.polynomial 33, [15, 64], ⟨249, true, (736181/1000000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (736181/1000000)⟩, ⟨49, true, (707627/1000000)⟩, ⟨136, false, (274811/500000)⟩, ⟨346, true, (141081/1000000)⟩, ⟨269, false, (532473/1000000)⟩, ⟨46, true, (203497/1000000)⟩, ⟨26, true, (65889/500000)⟩, ⟨157, true, (70431/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 50, [5, 28, 71], ⟨45, true, (202147/500000)⟩⟩, ⟨.polynomial 34, [31, 10, 67], ⟨14, true, (104527/250000)⟩⟩, ⟨.polynomial 35, [11, 14, 63], ⟨16, true, (333169/1000000)⟩⟩, ⟨.polynomial 36, [30, 34, 10], ⟨125, true, (406847/1000000)⟩⟩, ⟨.polynomial 37, [31, 82, 14], ⟨259, true, (95571/250000)⟩⟩, ⟨.polynomial 38, [8, 77, 69], ⟨349, true, (327081/1000000)⟩⟩, ⟨.polynomial 2, [94, 88, 92, 7, 66], ⟨29, true, (54333/500000)⟩⟩, ⟨.polynomial 4, [87, 71, 7, 74, 57], ⟨246, true, (45193/200000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (45193/200000)⟩, ⟨29, true, (54333/500000)⟩, ⟨349, true, (327081/1000000)⟩, ⟨259, true, (95571/250000)⟩, ⟨125, true, (406847/1000000)⟩, ⟨16, true, (333169/1000000)⟩, ⟨14, true, (104527/250000)⟩, ⟨45, true, (202147/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 5, [85, 72, 2, 75, 58], ⟨346, true, (1129/8000)⟩⟩, ⟨.polynomial 7, [5, 83, 88, 84, 66], ⟨156, true, (139817/1000000)⟩⟩, ⟨.polynomial 8, [85, 71, 83, 0, 12], ⟨157, true, (141087/1000000)⟩⟩, ⟨.polynomial 9, [38, 30, 89, 81, 22], ⟨579, true, (36149/250000)⟩⟩, ⟨.polynomial 10, [5, 32, 94, 12, 71], ⟨129, true, (124941/1000000)⟩⟩, ⟨.polynomial 11, [6, 32, 14, 91, 68], ⟨79, true, (893/8000)⟩⟩, ⟨.polynomial 40, [35, 97, 75, 98, 87, 42, 72], ⟨367, true, (36421/250000)⟩⟩, ⟨.polynomial 12, [82, 10, 79, 11, 35, 94, 71], ⟨169, true, (151233/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (151233/1000000)⟩, ⟨367, true, (36421/250000)⟩, ⟨79, true, (893/8000)⟩, ⟨129, true, (124941/1000000)⟩, ⟨579, true, (36149/250000)⟩, ⟨157, true, (141087/1000000)⟩, ⟨156, true, (139817/1000000)⟩, ⟨346, true, (1129/8000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨169, true, (151233/1000000)⟩, ⟨367, true, (36421/250000)⟩, ⟨79, true, (893/8000)⟩, ⟨129, true, (124941/1000000)⟩, ⟨579, true, (36149/250000)⟩, ⟨157, true, (141087/1000000)⟩, ⟨156, true, (139817/1000000)⟩, ⟨346, true, (1129/8000)⟩, ⟨246, true, (45193/200000)⟩, ⟨259, true, (95571/250000)⟩, ⟨16, true, (333169/1000000)⟩, ⟨14, true, (104527/250000)⟩, ⟨45, true, (202147/500000)⟩, ⟨249, true, (736181/1000000)⟩, ⟨49, true, (707627/1000000)⟩, ⟨136, false, (274811/500000)⟩, ⟨269, false, (532473/1000000)⟩, ⟨26, true, (65889/500000)⟩, ⟨27, true, (51379/500000)⟩, ⟨17, true, (16549/125000)⟩, ⟨67, true, (107777/1000000)⟩, ⟨247, true, (289203/1000000)⟩, ⟨267, true, (136331/1000000)⟩, ⟨13, true, (178479/500000)⟩, ⟨479, true, (4587/15625)⟩, ⟨149, true, (331049/1000000)⟩, ⟨235, true, (408919/1000000)⟩, ⟨257, true, (3809/25000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 28, 30, 32, 34, 35, 36, 41, 43, 60, 61, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [45, 9, 24, 59, 44, 27, 36], ⟨679, true, (22363/200000)⟩⟩, ⟨.polynomial 42, [12, 59, 26, 19, 63, 22, 40], ⟨127, true, (119389/1000000)⟩⟩, ⟨.polynomial 51, [14, 55, 52, 25, 65, 59, 36], ⟨47, true, (208291/1000000)⟩⟩, ⟨.polynomial 14, [29, 50, 57, 63, 62, 60, 35], ⟨236, true, (226033/1000000)⟩⟩, ⟨.polynomial 16, [70, 48, 63, 18, 21, 52, 39], ⟨56, true, (13543/125000)⟩⟩, ⟨.polynomial 17, [71, 29, 68, 18, 23, 53, 44], ⟨257, true, (78341/500000)⟩⟩, ⟨.polynomial 44, [3, 25, 52], ⟨14, true, (433683/1000000)⟩⟩, ⟨.polynomial 45, [70, 26, 12], ⟨15, true, (366479/1000000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (366479/1000000)⟩, ⟨14, true, (433683/1000000)⟩, ⟨257, true, (78341/500000)⟩, ⟨56, true, (13543/125000)⟩, ⟨236, true, (226033/1000000)⟩, ⟨47, true, (208291/1000000)⟩, ⟨127, true, (119389/1000000)⟩, ⟨679, true, (22363/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [4, 67, 62], ⟨235, true, (412033/1000000)⟩⟩, ⟨.polynomial 46, [3, 7, 14], ⟨125, true, (208579/500000)⟩⟩, ⟨.polynomial 24, [4, 68, 14], ⟨259, true, (197139/500000)⟩⟩, ⟨.polynomial 47, [9, 33, 52], ⟨126, true, (4359/12500)⟩⟩, ⟨.polynomial 26, [19, 64, 56], ⟨349, true, (2617/8000)⟩⟩, ⟨.polynomial 28, [64, 60, 19], ⟨145, true, (325817/1000000)⟩⟩, ⟨.polynomial 29, [61, 58, 14], ⟨149, true, (337233/1000000)⟩⟩, ⟨.polynomial 48, [60, 59, 14], ⟨479, true, (59563/200000)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (59563/200000)⟩, ⟨149, true, (337233/1000000)⟩, ⟨145, true, (325817/1000000)⟩, ⟨349, true, (2617/8000)⟩, ⟨126, true, (4359/12500)⟩, ⟨259, true, (197139/500000)⟩, ⟨125, true, (208579/500000)⟩, ⟨235, true, (412033/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [8], ⟨13, true, (366479/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (674183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 23, 37, 81, 35, 77, 6], ⟨267, true, (138759/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [48, 60, 39, 38, 83, 76, 26], ⟨347, true, (227931/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [48, 19, 22, 40, 87, 28, 33], ⟨247, true, (18611/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [58, 75, 80, 17, 11, 76], ⟨156, true, (141127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [58, 73, 81, 30, 40, 19, 85], ⟨67, true, (54941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [58, 7, 81, 2, 58], ⟨247, false, (30283/62500)⟩⟩]
def state17 : List Endpoint := [⟨247, false, (30283/62500)⟩, ⟨67, true, (54941/500000)⟩, ⟨156, true, (141127/1000000)⟩, ⟨247, true, (18611/62500)⟩, ⟨347, true, (227931/1000000)⟩, ⟨267, true, (138759/1000000)⟩, ⟨134, false, (674183/1000000)⟩, ⟨13, true, (366479/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [40, 23, 82, 5, 89, 34, 86], ⟨17, true, (134947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 71, 78, 5, 93, 92, 90], ⟨27, true, (102807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 72, 79, 6, 56, 58], ⟨457, false, (444821/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [42, 68, 28, 80, 82, 5], ⟨157, true, (141309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 71, 73, 79, 95, 94, 2], ⟨26, true, (131837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [60, 29, 73, 76, 22, 43], ⟨46, true, (208887/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [61, 30, 74, 77, 65, 33], ⟨269, false, (266029/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [62, 31, 75, 78, 88, 18], ⟨346, true, (141133/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (141133/1000000)⟩, ⟨269, false, (266029/500000)⟩, ⟨46, true, (208887/1000000)⟩, ⟨26, true, (131837/1000000)⟩, ⟨157, true, (141309/1000000)⟩, ⟨457, false, (444821/1000000)⟩, ⟨27, true, (102807/1000000)⟩, ⟨17, true, (134947/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨346, true, (141133/1000000)⟩, ⟨269, false, (266029/500000)⟩, ⟨46, true, (208887/1000000)⟩, ⟨26, true, (131837/1000000)⟩, ⟨157, true, (141309/1000000)⟩, ⟨27, true, (102807/1000000)⟩, ⟨17, true, (134947/1000000)⟩, ⟨247, false, (30283/62500)⟩, ⟨67, true, (54941/500000)⟩, ⟨247, true, (18611/62500)⟩, ⟨267, true, (138759/1000000)⟩, ⟨134, false, (674183/1000000)⟩, ⟨13, true, (366479/1000000)⟩, ⟨479, true, (59563/200000)⟩, ⟨149, true, (337233/1000000)⟩, ⟨259, true, (197139/500000)⟩, ⟨235, true, (412033/1000000)⟩, ⟨257, true, (78341/500000)⟩, ⟨56, true, (13543/125000)⟩, ⟨47, true, (208291/1000000)⟩, ⟨127, true, (119389/1000000)⟩, ⟨169, true, (151233/1000000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 21, 23, 26, 27, 29, 30, 32, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [25, 21, 38, 41, 11, 27], ⟨136, false, (273723/500000)⟩⟩, ⟨.polynomial 32, [9, 40], ⟨49, true, (177433/250000)⟩⟩, ⟨.polynomial 33, [12, 41], ⟨249, true, (738609/1000000)⟩⟩, ⟨.polynomial 50, [5, 21, 48], ⟨45, true, (410231/1000000)⟩⟩, ⟨.polynomial 34, [23, 10, 44], ⟨14, true, (218119/500000)⟩⟩, ⟨.polynomial 35, [11, 13, 40], ⟨16, true, (337829/1000000)⟩⟩, ⟨.polynomial 52, [15, 26, 46], ⟨124, true, (102033/200000)⟩⟩, ⟨.polynomial 36, [24, 27, 11], ⟨125, true, (20869/50000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (20869/50000)⟩, ⟨124, true, (102033/200000)⟩, ⟨16, true, (337829/1000000)⟩, ⟨14, true, (218119/500000)⟩, ⟨45, true, (410231/1000000)⟩, ⟨249, true, (738609/1000000)⟩, ⟨49, true, (177433/250000)⟩, ⟨136, false, (273723/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [8, 54, 46], ⟨349, true, (327133/1000000)⟩⟩, ⟨.polynomial 2, [69, 64, 67, 7, 43], ⟨29, true, (108929/1000000)⟩⟩, ⟨.polynomial 4, [3, 48, 7, 51, 35], ⟨246, true, (45711/200000)⟩⟩, ⟨.polynomial 5, [62, 49, 2, 52, 36], ⟨346, true, (70567/500000)⟩⟩, ⟨.polynomial 7, [4, 60, 65, 61, 43], ⟨156, true, (28231/200000)⟩⟩, ⟨.polynomial 8, [62, 48, 60, 0, 12], ⟨157, true, (227/1600)⟩⟩, ⟨.polynomial 9, [31, 27, 66, 58, 21], ⟨579, true, (29971/200000)⟩⟩, ⟨.polynomial 10, [5, 29, 70, 12, 48], ⟨129, true, (126121/1000000)⟩⟩]
def state20 : List Endpoint := [⟨129, true, (126121/1000000)⟩, ⟨579, true, (29971/200000)⟩, ⟨157, true, (227/1600)⟩, ⟨156, true, (28231/200000)⟩, ⟨346, true, (70567/500000)⟩, ⟨246, true, (45711/200000)⟩, ⟨29, true, (108929/1000000)⟩, ⟨349, true, (327133/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [6, 29, 14, 68, 45], ⟨79, true, (22493/200000)⟩⟩, ⟨.polynomial 12, [58, 32, 55, 9, 31, 70, 47], ⟨169, true, (155109/1000000)⟩⟩, ⟨.polynomial 41, [57, 33, 31, 71, 56, 35, 48], ⟨679, true, (114591/1000000)⟩⟩, ⟨.polynomial 42, [14, 71, 33, 24, 74, 28, 52], ⟨127, true, (6157/50000)⟩⟩, ⟨.polynomial 51, [16, 67, 64, 32, 76, 71, 48], ⟨47, true, (42407/200000)⟩⟩, ⟨.polynomial 14, [37, 62, 69, 14, 74, 72, 47], ⟨236, true, (45703/200000)⟩⟩, ⟨.polynomial 16, [81, 60, 75, 20, 25, 64, 51], ⟨56, true, (54287/500000)⟩⟩, ⟨.polynomial 17, [82, 36, 79, 20, 28, 65, 56], ⟨257, true, (78937/500000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (78937/500000)⟩, ⟨56, true, (54287/500000)⟩, ⟨236, true, (45703/200000)⟩, ⟨47, true, (42407/200000)⟩, ⟨127, true, (6157/50000)⟩, ⟨679, true, (114591/1000000)⟩, ⟨169, true, (155109/1000000)⟩, ⟨79, true, (22493/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [81, 59, 75, 32, 36, 63, 58], ⟨367, true, (147837/1000000)⟩⟩, ⟨.polynomial 44, [4, 31, 65], ⟨14, true, (219991/500000)⟩⟩, ⟨.polynomial 45, [82, 32, 12], ⟨15, true, (184911/500000)⟩⟩, ⟨.polynomial 21, [5, 80, 75], ⟨235, true, (82903/200000)⟩⟩, ⟨.polynomial 46, [4, 8, 14], ⟨125, true, (422889/1000000)⟩⟩, ⟨.polynomial 24, [5, 81, 14], ⟨259, true, (400729/1000000)⟩⟩, ⟨.polynomial 47, [10, 40, 65], ⟨126, true, (354899/1000000)⟩⟩, ⟨.polynomial 25, [41, 83, 12], ⟨269, true, (6927/20000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (6927/20000)⟩, ⟨126, true, (354899/1000000)⟩, ⟨259, true, (400729/1000000)⟩, ⟨125, true, (422889/1000000)⟩, ⟨235, true, (82903/200000)⟩, ⟨15, true, (184911/500000)⟩, ⟨14, true, (219991/500000)⟩, ⟨367, true, (147837/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [20, 78, 70], ⟨349, true, (163567/500000)⟩⟩, ⟨.polynomial 28, [78, 74, 20], ⟨145, true, (65431/200000)⟩⟩, ⟨.polynomial 29, [75, 72, 16], ⟨149, true, (341109/1000000)⟩⟩, ⟨.polynomial 48, [74, 73, 16], ⟨479, true, (300591/1000000)⟩⟩, ⟨.polynomial 49, [9], ⟨13, true, (184911/500000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (134569/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 24, 44, 94, 41, 91, 7], ⟨267, true, (139719/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [62, 74, 47, 45, 96, 90, 27], ⟨347, true, (45823/200000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (45823/200000)⟩, ⟨267, true, (139719/1000000)⟩, ⟨134, false, (134569/200000)⟩, ⟨13, true, (184911/500000)⟩, ⟨479, true, (300591/1000000)⟩, ⟨149, true, (341109/1000000)⟩, ⟨145, true, (65431/200000)⟩, ⟨349, true, (163567/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨347, true, (45823/200000)⟩, ⟨267, true, (139719/1000000)⟩, ⟨134, false, (134569/200000)⟩, ⟨13, true, (184911/500000)⟩, ⟨479, true, (300591/1000000)⟩, ⟨149, true, (341109/1000000)⟩, ⟨349, true, (163567/500000)⟩, ⟨269, true, (6927/20000)⟩, ⟨259, true, (400729/1000000)⟩, ⟨125, true, (422889/1000000)⟩, ⟨235, true, (82903/200000)⟩, ⟨14, true, (219991/500000)⟩, ⟨367, true, (147837/1000000)⟩, ⟨257, true, (78937/500000)⟩, ⟨56, true, (54287/500000)⟩, ⟨236, true, (45703/200000)⟩, ⟨47, true, (42407/200000)⟩, ⟨127, true, (6157/50000)⟩, ⟨679, true, (114591/1000000)⟩, ⟨169, true, (155109/1000000)⟩, ⟨79, true, (22493/200000)⟩, ⟨129, true, (126121/1000000)⟩, ⟨246, true, (45711/200000)⟩, ⟨29, true, (108929/1000000)⟩, ⟨16, true, (337829/1000000)⟩, ⟨249, true, (738609/1000000)⟩, ⟨49, true, (177433/250000)⟩, ⟨136, false, (273723/500000)⟩, ⟨269, false, (266029/500000)⟩, ⟨27, true, (102807/1000000)⟩, ⟨67, true, (54941/500000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 34, 37, 38, 39, 41, 45, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [31, 18, 20, 30, 68, 22, 25], ⟨247, true, (301313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 57, 62, 16, 10, 58], ⟨156, true, (28371/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 56, 63, 24, 31, 18, 66], ⟨67, true, (55197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [41, 50, 10, 25, 71, 45], ⟨46, false, (398913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [42, 8, 64, 3, 27, 30], ⟨79, true, (11281/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [43, 9, 65, 4, 43], ⟨247, false, (60219/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [34, 24, 66, 7, 72, 30, 69], ⟨17, true, (67897/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 56, 62, 7, 76, 75, 73], ⟨27, true, (102827/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (102827/1000000)⟩, ⟨17, true, (67897/500000)⟩, ⟨247, false, (60219/125000)⟩, ⟨79, true, (11281/100000)⟩, ⟨46, false, (398913/1000000)⟩, ⟨67, true, (55197/500000)⟩, ⟨156, true, (28371/200000)⟩, ⟨247, true, (301313/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 57, 63, 8, 41, 43], ⟨457, false, (2223/5000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [36, 53, 21, 64, 66, 7], ⟨157, true, (70997/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 56, 58, 64, 78, 77, 2], ⟨26, true, (131863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [45, 30, 58, 61, 22, 37], ⟨46, true, (8417/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [46, 31, 59, 62, 50, 33], ⟨269, false, (265921/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [47, 32, 60, 63, 72, 19], ⟨346, true, (28227/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [48, 33, 61, 64, 16, 50], ⟨136, false, (546597/1000000)⟩⟩, ⟨.polynomial 32, [12, 63], ⟨49, true, (177561/250000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (177561/250000)⟩, ⟨136, false, (546597/1000000)⟩, ⟨346, true, (28227/200000)⟩, ⟨269, false, (265921/500000)⟩, ⟨46, true, (8417/40000)⟩, ⟨26, true, (131863/1000000)⟩, ⟨157, true, (70997/500000)⟩, ⟨457, false, (2223/5000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [17, 64], ⟨249, true, (739569/1000000)⟩⟩, ⟨.polynomial 50, [5, 31, 71], ⟨45, true, (411999/1000000)⟩⟩, ⟨.polynomial 34, [34, 11, 67], ⟨14, true, (440829/1000000)⟩⟩, ⟨.polynomial 35, [12, 16, 63], ⟨16, true, (84797/250000)⟩⟩, ⟨.polynomial 54, [17, 15, 38], ⟨69, true, (67559/200000)⟩⟩, ⟨.polynomial 52, [20, 38, 70], ⟨124, true, (517453/1000000)⟩⟩, ⟨.polynomial 36, [35, 39, 12], ⟨125, true, (13219/31250)⟩⟩, ⟨.polynomial 2, [91, 86, 89, 7, 66], ⟨29, true, (108993/1000000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (108993/1000000)⟩, ⟨125, true, (13219/31250)⟩, ⟨124, true, (517453/1000000)⟩, ⟨69, true, (67559/200000)⟩, ⟨16, true, (84797/250000)⟩, ⟨14, true, (440829/1000000)⟩, ⟨45, true, (411999/1000000)⟩, ⟨249, true, (739569/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [2, 71, 7, 74, 58], ⟨246, true, (46013/200000)⟩⟩, ⟨.polynomial 7, [2, 81, 86, 82, 65], ⟨156, true, (14187/100000)⟩⟩, ⟨.polynomial 8, [83, 70, 81, 0, 11], ⟨157, true, (142217/1000000)⟩⟩, ⟨.polynomial 55, [7, 74, 6, 77, 23], ⟨169, true, (157827/1000000)⟩⟩, ⟨.polynomial 9, [41, 32, 88, 81, 22], ⟨579, true, (30473/200000)⟩⟩, ⟨.polynomial 10, [5, 34, 92, 12, 71], ⟨129, true, (126759/1000000)⟩⟩, ⟨.polynomial 11, [6, 34, 14, 90, 68], ⟨79, true, (112887/1000000)⟩⟩, ⟨.polynomial 41, [79, 39, 35, 92, 78, 44, 70], ⟨679, true, (57999/500000)⟩⟩]
def state27 : List Endpoint := [⟨679, true, (57999/500000)⟩, ⟨79, true, (112887/1000000)⟩, ⟨129, true, (126759/1000000)⟩, ⟨579, true, (30473/200000)⟩, ⟨169, true, (157827/1000000)⟩, ⟨157, true, (142217/1000000)⟩, ⟨156, true, (14187/100000)⟩, ⟨246, true, (46013/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨679, true, (57999/500000)⟩, ⟨79, true, (112887/1000000)⟩, ⟨129, true, (126759/1000000)⟩, ⟨579, true, (30473/200000)⟩, ⟨169, true, (157827/1000000)⟩, ⟨157, true, (142217/1000000)⟩, ⟨156, true, (14187/100000)⟩, ⟨246, true, (46013/200000)⟩, ⟨29, true, (108993/1000000)⟩, ⟨124, true, (517453/1000000)⟩, ⟨16, true, (84797/250000)⟩, ⟨14, true, (440829/1000000)⟩, ⟨45, true, (411999/1000000)⟩, ⟨249, true, (739569/1000000)⟩, ⟨49, true, (177561/250000)⟩, ⟨136, false, (546597/1000000)⟩, ⟨346, true, (28227/200000)⟩, ⟨269, false, (265921/500000)⟩, ⟨26, true, (131863/1000000)⟩, ⟨27, true, (102827/1000000)⟩, ⟨17, true, (67897/500000)⟩, ⟨67, true, (55197/500000)⟩, ⟨247, true, (301313/1000000)⟩, ⟨267, true, (139719/1000000)⟩, ⟨13, true, (184911/500000)⟩, ⟨479, true, (300591/1000000)⟩, ⟨149, true, (341109/1000000)⟩, ⟨235, true, (82903/200000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 29, 31, 33, 35, 36, 37, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [11, 57, 26, 19, 60, 22, 39], ⟨127, true, (124529/1000000)⟩⟩, ⟨.polynomial 51, [13, 53, 51, 25, 62, 57, 35], ⟨47, true, (42663/200000)⟩⟩, ⟨.polynomial 14, [29, 49, 55, 11, 60, 58, 34], ⟨236, true, (230149/1000000)⟩⟩, ⟨.polynomial 16, [67, 47, 61, 17, 21, 51, 38], ⟨56, true, (108631/1000000)⟩⟩, ⟨.polynomial 17, [68, 29, 65, 17, 23, 52, 43], ⟨257, true, (79291/500000)⟩⟩, ⟨.polynomial 53, [67, 46, 61, 26, 29, 50, 45], ⟨367, true, (148559/1000000)⟩⟩, ⟨.polynomial 44, [4, 26, 52], ⟨14, true, (442109/1000000)⟩⟩, ⟨.polynomial 45, [68, 27, 12], ⟨15, true, (371011/1000000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (371011/1000000)⟩, ⟨14, true, (442109/1000000)⟩, ⟨367, true, (148559/1000000)⟩, ⟨257, true, (79291/500000)⟩, ⟨56, true, (108631/1000000)⟩, ⟨236, true, (230149/1000000)⟩, ⟨47, true, (42663/200000)⟩, ⟨127, true, (124529/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [5, 66, 61], ⟨235, true, (416149/1000000)⟩⟩, ⟨.polynomial 46, [4, 8, 14], ⟨125, true, (26583/62500)⟩⟩, ⟨.polynomial 24, [5, 67, 13], ⟨259, true, (403947/1000000)⟩⟩, ⟨.polynomial 47, [10, 34, 52], ⟨126, true, (5582/15625)⟩⟩, ⟨.polynomial 25, [35, 69, 12], ⟨269, true, (348717/1000000)⟩⟩, ⟨.polynomial 28, [64, 60, 19], ⟨145, true, (32787/100000)⟩⟩, ⟨.polynomial 29, [61, 58, 18], ⟨149, true, (343827/1000000)⟩⟩, ⟨.polynomial 48, [60, 59, 15], ⟨479, true, (150999/500000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (150999/500000)⟩, ⟨149, true, (343827/1000000)⟩, ⟨145, true, (32787/100000)⟩, ⟨269, true, (348717/1000000)⟩, ⟨126, true, (5582/15625)⟩, ⟨259, true, (403947/1000000)⟩, ⟨125, true, (26583/62500)⟩, ⟨235, true, (416149/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 49, [8], ⟨13, true, (371011/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (67213/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 23, 38, 79, 36, 76, 6], ⟨267, true, (140087/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [48, 60, 40, 39, 81, 75, 35], ⟨347, true, (229403/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [48, 20, 21, 41, 85, 27, 33], ⟨247, true, (302479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [58, 74, 79, 18, 11, 75], ⟨156, true, (28433/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [58, 73, 80, 29, 41, 20, 83], ⟨67, true, (11057/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [58, 67, 10, 30, 88, 62], ⟨46, false, (396653/1000000)⟩⟩]
def state30 : List Endpoint := [⟨46, false, (396653/1000000)⟩, ⟨67, true, (11057/100000)⟩, ⟨156, true, (28433/200000)⟩, ⟨247, true, (302479/1000000)⟩, ⟨347, true, (229403/1000000)⟩, ⟨267, true, (140087/1000000)⟩, ⟨134, false, (67213/100000)⟩, ⟨13, true, (371011/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [59, 8, 81, 3, 32, 38], ⟨79, true, (56531/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [60, 9, 82, 4, 60], ⟨247, false, (96069/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [43, 26, 83, 7, 89, 36, 86], ⟨17, true, (136049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 73, 79, 7, 93, 92, 90], ⟨27, true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 74, 80, 8, 58, 60], ⟨457, false, (222241/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [44, 70, 23, 81, 83, 7], ⟨157, true, (35567/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 73, 75, 81, 95, 94, 2], ⟨26, true, (32969/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [62, 35, 75, 78, 24, 45], ⟨46, true, (52727/250000)⟩⟩]
def state31 : List Endpoint := [⟨46, true, (52727/250000)⟩, ⟨26, true, (32969/250000)⟩, ⟨157, true, (35567/250000)⟩, ⟨457, false, (222241/500000)⟩, ⟨27, true, (102837/1000000)⟩, ⟨17, true, (136049/1000000)⟩, ⟨247, false, (96069/200000)⟩, ⟨79, true, (56531/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨46, true, (52727/250000)⟩, ⟨26, true, (32969/250000)⟩, ⟨157, true, (35567/250000)⟩, ⟨27, true, (102837/1000000)⟩, ⟨17, true, (136049/1000000)⟩, ⟨247, false, (96069/200000)⟩, ⟨79, true, (56531/500000)⟩, ⟨46, false, (396653/1000000)⟩, ⟨67, true, (11057/100000)⟩, ⟨247, true, (302479/1000000)⟩, ⟨267, true, (140087/1000000)⟩, ⟨134, false, (67213/100000)⟩, ⟨13, true, (371011/1000000)⟩, ⟨479, true, (150999/500000)⟩, ⟨149, true, (343827/1000000)⟩, ⟨259, true, (403947/1000000)⟩, ⟨235, true, (416149/1000000)⟩, ⟨257, true, (79291/500000)⟩, ⟨56, true, (108631/1000000)⟩, ⟨47, true, (42663/200000)⟩, ⟨127, true, (124529/1000000)⟩, ⟨679, true, (57999/500000)⟩, ⟨129, true, (126759/1000000)⟩, ⟨169, true, (157827/1000000)⟩, ⟨346, true, (28227/200000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 21, 23, 27, 28, 30, 31, 32, 34, 36, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [28, 23, 41, 44, 32, 22], ⟨269, false, (265863/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [29, 24, 42, 45, 12, 31], ⟨136, false, (17067/31250)⟩⟩, ⟨.polynomial 32, [10, 44], ⟨49, true, (35521/50000)⟩⟩, ⟨.polynomial 33, [13, 45], ⟨249, true, (739937/1000000)⟩⟩, ⟨.polynomial 50, [4, 22, 52], ⟨45, true, (412539/1000000)⟩⟩, ⟨.polynomial 34, [24, 9, 48], ⟨14, true, (110591/250000)⟩⟩, ⟨.polynomial 35, [10, 14, 44], ⟨16, true, (339619/1000000)⟩⟩, ⟨.polynomial 54, [15, 13, 28], ⟨69, true, (33963/100000)⟩⟩]
def state32 : List Endpoint := [⟨69, true, (33963/100000)⟩, ⟨16, true, (339619/1000000)⟩, ⟨14, true, (110591/250000)⟩, ⟨45, true, (412539/1000000)⟩, ⟨249, true, (739937/1000000)⟩, ⟨49, true, (35521/50000)⟩, ⟨136, false, (17067/31250)⟩, ⟨269, false, (265863/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [17, 28, 51], ⟨124, true, (65001/125000)⟩⟩, ⟨.polynomial 36, [26, 29, 11], ⟨125, true, (425379/1000000)⟩⟩, ⟨.polynomial 2, [72, 67, 70, 7, 47], ⟨29, true, (21803/200000)⟩⟩, ⟨.polynomial 4, [2, 52, 7, 55, 39], ⟨246, true, (1153/5000)⟩⟩, ⟨.polynomial 7, [2, 62, 67, 63, 46], ⟨156, true, (142171/1000000)⟩⟩, ⟨.polynomial 8, [64, 51, 62, 0, 11], ⟨157, true, (142387/1000000)⟩⟩, ⟨.polynomial 55, [7, 55, 6, 58, 21], ⟨169, true, (159257/1000000)⟩⟩, ⟨.polynomial 9, [32, 28, 69, 62, 20], ⟨579, true, (153719/1000000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (153719/1000000)⟩, ⟨169, true, (159257/1000000)⟩, ⟨157, true, (142387/1000000)⟩, ⟨156, true, (142171/1000000)⟩, ⟨246, true, (1153/5000)⟩, ⟨29, true, (21803/200000)⟩, ⟨125, true, (425379/1000000)⟩, ⟨124, true, (65001/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [5, 30, 73, 12, 52], ⟨129, true, (127163/1000000)⟩⟩, ⟨.polynomial 11, [6, 30, 14, 71, 49], ⟨79, true, (1767/15625)⟩⟩, ⟨.polynomial 41, [60, 33, 31, 73, 59, 35, 51], ⟨679, true, (58359/500000)⟩⟩, ⟨.polynomial 42, [13, 73, 33, 22, 76, 28, 55], ⟨127, true, (7823/62500)⟩⟩, ⟨.polynomial 51, [15, 69, 67, 32, 78, 73, 51], ⟨47, true, (213761/1000000)⟩⟩, ⟨.polynomial 14, [37, 65, 71, 12, 76, 74, 50], ⟨236, true, (4617/20000)⟩⟩, ⟨.polynomial 16, [83, 63, 77, 19, 23, 67, 54], ⟨56, true, (108651/1000000)⟩⟩, ⟨.polynomial 17, [84, 36, 81, 19, 26, 68, 59], ⟨257, true, (9933/62500)⟩⟩]
def state34 : List Endpoint := [⟨257, true, (9933/62500)⟩, ⟨56, true, (108651/1000000)⟩, ⟨236, true, (4617/20000)⟩, ⟨47, true, (213761/1000000)⟩, ⟨127, true, (7823/62500)⟩, ⟨679, true, (58359/500000)⟩, ⟨79, true, (1767/15625)⟩, ⟨129, true, (127163/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 53, [83, 62, 77, 32, 36, 66, 61], ⟨367, true, (37203/250000)⟩⟩, ⟨.polynomial 44, [4, 29, 68], ⟨14, true, (44281/100000)⟩⟩, ⟨.polynomial 45, [84, 30, 12], ⟨15, true, (92859/250000)⟩⟩, ⟨.polynomial 21, [5, 82, 77], ⟨235, true, (8337/20000)⟩⟩, ⟨.polynomial 46, [4, 8, 14], ⟨125, true, (426483/1000000)⟩⟩, ⟨.polynomial 24, [5, 83, 13], ⟨259, true, (405647/1000000)⟩⟩, ⟨.polynomial 47, [10, 40, 68], ⟨126, true, (71651/200000)⟩⟩, ⟨.polynomial 25, [41, 85, 12], ⟨269, true, (69961/200000)⟩⟩]
def state35 : List Endpoint := [⟨269, true, (69961/200000)⟩, ⟨126, true, (71651/200000)⟩, ⟨259, true, (405647/1000000)⟩, ⟨125, true, (426483/1000000)⟩, ⟨235, true, (8337/20000)⟩, ⟨15, true, (92859/250000)⟩, ⟨14, true, (44281/100000)⟩, ⟨367, true, (37203/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [80, 76, 19], ⟨145, true, (328171/1000000)⟩⟩, ⟨.polynomial 29, [77, 74, 18], ⟨149, true, (345257/1000000)⟩⟩, ⟨.polynomial 48, [76, 75, 15], ⟨479, true, (151359/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨13, true, (92859/250000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (671829/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 23, 41, 95, 38, 92, 6], ⟨267, true, (140247/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [64, 76, 46, 42, 97, 91, 62], ⟨347, true, (229501/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [64, 20, 21, 47, 101, 27, 35], ⟨247, true, (302899/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (302899/1000000)⟩, ⟨347, true, (229501/1000000)⟩, ⟨267, true, (140247/1000000)⟩, ⟨134, false, (671829/1000000)⟩, ⟨13, true, (92859/250000)⟩, ⟨479, true, (151359/500000)⟩, ⟨149, true, (345257/1000000)⟩, ⟨145, true, (328171/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨247, true, (302899/1000000)⟩, ⟨347, true, (229501/1000000)⟩, ⟨267, true, (140247/1000000)⟩, ⟨134, false, (671829/1000000)⟩, ⟨13, true, (92859/250000)⟩, ⟨479, true, (151359/500000)⟩, ⟨149, true, (345257/1000000)⟩, ⟨269, true, (69961/200000)⟩, ⟨259, true, (405647/1000000)⟩, ⟨125, true, (426483/1000000)⟩, ⟨235, true, (8337/20000)⟩, ⟨14, true, (44281/100000)⟩, ⟨367, true, (37203/250000)⟩, ⟨257, true, (9933/62500)⟩, ⟨56, true, (108651/1000000)⟩, ⟨236, true, (4617/20000)⟩, ⟨47, true, (213761/1000000)⟩, ⟨127, true, (7823/62500)⟩, ⟨679, true, (58359/500000)⟩, ⟨129, true, (127163/1000000)⟩, ⟨169, true, (159257/1000000)⟩, ⟨246, true, (1153/5000)⟩, ⟨29, true, (21803/200000)⟩, ⟨16, true, (339619/1000000)⟩, ⟨49, true, (35521/50000)⟩, ⟨136, false, (17067/31250)⟩, ⟨269, false, (265863/500000)⟩, ⟨27, true, (102837/1000000)⟩, ⟨346, true, (28227/200000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 29, 33, 37, 38, 39, 43, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [38, 54, 59, 15, 9, 55], ⟨156, true, (142311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 53, 60, 22, 28, 17, 63], ⟨67, true, (110631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [38, 47, 9, 23, 68, 42], ⟨46, false, (197807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [39, 8, 61, 3, 25, 27], ⟨79, true, (56589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [40, 9, 62, 4, 40], ⟨247, false, (3837/8000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [31, 23, 63, 7, 69, 28, 66], ⟨17, true, (68067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 53, 59, 7, 73, 72, 70], ⟨27, true, (51421/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 54, 60, 8, 38, 40], ⟨457, false, (27777/62500)⟩⟩]
def state37 : List Endpoint := [⟨457, false, (27777/62500)⟩, ⟨27, true, (51421/500000)⟩, ⟨17, true, (68067/500000)⟩, ⟨247, false, (3837/8000)⟩, ⟨79, true, (56589/500000)⟩, ⟨46, false, (197807/500000)⟩, ⟨67, true, (110631/1000000)⟩, ⟨156, true, (142311/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [33, 50, 20, 61, 63, 7], ⟨157, true, (142411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 53, 55, 61, 75, 74, 2], ⟨26, true, (65941/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [42, 30, 55, 58, 21, 34], ⟨46, true, (52767/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [43, 31, 56, 59, 47, 30], ⟨269, false, (132913/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [44, 32, 57, 60, 15, 46], ⟨136, false, (545953/1000000)⟩⟩, ⟨.polynomial 32, [11, 59], ⟨49, true, (710481/1000000)⟩⟩, ⟨.polynomial 33, [16, 60], ⟨249, true, (740097/1000000)⟩⟩, ⟨.polynomial 50, [4, 29, 67], ⟨45, true, (412719/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (412719/1000000)⟩, ⟨249, true, (740097/1000000)⟩, ⟨49, true, (710481/1000000)⟩, ⟨136, false, (545953/1000000)⟩, ⟨269, false, (132913/250000)⟩, ⟨46, true, (52767/250000)⟩, ⟨26, true, (65941/500000)⟩, ⟨157, true, (142411/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 34, [32, 10, 63], ⟨14, true, (88579/200000)⟩⟩, ⟨.polynomial 35, [11, 15, 59], ⟨16, true, (67953/200000)⟩⟩, ⟨.polynomial 54, [16, 14, 36], ⟨69, true, (340527/1000000)⟩⟩, ⟨.polynomial 52, [19, 36, 66], ⟨124, true, (521067/1000000)⟩⟩, ⟨.polynomial 36, [33, 37, 11], ⟨125, true, (426507/1000000)⟩⟩, ⟨.polynomial 2, [87, 82, 85, 7, 62], ⟨29, true, (54511/500000)⟩⟩, ⟨.polynomial 4, [2, 67, 7, 70, 54], ⟨246, true, (230823/1000000)⟩⟩, ⟨.polynomial 7, [2, 77, 82, 78, 61], ⟨156, true, (71157/500000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (71157/500000)⟩, ⟨246, true, (230823/1000000)⟩, ⟨29, true, (54511/500000)⟩, ⟨125, true, (426507/1000000)⟩, ⟨124, true, (521067/1000000)⟩, ⟨69, true, (340527/1000000)⟩, ⟨16, true, (67953/200000)⟩, ⟨14, true, (88579/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [79, 66, 77, 0, 11], ⟨157, true, (142461/1000000)⟩⟩, ⟨.polynomial 55, [7, 70, 6, 73, 22], ⟨169, true, (159921/1000000)⟩⟩, ⟨.polynomial 9, [39, 31, 84, 77, 21], ⟨579, true, (77203/500000)⟩⟩, ⟨.polynomial 10, [5, 33, 88, 12, 67], ⟨129, true, (127371/1000000)⟩⟩, ⟨.polynomial 11, [6, 33, 14, 86, 64], ⟨79, true, (113187/1000000)⟩⟩, ⟨.polynomial 41, [75, 37, 34, 88, 74, 42, 66], ⟨679, true, (117091/1000000)⟩⟩, ⟨.polynomial 42, [13, 88, 36, 23, 91, 30, 70], ⟨127, true, (31363/250000)⟩⟩, ⟨.polynomial 51, [15, 84, 82, 35, 93, 88, 66], ⟨47, true, (213919/1000000)⟩⟩]
def state40 : List Endpoint := [⟨47, true, (213919/1000000)⟩, ⟨127, true, (31363/250000)⟩, ⟨679, true, (117091/1000000)⟩, ⟨79, true, (113187/1000000)⟩, ⟨129, true, (127371/1000000)⟩, ⟨579, true, (77203/500000)⟩, ⟨169, true, (159921/1000000)⟩, ⟨157, true, (142461/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨47, true, (213919/1000000)⟩, ⟨127, true, (31363/250000)⟩, ⟨679, true, (117091/1000000)⟩, ⟨79, true, (113187/1000000)⟩, ⟨129, true, (127371/1000000)⟩, ⟨579, true, (77203/500000)⟩, ⟨169, true, (159921/1000000)⟩, ⟨157, true, (142461/1000000)⟩, ⟨156, true, (71157/500000)⟩, ⟨246, true, (230823/1000000)⟩, ⟨29, true, (54511/500000)⟩, ⟨124, true, (521067/1000000)⟩, ⟨16, true, (67953/200000)⟩, ⟨249, true, (740097/1000000)⟩, ⟨49, true, (710481/1000000)⟩, ⟨136, false, (545953/1000000)⟩, ⟨269, false, (132913/250000)⟩, ⟨26, true, (65941/500000)⟩, ⟨27, true, (51421/500000)⟩, ⟨17, true, (68067/500000)⟩, ⟨67, true, (110631/1000000)⟩, ⟨267, true, (140247/1000000)⟩, ⟨13, true, (92859/250000)⟩, ⟨479, true, (151359/500000)⟩, ⟨235, true, (8337/20000)⟩, ⟨346, true, (28227/200000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 22, 25, 26, 30, 34, 36, 37, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 14, [24, 45, 51, 11, 56, 54, 30], ⟨236, true, (28893/125000)⟩⟩, ⟨.polynomial 16, [63, 43, 57, 15, 18, 47, 34], ⟨56, true, (54329/500000)⟩⟩, ⟨.polynomial 17, [64, 25, 61, 15, 20, 48, 39], ⟨257, true, (159101/1000000)⟩⟩, ⟨.polynomial 53, [63, 42, 57, 23, 25, 46, 41], ⟨367, true, (148901/1000000)⟩⟩, ⟨.polynomial 44, [4, 23, 48], ⟨14, true, (443053/1000000)⟩⟩, ⟨.polynomial 45, [64, 24, 12], ⟨15, true, (74319/200000)⟩⟩, ⟨.polynomial 21, [5, 62, 57], ⟨235, true, (52143/125000)⟩⟩, ⟨.polynomial 46, [4, 8, 14], ⟨125, true, (213507/500000)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (213507/500000)⟩, ⟨235, true, (52143/125000)⟩, ⟨15, true, (74319/200000)⟩, ⟨14, true, (443053/1000000)⟩, ⟨367, true, (148901/1000000)⟩, ⟨257, true, (159101/1000000)⟩, ⟨56, true, (54329/500000)⟩, ⟨236, true, (28893/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 24, [5, 63, 13], ⟨259, true, (406507/1000000)⟩⟩, ⟨.polynomial 47, [10, 30, 48], ⟨126, true, (358699/1000000)⟩⟩, ⟨.polynomial 25, [31, 65, 12], ⟨269, true, (175169/500000)⟩⟩, ⟨.polynomial 28, [60, 56, 19], ⟨145, true, (164157/500000)⟩⟩, ⟨.polynomial 29, [57, 54, 18], ⟨149, true, (345921/1000000)⟩⟩, ⟨.polynomial 48, [56, 55, 15], ⟨479, true, (303091/1000000)⟩⟩, ⟨.polynomial 49, [8], ⟨13, true, (74319/200000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (335843/500000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (335843/500000)⟩, ⟨13, true, (74319/200000)⟩, ⟨479, true, (303091/1000000)⟩, ⟨149, true, (345921/1000000)⟩, ⟨145, true, (164157/500000)⟩, ⟨269, true, (175169/500000)⟩, ⟨126, true, (358699/1000000)⟩, ⟨259, true, (406507/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 23, 35, 75, 33, 72, 6], ⟨267, true, (140317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [44, 56, 37, 36, 77, 71, 42], ⟨347, true, (45907/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [44, 20, 21, 38, 81, 27, 31], ⟨247, true, (37883/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [54, 70, 75, 18, 11, 71], ⟨156, true, (142379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [54, 69, 76, 29, 38, 20, 79], ⟨67, true, (110653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [54, 63, 10, 30, 84, 58], ⟨46, false, (79021/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [55, 8, 77, 3, 32, 36], ⟨79, true, (113233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [56, 9, 78, 4, 56], ⟨247, false, (119813/250000)⟩⟩]
def state43 : List Endpoint := [⟨247, false, (119813/250000)⟩, ⟨79, true, (113233/1000000)⟩, ⟨46, false, (79021/200000)⟩, ⟨67, true, (110653/1000000)⟩, ⟨156, true, (142379/1000000)⟩, ⟨247, true, (37883/125000)⟩, ⟨347, true, (45907/200000)⟩, ⟨267, true, (140317/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [40, 26, 79, 7, 85, 36, 82], ⟨17, true, (27233/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 69, 75, 7, 89, 88, 86], ⟨27, true, (25711/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 70, 76, 8, 54, 56], ⟨457, false, (55551/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [42, 66, 23, 77, 79, 7], ⟨157, true, (17809/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 69, 71, 77, 91, 90, 2], ⟨26, true, (26377/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [58, 35, 71, 74, 24, 43], ⟨46, true, (52781/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [59, 36, 72, 75, 63, 34], ⟨269, false, (265807/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [60, 37, 73, 76, 15, 62], ⟨136, false, (545863/1000000)⟩⟩]
def state44 : List Endpoint := [⟨136, false, (545863/1000000)⟩, ⟨269, false, (265807/500000)⟩, ⟨46, true, (52781/250000)⟩, ⟨26, true, (26377/200000)⟩, ⟨157, true, (17809/125000)⟩, ⟨457, false, (55551/125000)⟩, ⟨27, true, (25711/250000)⟩, ⟨17, true, (27233/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨136, false, (545863/1000000)⟩, ⟨269, false, (265807/500000)⟩, ⟨46, true, (52781/250000)⟩, ⟨26, true, (26377/200000)⟩, ⟨157, true, (17809/125000)⟩, ⟨27, true, (25711/250000)⟩, ⟨17, true, (27233/200000)⟩, ⟨247, false, (119813/250000)⟩, ⟨79, true, (113233/1000000)⟩, ⟨46, false, (79021/200000)⟩, ⟨67, true, (110653/1000000)⟩, ⟨247, true, (37883/125000)⟩, ⟨267, true, (140317/1000000)⟩, ⟨13, true, (74319/200000)⟩, ⟨479, true, (303091/1000000)⟩, ⟨149, true, (345921/1000000)⟩, ⟨259, true, (406507/1000000)⟩, ⟨235, true, (52143/125000)⟩, ⟨257, true, (159101/1000000)⟩, ⟨56, true, (54329/500000)⟩, ⟨47, true, (213919/1000000)⟩, ⟨127, true, (31363/250000)⟩, ⟨679, true, (117091/1000000)⟩, ⟨346, true, (28227/200000)⟩, ⟨69, false, (5129/10000)⟩, ⟨16, false, (540767/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 23, 25, 29, 30, 32, 33, 34, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [10, 41], ⟨49, true, (710503/1000000)⟩⟩, ⟨.polynomial 33, [13, 42], ⟨249, true, (740167/1000000)⟩⟩, ⟨.polynomial 50, [4, 21, 49], ⟨45, true, (206391/500000)⟩⟩, ⟨.polynomial 34, [23, 9, 45], ⟨14, true, (110771/250000)⟩⟩, ⟨.polynomial 35, [10, 14, 41], ⟨16, true, (169909/500000)⟩⟩, ⟨.polynomial 54, [15, 13, 27], ⟨69, true, (340977/1000000)⟩⟩, ⟨.polynomial 52, [17, 27, 48], ⟨124, true, (130379/250000)⟩⟩, ⟨.polynomial 36, [25, 28, 11], ⟨125, true, (17081/40000)⟩⟩]
def state45 : List Endpoint := [⟨125, true, (17081/40000)⟩, ⟨124, true, (130379/250000)⟩, ⟨69, true, (340977/1000000)⟩, ⟨16, true, (169909/500000)⟩, ⟨14, true, (110771/250000)⟩, ⟨45, true, (206391/500000)⟩, ⟨249, true, (740167/1000000)⟩, ⟨49, true, (710503/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 2, [69, 64, 67, 7, 44], ⟨29, true, (4361/40000)⟩⟩, ⟨.polynomial 4, [2, 49, 7, 52, 36], ⟨246, true, (115459/500000)⟩⟩, ⟨.polynomial 7, [2, 59, 64, 60, 43], ⟨156, true, (7119/50000)⟩⟩, ⟨.polynomial 8, [61, 48, 59, 0, 11], ⟨157, true, (4453/31250)⟩⟩, ⟨.polynomial 55, [7, 52, 6, 55, 21], ⟨169, true, (32049/200000)⟩⟩, ⟨.polynomial 9, [31, 27, 66, 59, 20], ⟨579, true, (3869/25000)⟩⟩, ⟨.polynomial 10, [5, 29, 70, 12, 49], ⟨129, true, (63733/500000)⟩⟩, ⟨.polynomial 11, [6, 29, 14, 68, 46], ⟨79, true, (113237/1000000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (113237/1000000)⟩, ⟨129, true, (63733/500000)⟩, ⟨579, true, (3869/25000)⟩, ⟨169, true, (32049/200000)⟩, ⟨157, true, (4453/31250)⟩, ⟨156, true, (7119/50000)⟩, ⟨246, true, (115459/500000)⟩, ⟨29, true, (4361/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 41, [57, 32, 30, 70, 56, 34, 48], ⟨679, true, (117281/1000000)⟩⟩, ⟨.polynomial 42, [13, 70, 32, 22, 73, 28, 52], ⟨127, true, (62787/500000)⟩⟩, ⟨.polynomial 51, [15, 66, 64, 31, 75, 70, 48], ⟨47, true, (106989/500000)⟩⟩, ⟨.polynomial 14, [36, 62, 68, 12, 73, 71, 47], ⟨236, true, (57817/250000)⟩⟩, ⟨.polynomial 16, [80, 60, 74, 19, 23, 64, 51], ⟨56, true, (108661/1000000)⟩⟩, ⟨.polynomial 17, [81, 35, 78, 19, 26, 65, 56], ⟨257, true, (15919/100000)⟩⟩, ⟨.polynomial 53, [80, 59, 74, 32, 35, 63, 58], ⟨367, true, (74467/500000)⟩⟩, ⟨.polynomial 44, [4, 29, 65], ⟨14, true, (443143/1000000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (443143/1000000)⟩, ⟨367, true, (74467/500000)⟩, ⟨257, true, (15919/100000)⟩, ⟨56, true, (108661/1000000)⟩, ⟨236, true, (57817/250000)⟩, ⟨47, true, (106989/500000)⟩, ⟨127, true, (62787/500000)⟩, ⟨679, true, (117281/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [81, 30, 12], ⟨15, true, (371661/1000000)⟩⟩, ⟨.polynomial 21, [5, 79, 74], ⟨235, true, (104317/250000)⟩⟩, ⟨.polynomial 46, [4, 8, 14], ⟨125, true, (21363/50000)⟩⟩, ⟨.polynomial 24, [5, 80, 13], ⟨259, true, (8139/20000)⟩⟩, ⟨.polynomial 47, [10, 40, 65], ⟨126, true, (358891/1000000)⟩⟩, ⟨.polynomial 25, [41, 82, 12], ⟨269, true, (175299/500000)⟩⟩, ⟨.polynomial 28, [77, 73, 19], ⟨145, true, (16419/50000)⟩⟩, ⟨.polynomial 29, [74, 71, 18], ⟨149, true, (69249/200000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (69249/200000)⟩, ⟨145, true, (16419/50000)⟩, ⟨269, true, (175299/500000)⟩, ⟨126, true, (358891/1000000)⟩, ⟨259, true, (8139/20000)⟩, ⟨125, true, (21363/50000)⟩, ⟨235, true, (104317/250000)⟩, ⟨15, true, (371661/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [73, 72, 15], ⟨479, true, (303281/1000000)⟩⟩, ⟨.polynomial 49, [8], ⟨13, true, (371661/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (33581/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 23, 41, 92, 38, 89, 6], ⟨267, true, (35087/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [61, 73, 46, 42, 94, 88, 59], ⟨347, true, (57387/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [61, 20, 21, 47, 98, 27, 35], ⟨247, true, (75783/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [71, 87, 92, 18, 11, 88], ⟨156, true, (14241/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [71, 86, 93, 29, 44, 20, 96], ⟨67, true, (55331/500000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (55331/500000)⟩, ⟨156, true, (14241/100000)⟩, ⟨247, true, (75783/250000)⟩, ⟨347, true, (57387/250000)⟩, ⟨267, true, (35087/250000)⟩, ⟨134, false, (33581/50000)⟩, ⟨13, true, (371661/1000000)⟩, ⟨479, true, (303281/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨67, true, (55331/500000)⟩, ⟨156, true, (14241/100000)⟩, ⟨247, true, (75783/250000)⟩, ⟨347, true, (57387/250000)⟩, ⟨267, true, (35087/250000)⟩, ⟨134, false, (33581/50000)⟩, ⟨13, true, (371661/1000000)⟩, ⟨479, true, (303281/1000000)⟩, ⟨149, true, (69249/200000)⟩, ⟨269, true, (175299/500000)⟩, ⟨259, true, (8139/20000)⟩, ⟨235, true, (104317/250000)⟩, ⟨14, true, (443143/1000000)⟩, ⟨367, true, (74467/500000)⟩, ⟨257, true, (15919/100000)⟩, ⟨56, true, (108661/1000000)⟩, ⟨47, true, (106989/500000)⟩, ⟨127, true, (62787/500000)⟩, ⟨679, true, (117281/1000000)⟩, ⟨129, true, (63733/500000)⟩, ⟨169, true, (32049/200000)⟩, ⟨246, true, (115459/500000)⟩, ⟨29, true, (4361/40000)⟩, ⟨16, true, (169909/500000)⟩, ⟨49, true, (710503/1000000)⟩, ⟨136, false, (545863/1000000)⟩, ⟨269, false, (265807/500000)⟩, ⟨69, false, (5129/10000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 18, 19, 21, 22, 23, 25, 27, 30, 31, 35, 39, 40, 41, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [33, 42, 9, 21, 63, 37], ⟨46, false, (394857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [34, 8, 56, 3, 23, 25], ⟨79, true, (5663/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [35, 9, 57, 4, 35], ⟨247, false, (239531/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [29, 21, 58, 7, 64, 26, 61], ⟨17, true, (68089/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 48, 54, 7, 68, 67, 65], ⟨27, true, (20569/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 49, 55, 8, 33, 35], ⟨457, false, (444397/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [31, 45, 19, 56, 58, 7], ⟨157, true, (142501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 48, 50, 56, 70, 69, 2], ⟨26, true, (65943/500000)⟩⟩]
def state50 : List Endpoint := [⟨26, true, (65943/500000)⟩, ⟨157, true, (142501/1000000)⟩, ⟨457, false, (444397/1000000)⟩, ⟨27, true, (20569/200000)⟩, ⟨17, true, (68089/500000)⟩, ⟨247, false, (239531/500000)⟩, ⟨79, true, (5663/50000)⟩, ⟨46, false, (394857/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [37, 28, 50, 53, 20, 32], ⟨46, true, (42229/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [38, 29, 51, 54, 42, 28], ⟨269, false, (132899/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [39, 30, 52, 55, 15, 41], ⟨136, false, (545821/1000000)⟩⟩, ⟨.polynomial 32, [11, 54], ⟨49, true, (44407/62500)⟩⟩, ⟨.polynomial 33, [16, 55], ⟨249, true, (370099/500000)⟩⟩, ⟨.polynomial 50, [4, 28, 62], ⟨45, true, (206403/500000)⟩⟩, ⟨.polynomial 34, [30, 10, 58], ⟨14, true, (110789/250000)⟩⟩, ⟨.polynomial 35, [11, 15, 54], ⟨16, true, (1062/3125)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (1062/3125)⟩, ⟨14, true, (110789/250000)⟩, ⟨45, true, (206403/500000)⟩, ⟨249, true, (370099/500000)⟩, ⟨49, true, (44407/62500)⟩, ⟨136, false, (545821/1000000)⟩, ⟨269, false, (132899/250000)⟩, ⟨46, true, (42229/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [16, 14, 34], ⟨69, true, (341203/1000000)⟩⟩, ⟨.polynomial 52, [19, 34, 61], ⟨124, true, (260853/500000)⟩⟩, ⟨.polynomial 36, [32, 35, 11], ⟨125, true, (85453/200000)⟩⟩, ⟨.polynomial 2, [82, 77, 80, 7, 57], ⟨29, true, (54513/500000)⟩⟩, ⟨.polynomial 4, [2, 62, 7, 65, 49], ⟨246, true, (115479/500000)⟩⟩, ⟨.polynomial 7, [2, 72, 77, 73, 56], ⟨156, true, (142411/1000000)⟩⟩, ⟨.polynomial 8, [74, 61, 72, 0, 11], ⟨157, true, (8907/62500)⟩⟩, ⟨.polynomial 55, [7, 65, 6, 68, 22], ⟨169, true, (40101/250000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (40101/250000)⟩, ⟨157, true, (8907/62500)⟩, ⟨156, true, (142411/1000000)⟩, ⟨246, true, (115479/500000)⟩, ⟨29, true, (54513/500000)⟩, ⟨125, true, (85453/200000)⟩, ⟨124, true, (260853/500000)⟩, ⟨69, true, (341203/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 9, [38, 31, 79, 72, 21], ⟨579, true, (7747/50000)⟩⟩, ⟨.polynomial 11, [5, 32, 13, 80, 58], ⟨79, true, (56631/500000)⟩⟩, ⟨.polynomial 41, [69, 36, 33, 82, 68, 40, 60], ⟨679, true, (58689/500000)⟩⟩, ⟨.polynomial 42, [12, 82, 35, 22, 85, 29, 64], ⟨127, true, (12563/100000)⟩⟩, ⟨.polynomial 51, [14, 78, 76, 34, 87, 82, 60], ⟨47, true, (107001/500000)⟩⟩, ⟨.polynomial 14, [40, 74, 80, 11, 85, 83, 59], ⟨236, true, (231321/1000000)⟩⟩, ⟨.polynomial 16, [92, 72, 86, 18, 22, 76, 63], ⟨56, true, (54331/500000)⟩⟩, ⟨.polynomial 17, [93, 38, 90, 18, 26, 77, 68], ⟨257, true, (31847/200000)⟩⟩]
def state53 : List Endpoint := [⟨257, true, (31847/200000)⟩, ⟨56, true, (54331/500000)⟩, ⟨236, true, (231321/1000000)⟩, ⟨47, true, (107001/500000)⟩, ⟨127, true, (12563/100000)⟩, ⟨679, true, (58689/500000)⟩, ⟨79, true, (56631/500000)⟩, ⟨579, true, (7747/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨257, true, (31847/200000)⟩, ⟨56, true, (54331/500000)⟩, ⟨236, true, (231321/1000000)⟩, ⟨47, true, (107001/500000)⟩, ⟨127, true, (12563/100000)⟩, ⟨679, true, (58689/500000)⟩, ⟨79, true, (56631/500000)⟩, ⟨579, true, (7747/50000)⟩, ⟨169, true, (40101/250000)⟩, ⟨157, true, (8907/62500)⟩, ⟨156, true, (142411/1000000)⟩, ⟨246, true, (115479/500000)⟩, ⟨29, true, (54513/500000)⟩, ⟨16, true, (1062/3125)⟩, ⟨249, true, (370099/500000)⟩, ⟨49, true, (44407/62500)⟩, ⟨269, false, (132899/250000)⟩, ⟨26, true, (65943/500000)⟩, ⟨27, true, (20569/200000)⟩, ⟨17, true, (68089/500000)⟩, ⟨67, true, (55331/500000)⟩, ⟨267, true, (35087/250000)⟩, ⟨69, false, (5129/10000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (508129614409/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨139, false, (16397502959/25000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨49, false, (208975180901/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 19, 20, 22, 24, 27, 28, 32, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [3, 19, 37], ⟨14, true, (22159/50000)⟩⟩, ⟨.polynomial 45, [52, 20, 10], ⟨15, true, (37169/100000)⟩⟩, ⟨.polynomial 21, [4, 50, 45], ⟨235, true, (417321/1000000)⟩⟩, ⟨.polynomial 46, [3, 7, 12], ⟨125, true, (427377/1000000)⟩⟩, ⟨.polynomial 24, [4, 51, 11], ⟨259, true, (16287/40000)⟩⟩, ⟨.polynomial 47, [9, 26, 38], ⟨126, true, (179489/500000)⟩⟩, ⟨.polynomial 25, [27, 53, 11], ⟨269, true, (175363/500000)⟩⟩, ⟨.polynomial 28, [48, 45, 17], ⟨145, true, (328411/1000000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (328411/1000000)⟩, ⟨269, true, (175363/500000)⟩, ⟨126, true, (179489/500000)⟩, ⟨259, true, (16287/40000)⟩, ⟨125, true, (427377/1000000)⟩, ⟨235, true, (417321/1000000)⟩, ⟨15, true, (37169/100000)⟩, ⟨14, true, (22159/50000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [44, 43, 13], ⟨479, true, (151689/500000)⟩⟩, ⟨.polynomial 49, [7], ⟨13, true, (37169/100000)⟩⟩, ⟨.polynomial 30, [2], ⟨134, false, (671589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 20, 30, 62, 28, 59, 5], ⟨267, true, (70181/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [34, 17, 18, 32, 66, 23, 26], ⟨247, true, (303161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [43, 56, 61, 15, 9, 57], ⟨156, true, (5697/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [43, 55, 62, 25, 32, 17, 65], ⟨67, true, (22133/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [43, 50, 8, 26, 69, 47], ⟨46, false, (78947/200000)⟩⟩]
def state55 : List Endpoint := [⟨46, false, (78947/200000)⟩, ⟨67, true, (22133/200000)⟩, ⟨156, true, (5697/40000)⟩, ⟨247, true, (303161/1000000)⟩, ⟨267, true, (70181/500000)⟩, ⟨134, false, (671589/1000000)⟩, ⟨13, true, (37169/100000)⟩, ⟨479, true, (151689/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [44, 7, 63, 3, 28, 31], ⟨79, true, (56637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [45, 8, 64, 4, 45], ⟨247, false, (95793/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [34, 23, 65, 6, 71, 31, 68], ⟨17, true, (136183/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [43, 27, 54, 57, 18, 34], ⟨46, true, (211153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [44, 28, 55, 58, 9, 46], ⟨136, false, (545801/1000000)⟩⟩, ⟨.polynomial 32, [6, 57], ⟨49, true, (142103/200000)⟩⟩, ⟨.polynomial 33, [10, 58], ⟨249, true, (185053/250000)⟩⟩, ⟨.polynomial 50, [3, 24, 64], ⟨45, true, (82563/200000)⟩⟩]
def state56 : List Endpoint := [⟨45, true, (82563/200000)⟩, ⟨249, true, (185053/250000)⟩, ⟨49, true, (142103/200000)⟩, ⟨136, false, (545801/1000000)⟩, ⟨46, true, (211153/1000000)⟩, ⟨17, true, (136183/1000000)⟩, ⟨247, false, (95793/200000)⟩, ⟨79, true, (56637/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨45, true, (82563/200000)⟩, ⟨249, true, (185053/250000)⟩, ⟨49, true, (142103/200000)⟩, ⟨136, false, (545801/1000000)⟩, ⟨17, true, (136183/1000000)⟩, ⟨247, false, (95793/200000)⟩, ⟨79, true, (56637/500000)⟩, ⟨46, false, (78947/200000)⟩, ⟨67, true, (22133/200000)⟩, ⟨156, true, (5697/40000)⟩, ⟨247, true, (303161/1000000)⟩, ⟨13, true, (37169/100000)⟩, ⟨479, true, (151689/500000)⟩, ⟨259, true, (16287/40000)⟩, ⟨235, true, (417321/1000000)⟩, ⟨257, true, (31847/200000)⟩, ⟨127, true, (12563/100000)⟩, ⟨679, true, (58689/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 19, 21, 24, 28, 29, 47, 49, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [4, 8, 22], ⟨16, true, (42481/125000)⟩⟩, ⟨.polynomial 54, [9, 7, 18], ⟨69, true, (341317/1000000)⟩⟩, ⟨.polynomial 52, [12, 18, 28], ⟨124, true, (521791/1000000)⟩⟩, ⟨.polynomial 56, [33, 30, 12], ⟨145, true, (13137/40000)⟩⟩, ⟨.polynomial 57, [45, 32, 4, 38, 22], ⟨48, true, (43017/200000)⟩⟩, ⟨.polynomial 58, [40, 33, 39, 1, 23], ⟨148, true, (117377/500000)⟩⟩, ⟨.polynomial 8, [39, 28, 37, 15, 9], ⟨157, true, (142519/1000000)⟩⟩, ⟨.polynomial 55, [6, 31, 5, 34, 14], ⟨169, true, (160483/1000000)⟩⟩]
def state57 : List Endpoint := [⟨169, true, (160483/1000000)⟩, ⟨157, true, (142519/1000000)⟩, ⟨148, true, (117377/500000)⟩, ⟨48, true, (43017/200000)⟩, ⟨145, true, (13137/40000)⟩, ⟨124, true, (521791/1000000)⟩, ⟨69, true, (341317/1000000)⟩, ⟨16, true, (42481/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 9, [23, 20, 44, 37, 13], ⟨579, true, (155033/1000000)⟩⟩, ⟨.polynomial 41, [34, 22, 21, 46, 33, 24, 30], ⟨679, true, (29357/250000)⟩⟩, ⟨.polynomial 51, [10, 41, 39, 21, 50, 45, 30], ⟨47, true, (53503/250000)⟩⟩, ⟨.polynomial 14, [25, 38, 43, 8, 48, 46, 30], ⟨236, true, (14459/62500)⟩⟩, ⟨.polynomial 44, [1, 16, 38], ⟨14, true, (88639/200000)⟩⟩, ⟨.polynomial 45, [53, 17, 6], ⟨15, true, (185851/500000)⟩⟩, ⟨.polynomial 20, [54, 20, 5], ⟨59, true, (361307/1000000)⟩⟩, ⟨.polynomial 21, [3, 52, 47], ⟨235, true, (6521/15625)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (6521/15625)⟩, ⟨59, true, (361307/1000000)⟩, ⟨15, true, (185851/500000)⟩, ⟨14, true, (88639/200000)⟩, ⟨236, true, (14459/62500)⟩, ⟨47, true, (53503/250000)⟩, ⟨679, true, (29357/250000)⟩, ⟨579, true, (155033/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨235, true, (6521/15625)⟩, ⟨59, true, (361307/1000000)⟩, ⟨15, true, (185851/500000)⟩, ⟨14, true, (88639/200000)⟩, ⟨679, true, (29357/250000)⟩, ⟨169, true, (160483/1000000)⟩, ⟨148, true, (117377/500000)⟩, ⟨48, true, (43017/200000)⟩, ⟨145, true, (13137/40000)⟩, ⟨16, true, (42481/125000)⟩, ⟨249, true, (185053/250000)⟩, ⟨49, true, (142103/200000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 6, 8, 10, 11, 12, 15, 17, 18, 38, 39, 40, 41, 43, 45, 48, 49, 50, 52, 54, 55, 56, 58, 59] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 29, [16, 14, 5], ⟨149, true, (346483/1000000)⟩⟩, ⟨.polynomial 48, [16, 15, 5], ⟨479, true, (75857/250000)⟩⟩, ⟨.polynomial 49, [4], ⟨13, true, (185851/500000)⟩⟩, ⟨.polynomial 30, [11], ⟨134, false, (26863/40000)⟩⟩]
def state59 : List Endpoint := [⟨134, false, (26863/40000)⟩, ⟨13, true, (185851/500000)⟩, ⟨479, true, (75857/250000)⟩, ⟨149, true, (346483/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-185851/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-43017/200000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-142103/200000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-88639/200000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-361307/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-6521/15625),[])]
def factor10 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-185053/250000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((26863/40000),[])]
def factor13 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-117377/500000),[])]
def factor15 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((26863/40000),[])]
def factor16 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-346483/1000000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-42481/125000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((721/1000),[]), (1,[3, 8])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-75857/250000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (4,9,1,7) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[3, 8]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (185851/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((185851/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (43017/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((43017/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (142103/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((142103/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (88639/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((88639/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (361307/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((361307/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨235, true, (6521/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((6521/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (185053/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((185053/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (26863/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((26863/40000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (117377/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((117377/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (13137/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((13137/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (346483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((346483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (42481/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((42481/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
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
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (75857/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((75857/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,9,1,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((65087/500000),(267827/1000000)), ((3369/25000),(431271/1000000)), ((289743/500000),(424021/500000)), ((214969/500000),(371091/500000)), ((289743/500000),(424021/500000)), ((579039/1000000),(12817/15625)), ((492419/1000000),(188897/250000)), ((280931/500000),(808237/1000000)), ((227047/1000000),(382881/1000000)), ((118113/250000),(628969/1000000)), ((97093/125000),1), ((65087/500000),(20841/40000)), ((3369/25000),(106697/250000)), ((110093/125000),1)]

def box0 : Box := [((127009/1000000),(27019/100000)), ((124667/1000000),(27947/62500)), ((563493/1000000),(856887/1000000)), ((26561/62500),(194193/250000)), ((563493/1000000),(856887/1000000)), ((142551/250000),(436497/500000)), ((116163/250000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((752921/1000000),1), ((6347/50000),(561687/1000000)), ((124657/1000000),(496607/1000000)), ((874667/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127009/1000000)⟩, ⟨1,1,true,(124667/1000000)⟩, ⟨2,0,false,(439213/1000000)⟩, ⟨2,5,true,(56079/100000)⟩, ⟨3,11,false,(561687/1000000)⟩, ⟨4,0,false,(27019/100000)⟩, ⟨4,13,true,(874667/1000000)⟩, ⟨5,5,true,(142551/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127009/1000000),(27019/100000)), ((124667/1000000),(439543/1000000)), ((563493/1000000),(856871/1000000)), ((26561/62500),(375051/500000)), ((563493/1000000),(856887/1000000)), ((142551/250000),(436497/500000)), ((116163/250000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((754593/1000000),1), ((127011/1000000),(561687/1000000)), ((124667/1000000),(442617/1000000)), ((874667/1000000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(88603/200000)⟩, ⟨7,12,true,(124667/1000000)⟩, ⟨8,11,true,(127011/1000000)⟩, ⟨9,1,false,(439543/1000000)⟩, ⟨10,12,false,(442617/1000000)⟩, ⟨11,2,false,(856871/1000000)⟩, ⟨11,10,true,(754593/1000000)⟩, ⟨12,3,false,(375051/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127009/1000000),(27019/100000)), ((124667/1000000),(439543/1000000)), ((563493/1000000),(856871/1000000)), ((26561/62500),(46729/62500)), ((285617/500000),(856887/1000000)), ((142921/250000),(417501/500000)), ((30001/62500),(38213/50000)), ((553233/1000000),(872989/1000000)), ((217641/1000000),(101363/200000)), ((457071/1000000),(94229/125000)), ((754593/1000000),1), ((127011/1000000),(545507/1000000)), ((124667/1000000),(442617/1000000)), ((874667/1000000),1)]
def cutGroup2 : List Cut := [⟨13,4,true,(285617/500000)⟩, ⟨14,11,false,(545507/1000000)⟩, ⟨15,3,false,(46729/62500)⟩, ⟨16,5,false,(417501/500000)⟩, ⟨17,7,false,(872989/1000000)⟩, ⟨18,5,true,(142921/250000)⟩, ⟨18,6,true,(30001/62500)⟩, ⟨19,8,false,(101363/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127009/1000000),(27019/100000)), ((124667/1000000),(439543/1000000)), ((563493/1000000),(856871/1000000)), ((26561/62500),(46729/62500)), ((285617/500000),(856887/1000000)), ((142921/250000),(417501/500000)), ((30001/62500),(152777/200000)), ((276759/500000),(408109/500000)), ((217667/1000000),(13869/31250)), ((457299/1000000),(68769/100000)), ((754593/1000000),1), ((127011/1000000),(545507/1000000)), ((124667/1000000),(442617/1000000)), ((874667/1000000),1)]
def cutGroup3 : List Cut := [⟨20,7,true,(276759/500000)⟩, ⟨21,9,false,(738507/1000000)⟩, ⟨22,8,true,(217667/1000000)⟩, ⟨23,6,false,(152777/200000)⟩, ⟨24,7,false,(408109/500000)⟩, ⟨25,9,false,(68769/100000)⟩, ⟨26,8,false,(13869/31250)⟩, ⟨26,9,true,(457299/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127009/1000000),(27019/100000)), ((131357/1000000),(439543/1000000)), ((285617/500000),(425079/500000)), ((214127/500000),(46729/62500)), ((285617/500000),(425079/500000)), ((142921/250000),(417501/500000)), ((30001/62500),(152777/200000)), ((276759/500000),(408109/500000)), ((217667/1000000),(13869/31250)), ((457299/1000000),(68769/100000)), ((754593/1000000),1), ((127011/1000000),(530763/1000000)), ((131357/1000000),(442617/1000000)), ((874667/1000000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(285617/500000)⟩, ⟨27,4,false,(856871/1000000)⟩, ⟨28,2,false,(425079/500000)⟩, ⟨28,11,false,(530763/1000000)⟩, ⟨29,4,false,(425079/500000)⟩, ⟨30,12,true,(131357/1000000)⟩, ⟨31,1,true,(131357/1000000)⟩, ⟨32,3,true,(214127/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64691/500000),(268501/1000000)), ((65899/500000),(439543/1000000)), ((285617/500000),(425079/500000)), ((214127/500000),(46729/62500)), ((285617/500000),(425079/500000)), ((572577/1000000),(417501/500000)), ((30001/62500),(152777/200000)), ((276759/500000),(408109/500000)), ((217667/1000000),(13869/31250)), ((457299/1000000),(321249/500000)), ((754593/1000000),1), ((127011/1000000),(530763/1000000)), ((65899/500000),(217579/500000)), ((175831/200000),1)]
def cutGroup5 : List Cut := [⟨33,9,false,(321249/500000)⟩, ⟨0,0,true,(64691/500000)⟩, ⟨1,1,true,(65899/500000)⟩, ⟨4,0,false,(268501/1000000)⟩, ⟨4,13,true,(175831/200000)⟩, ⟨5,5,true,(572577/1000000)⟩, ⟨6,12,false,(217579/500000)⟩, ⟨7,12,true,(65899/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64691/500000),(268501/1000000)), ((65899/500000),(216407/500000)), ((285617/500000),(212391/250000)), ((214127/500000),(185973/250000)), ((577873/1000000),(425079/500000)), ((572577/1000000),(417501/500000)), ((30001/62500),(152777/200000)), ((276759/500000),(408109/500000)), ((217667/1000000),(13869/31250)), ((457299/1000000),(321249/500000)), ((769863/1000000),1), ((129461/1000000),(530763/1000000)), ((65899/500000),(430663/1000000)), ((175831/200000),1)]
def cutGroup6 : List Cut := [⟨8,11,true,(129461/1000000)⟩, ⟨9,1,false,(216407/500000)⟩, ⟨10,12,false,(430663/1000000)⟩, ⟨11,2,false,(212391/250000)⟩, ⟨11,10,true,(769863/1000000)⟩, ⟨12,3,false,(745883/1000000)⟩, ⟨13,4,true,(577873/1000000)⟩, ⟨15,3,false,(185973/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64691/500000),(268501/1000000)), ((65899/500000),(216407/500000)), ((285617/500000),(212391/250000)), ((214127/500000),(185973/250000)), ((577873/1000000),(425079/500000)), ((143569/250000),(823913/1000000)), ((12233/25000),(757049/1000000)), ((111179/200000),(810267/1000000)), ((112399/500000),(394237/1000000)), ((457299/1000000),(321249/500000)), ((769863/1000000),1), ((129461/1000000),(530763/1000000)), ((65899/500000),(430663/1000000)), ((175831/200000),1)]
def cutGroup7 : List Cut := [⟨16,5,false,(823913/1000000)⟩, ⟨18,5,true,(143569/250000)⟩, ⟨18,6,true,(12233/25000)⟩, ⟨20,7,true,(111179/200000)⟩, ⟨22,8,true,(112399/500000)⟩, ⟨23,6,false,(757049/1000000)⟩, ⟨24,7,false,(810267/1000000)⟩, ⟨26,8,false,(394237/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((4049/31250),(268501/1000000)), ((65899/500000),(216407/500000)), ((577873/1000000),(169723/200000)), ((214127/500000),(185973/250000)), ((577873/1000000),(169723/200000)), ((143569/250000),(823913/1000000)), ((12233/25000),(757049/1000000)), ((111179/200000),(810267/1000000)), ((112399/500000),(394237/1000000)), ((468981/1000000),(321249/500000)), ((769863/1000000),1), ((4049/31250),(26179/50000)), ((65899/500000),(430663/1000000)), ((175831/200000),1)]
def cutGroup8 : List Cut := [⟨26,9,true,(468981/1000000)⟩, ⟨27,2,true,(577873/1000000)⟩, ⟨27,4,false,(212391/250000)⟩, ⟨34,0,true,(4049/31250)⟩, ⟨35,11,true,(4049/31250)⟩, ⟨28,2,false,(169723/200000)⟩, ⟨28,11,false,(26179/50000)⟩, ⟨29,4,false,(169723/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((8133/62500),(267827/1000000)), ((134047/1000000),(216407/500000)), ((577873/1000000),(169723/200000)), ((42953/100000),(185973/250000)), ((577873/1000000),(169723/200000)), ((143569/250000),(823913/1000000)), ((12233/25000),(757049/1000000)), ((111179/200000),(810267/1000000)), ((112399/500000),(394237/1000000)), ((468981/1000000),(63219/100000)), ((769863/1000000),1), ((4049/31250),(26179/50000)), ((133939/1000000),(430663/1000000)), ((110093/125000),1)]
def cutGroup9 : List Cut := [⟨30,12,true,(133939/1000000)⟩, ⟨31,1,true,(133939/1000000)⟩, ⟨32,3,true,(42953/100000)⟩, ⟨33,9,false,(63219/100000)⟩, ⟨0,0,true,(8133/62500)⟩, ⟨1,1,true,(134047/1000000)⟩, ⟨4,0,false,(267827/1000000)⟩, ⟨4,13,true,(110093/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((8133/62500),(267827/1000000)), ((134047/1000000),(431271/1000000)), ((577873/1000000),(106059/125000)), ((42953/100000),(742651/1000000)), ((289743/500000),(169723/200000)), ((143569/250000),(823913/1000000)), ((12233/25000),(757049/1000000)), ((111179/200000),(810267/1000000)), ((112399/500000),(394237/1000000)), ((468981/1000000),(63219/100000)), ((97093/125000),1), ((32537/250000),(26179/50000)), ((134047/1000000),(106697/250000)), ((110093/125000),1)]
def cutGroup10 : List Cut := [⟨7,12,true,(134047/1000000)⟩, ⟨8,11,true,(32537/250000)⟩, ⟨9,1,false,(431271/1000000)⟩, ⟨10,12,false,(106697/250000)⟩, ⟨11,2,false,(106059/125000)⟩, ⟨11,10,true,(97093/125000)⟩, ⟨12,3,false,(742651/1000000)⟩, ⟨13,4,true,(289743/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((8133/62500),(267827/1000000)), ((134047/1000000),(431271/1000000)), ((577873/1000000),(106059/125000)), ((42953/100000),(371091/500000)), ((289743/500000),(169723/200000)), ((579039/1000000),(12817/15625)), ((492419/1000000),(188897/250000)), ((280931/500000),(808237/1000000)), ((227047/1000000),(394237/1000000)), ((468981/1000000),(63219/100000)), ((97093/125000),1), ((32537/250000),(26179/50000)), ((134047/1000000),(106697/250000)), ((110093/125000),1)]
def cutGroup11 : List Cut := [⟨15,3,false,(371091/500000)⟩, ⟨16,5,false,(12817/15625)⟩, ⟨18,5,true,(579039/1000000)⟩, ⟨18,6,true,(492419/1000000)⟩, ⟨20,7,true,(280931/500000)⟩, ⟨22,8,true,(227047/1000000)⟩, ⟨23,6,false,(188897/250000)⟩, ⟨24,7,false,(808237/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((65087/500000),(267827/1000000)), ((134047/1000000),(431271/1000000)), ((289743/500000),(424021/500000)), ((42953/100000),(371091/500000)), ((289743/500000),(106059/125000)), ((579039/1000000),(12817/15625)), ((492419/1000000),(188897/250000)), ((280931/500000),(808237/1000000)), ((227047/1000000),(382881/1000000)), ((118113/250000),(63219/100000)), ((97093/125000),1), ((65087/500000),(20841/40000)), ((134047/1000000),(106697/250000)), ((110093/125000),1)]
def cutGroup12 : List Cut := [⟨26,8,false,(382881/1000000)⟩, ⟨26,9,true,(118113/250000)⟩, ⟨27,2,true,(289743/500000)⟩, ⟨27,4,false,(106059/125000)⟩, ⟨34,0,true,(65087/500000)⟩, ⟨35,11,true,(65087/500000)⟩, ⟨28,2,false,(424021/500000)⟩, ⟨28,11,false,(20841/40000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨29,4,false,(424021/500000)⟩, ⟨30,12,true,(3369/25000)⟩, ⟨31,1,true,(3369/25000)⟩, ⟨32,3,true,(214969/500000)⟩, ⟨33,9,false,(628969/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (6,0,5) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (4,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (4,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-302272269523/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-179386639619/1000000000000))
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
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-579321119/15625000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-71171473143/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-30998268781/500000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-3172263773/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-112316714229/500000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((4751163981/125000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-138860931687/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1811617499/50000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-25130885801/1000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-28187280729/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-21189816207/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-39321/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-52995682737/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-167357712873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((2459665737/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb18 := (Bracket.fact (6,0,5) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (6,8,5) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb20 := (Bracket.fact (6,8,1) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (4,1,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb22 := (Bracket.fact (5,0,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨156, false, (88736083137/250000000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨457, false, (217085395337/500000000000)⟩, ⟨145, false, (273702455121/500000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨136, false, (78985556281/125000000000)⟩, ⟨135, false, (424021/500000)⟩, ⟨259, false, (356641/500000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨19, false, (36816546729/125000000000)⟩, ⟨59, false, (155107807233/250000000000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (370903317/3125000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (196136849157/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (514736062629/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (77803/250000)⟩, ⟨45, true, (32990003709/100000000000)⟩, ⟨35, true, (289743/500000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨29, true, (370903317/3125000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (61137212893/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (88736083137/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((88736083137/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (121148879397/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((121148879397/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (217085395337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((217085395337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (273702455121/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((273702455121/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (302059752547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((302059752547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (78985556281/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((78985556281/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (424021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((424021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (356641/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((356641/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (21631/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((21631/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (168508848253/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((168508848253/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (356641/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((356641/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (36816546729/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((36816546729/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (155107807233/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((155107807233/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (146311414197/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((146311414197/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (5183936271/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((5183936271/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (345057/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((345057/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (135891625517/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-135891625517/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (370903317/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-370903317/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (196136849157/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-196136849157/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (514736062629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-514736062629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (77803/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-77803/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (32990003709/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-32990003709/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (289743/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-289743/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (37985380163/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-37985380163/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (370903317/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-370903317/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (61137212893/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-61137212893/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (48162940581/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-48162940581/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (1066063729/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-1066063729/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(-1,[29, 479]), (-1,[49, 279]), (1,[79, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(1,[247, 59]), (-1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (1,[169, 245]), (-1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 0 4 1 9
def clause : Clause := [[(-1,[14, 279]), (-1,[149, 27]), (-1,[19, 247]), (1,[49, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (-1,[249, 67]), (1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (1,[479]), (-1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (-1,[(0,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (-1,[(2,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 9 0 4 6 7
def clause : Clause := [[(-1,[46, 279]), (-1,[467, 29]), (-1,[67, 249]), (1,[47, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(1,[46, 169]), (-1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (-1,[134, 67]), (1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.2
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 39, 22], ⟨247, false, (12331/25000)⟩⟩, ⟨.polynomial 1, [39, 34, 27], ⟨134, true, (457783/1000000)⟩⟩, ⟨.polynomial 2, [55, 25, 54, 29, 3], ⟨46, true, (12057/62500)⟩⟩, ⟨.polynomial 3, [48, 26, 47, 30, 4], ⟨246, true, (231971/1000000)⟩⟩, ⟨.polynomial 4, [65, 39, 59, 46, 14], ⟨56, true, (100673/1000000)⟩⟩, ⟨.polynomial 5, [48, 40, 47, 41, 5], ⟨235, true, (284617/1000000)⟩⟩, ⟨.polynomial 5, [49, 41, 48, 42, 16], ⟨156, true, (141631/1000000)⟩⟩, ⟨.polynomial 6, [43, 25, 40, 0, 12], ⟨157, true, (122987/1000000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (122987/1000000)⟩, ⟨156, true, (141631/1000000)⟩, ⟨235, true, (284617/1000000)⟩, ⟨56, true, (100673/1000000)⟩, ⟨246, true, (231971/1000000)⟩, ⟨46, true, (12057/62500)⟩, ⟨134, true, (457783/1000000)⟩, ⟨247, false, (12331/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [65, 30, 60, 47, 16], ⟨79, true, (56433/500000)⟩⟩, ⟨.polynomial 8, [31, 70, 48, 63, 53, 60, 21], ⟨247, true, (240111/1000000)⟩⟩, ⟨.polynomial 8, [32, 71, 49, 64, 54, 61, 9], ⟨59, true, (75507/250000)⟩⟩, ⟨.polynomial 9, [45, 62, 29, 66, 44, 6, 24], ⟨367, true, (152417/1000000)⟩⟩, ⟨.polynomial 10, [36, 1, 34, 7, 35, 63, 28], ⟨679, true, (93949/1000000)⟩⟩, ⟨.polynomial 11, [40, 54, 36, 56, 38, 55, 22], ⟨169, true, (131113/1000000)⟩⟩, ⟨.polynomial 12, [67, 53, 39, 72, 62, 4, 28], ⟨127, true, (931/10000)⟩⟩, ⟨.polynomial 13, [69, 54, 45, 72, 66, 59, 22], ⟨47, true, (44981/250000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (44981/250000)⟩, ⟨127, true, (931/10000)⟩, ⟨169, true, (131113/1000000)⟩, ⟨679, true, (93949/1000000)⟩, ⟨367, true, (152417/1000000)⟩, ⟨59, true, (75507/250000)⟩, ⟨247, true, (240111/1000000)⟩, ⟨79, true, (56433/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [67, 41, 7, 48, 5, 42, 31], ⟨579, true, (123929/1000000)⟩⟩, ⟨.polynomial 15, [11, 44, 52, 62, 59, 15, 20], ⟨236, true, (106789/500000)⟩⟩, ⟨.polynomial 16, [79, 41, 60, 70, 77, 46, 26], ⟨56, true, (27111/250000)⟩⟩, ⟨.polynomial 17, [80, 41, 70, 63, 77, 47, 33], ⟨257, true, (30609/200000)⟩⟩, ⟨.polynomial 18, [82, 7, 64, 67, 77, 44, 34], ⟨267, true, (110443/1000000)⟩⟩, ⟨.polynomial 19, [72, 12, 4], ⟨59, true, (65959/200000)⟩⟩, ⟨.polynomial 20, [69, 13, 9], ⟨69, true, (59963/200000)⟩⟩, ⟨.polynomial 21, [5, 65, 58], ⟨235, true, (199789/500000)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (199789/500000)⟩, ⟨69, true, (59963/200000)⟩, ⟨59, true, (65959/200000)⟩, ⟨267, true, (110443/1000000)⟩, ⟨257, true, (30609/200000)⟩, ⟨56, true, (27111/250000)⟩, ⟨236, true, (106789/500000)⟩, ⟨579, true, (123929/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [20, 66, 55], ⟨245, true, (417971/1000000)⟩⟩, ⟨.polynomial 23, [21, 33, 48], ⟨269, false, (540269/1000000)⟩⟩, ⟨.polynomial 24, [11, 5, 44], ⟨126, true, (296543/1000000)⟩⟩, ⟨.polynomial 25, [62, 15, 47], ⟨357, true, (338417/1000000)⟩⟩, ⟨.polynomial 26, [61, 16, 46], ⟨136, true, (338417/1000000)⟩⟩, ⟨.polynomial 27, [60, 56, 22], ⟨145, true, (327631/1000000)⟩⟩, ⟨.polynomial 28, [57, 53, 16], ⟨149, true, (317113/1000000)⟩⟩, ⟨.polynomial 29, [55, 54, 18], ⟨479, true, (279949/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (279949/1000000)⟩, ⟨149, true, (317113/1000000)⟩, ⟨145, true, (327631/1000000)⟩, ⟨136, true, (338417/1000000)⟩, ⟨357, true, (338417/1000000)⟩, ⟨126, true, (296543/1000000)⟩, ⟨269, false, (540269/1000000)⟩, ⟨245, true, (417971/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [2], ⟨134, false, (672369/1000000)⟩⟩, ⟨.polynomial 30, [31], ⟨145, false, (542217/1000000)⟩⟩, ⟨.polynomial 31, [70], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 61, 84, 19, 13, 63, 56], ⟨579, true, (12491/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, false⟩, [50, 59, 13, 33, 51, 47], ⟨16, false, (520729/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 29, 86, 88, 96, 79, 10], ⟨267, true, (16437/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [50, 2, 29, 89, 100, 13, 82], ⟨247, true, (73509/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [2, 57, 86, 88, 17, 60, 58], ⟨579, true, (13529/100000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (13529/100000)⟩, ⟨247, true, (73509/250000)⟩, ⟨267, true, (16437/125000)⟩, ⟨16, false, (520729/1000000)⟩, ⟨579, true, (12491/100000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, false, (672369/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (13529/100000)⟩, ⟨247, true, (73509/250000)⟩, ⟨267, true, (16437/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, false, (672369/1000000)⟩, ⟨479, true, (279949/1000000)⟩, ⟨149, true, (317113/1000000)⟩, ⟨145, true, (327631/1000000)⟩, ⟨136, true, (338417/1000000)⟩, ⟨357, true, (338417/1000000)⟩, ⟨269, false, (540269/1000000)⟩, ⟨235, true, (199789/500000)⟩, ⟨257, true, (30609/200000)⟩, ⟨56, true, (27111/250000)⟩, ⟨47, true, (44981/250000)⟩, ⟨679, true, (93949/1000000)⟩, ⟨156, true, (141631/1000000)⟩, ⟨246, true, (231971/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨457, false, (217085395337/500000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨135, false, (424021/500000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (370903317/3125000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (196136849157/500000000000)⟩, ⟨124, true, (514736062629/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨35, true, (289743/500000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨29, true, (370903317/3125000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 21, 24, 27, 33, 36, 38, 41, 42, 44, 46, 48, 49, 50, 53, 54, 55, 57, 58, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 88, 90, 91, 92, 95, 96, 97, 98, 100, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [25, 41, 49, 18, 60, 15, 55], ⟨67, true, (104993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [25, 7, 48, 2, 60, 57], ⟨79, true, (28249/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 18, 49, 4, 63, 56, 55], ⟨17, true, (125017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [8, 39, 45, 49, 47, 11], ⟨157, true, (35327/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [27, 0, 46, 14, 68, 66, 65], ⟨27, true, (12991/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [26, 37, 40, 46, 68, 67, 0], ⟨26, true, (137207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [27, 38, 41, 47, 13, 39, 36], ⟨169, true, (28201/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,9, false⟩, [27, 0, 41, 44, 35, 60], ⟨69, false, (246613/500000)⟩⟩]
def state5 : List Endpoint := [⟨69, false, (246613/500000)⟩, ⟨169, true, (28201/200000)⟩, ⟨26, true, (137207/1000000)⟩, ⟨27, true, (12991/125000)⟩, ⟨157, true, (35327/250000)⟩, ⟨17, true, (125017/1000000)⟩, ⟨79, true, (28249/250000)⟩, ⟨67, true, (104993/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [28, 1, 42, 45, 32, 56], ⟨269, false, (255181/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [29, 2, 43, 46, 14, 31], ⟨136, false, (106047/200000)⟩⟩, ⟨.polynomial 32, [9, 45], ⟨49, true, (704843/1000000)⟩⟩, ⟨.polynomial 33, [13, 46], ⟨249, true, (365673/500000)⟩⟩, ⟨.polynomial 34, [27, 9, 48], ⟨14, true, (397941/1000000)⟩⟩, ⟨.polynomial 35, [68, 11, 13], ⟨59, true, (170643/500000)⟩⟩, ⟨.polynomial 36, [11, 13, 45], ⟨16, true, (32301/100000)⟩⟩, ⟨.polynomial 37, [28, 62, 15], ⟨259, true, (76267/200000)⟩⟩]
def state6 : List Endpoint := [⟨259, true, (76267/200000)⟩, ⟨16, true, (32301/100000)⟩, ⟨59, true, (170643/500000)⟩, ⟨14, true, (397941/1000000)⟩, ⟨249, true, (365673/500000)⟩, ⟨49, true, (704843/1000000)⟩, ⟨136, false, (106047/200000)⟩, ⟨269, false, (255181/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [53, 50, 9], ⟨149, true, (65401/200000)⟩⟩, ⟨.polynomial 2, [4, 51, 6, 54, 37], ⟨46, true, (105819/500000)⟩⟩, ⟨.polynomial 3, [69, 52, 6, 55, 38], ⟨246, true, (119569/500000)⟩⟩, ⟨.polynomial 39, [65, 58, 64, 59, 22], ⟨478, true, (83697/500000)⟩⟩, ⟨.polynomial 6, [64, 51, 62, 37, 10], ⟨157, true, (36641/250000)⟩⟩, ⟨.polynomial 40, [80, 4, 74, 9, 49], ⟨129, true, (25759/200000)⟩⟩, ⟨.polynomial 7, [81, 28, 11, 69, 46], ⟨79, true, (114161/1000000)⟩⟩, ⟨.polynomial 9, [32, 78, 54, 80, 65, 37, 50], ⟨367, true, (81547/500000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (81547/500000)⟩, ⟨79, true, (114161/1000000)⟩, ⟨129, true, (25759/200000)⟩, ⟨157, true, (36641/250000)⟩, ⟨478, true, (83697/500000)⟩, ⟨246, true, (119569/500000)⟩, ⟨46, true, (105819/500000)⟩, ⟨149, true, (65401/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [61, 8, 58, 74, 7, 73, 49], ⟨169, true, (151857/1000000)⟩⟩, ⟨.polynomial 41, [60, 9, 31, 74, 59, 38, 50], ⟨679, true, (112357/1000000)⟩⟩, ⟨.polynomial 12, [13, 73, 9, 21, 79, 27, 54], ⟨127, true, (118561/1000000)⟩⟩, ⟨.polynomial 42, [9, 74, 62, 86, 26, 15, 18], ⟨47, true, (210647/1000000)⟩⟩, ⟨.polynomial 14, [83, 11, 5, 36, 14, 64, 57], ⟨579, true, (2254/15625)⟩⟩, ⟨.polynomial 15, [41, 66, 72, 80, 78, 48, 33], ⟨236, true, (235339/1000000)⟩⟩, ⟨.polynomial 16, [92, 64, 79, 19, 24, 68, 54], ⟨56, true, (55607/500000)⟩⟩, ⟨.polynomial 17, [93, 37, 86, 19, 26, 69, 59], ⟨257, true, (158679/1000000)⟩⟩]
def state8 : List Endpoint := [⟨257, true, (158679/1000000)⟩, ⟨56, true, (55607/500000)⟩, ⟨236, true, (235339/1000000)⟩, ⟨579, true, (2254/15625)⟩, ⟨47, true, (210647/1000000)⟩, ⟨127, true, (118561/1000000)⟩, ⟨679, true, (112357/1000000)⟩, ⟨169, true, (151857/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨257, true, (158679/1000000)⟩, ⟨56, true, (55607/500000)⟩, ⟨236, true, (235339/1000000)⟩, ⟨579, true, (2254/15625)⟩, ⟨47, true, (210647/1000000)⟩, ⟨127, true, (118561/1000000)⟩, ⟨679, true, (112357/1000000)⟩, ⟨169, true, (151857/1000000)⟩, ⟨367, true, (81547/500000)⟩, ⟨79, true, (114161/1000000)⟩, ⟨129, true, (25759/200000)⟩, ⟨157, true, (36641/250000)⟩, ⟨478, true, (83697/500000)⟩, ⟨246, true, (119569/500000)⟩, ⟨16, true, (32301/100000)⟩, ⟨249, true, (365673/500000)⟩, ⟨136, false, (106047/200000)⟩, ⟨269, false, (255181/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨26, true, (137207/1000000)⟩, ⟨27, true, (12991/125000)⟩, ⟨17, true, (125017/1000000)⟩, ⟨67, true, (104993/1000000)⟩, ⟨267, true, (16437/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (289743/500000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 20, 22, 23, 24, 26, 27, 29, 31, 34, 35, 36, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 84, 85, 87, 89, 90, 93, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [2, 51, 46], ⟨235, true, (421339/1000000)⟩⟩, ⟨.polynomial 43, [1, 6, 12], ⟨125, true, (105951/250000)⟩⟩, ⟨.polynomial 44, [2, 52, 5], ⟨259, true, (79187/200000)⟩⟩, ⟨.polynomial 24, [8, 26, 38], ⟨126, true, (343057/1000000)⟩⟩, ⟨.polynomial 26, [49, 12, 39], ⟨136, true, (174547/500000)⟩⟩, ⟨.polynomial 28, [45, 42, 12], ⟨149, true, (337857/1000000)⟩⟩, ⟨.polynomial 29, [44, 43, 12], ⟨479, true, (298357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 18, 28, 61, 26, 58, 3], ⟨267, true, (71903/500000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (71903/500000)⟩, ⟨479, true, (298357/1000000)⟩, ⟨149, true, (337857/1000000)⟩, ⟨136, true, (174547/500000)⟩, ⟨126, true, (343057/1000000)⟩, ⟨259, true, (79187/200000)⟩, ⟨125, true, (105951/250000)⟩, ⟨235, true, (421339/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [26, 14, 17, 30, 67, 21, 23], ⟨247, true, (305813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [40, 55, 60, 11, 7, 56], ⟨156, true, (72871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [40, 54, 61, 23, 30, 14, 64], ⟨67, true, (5537/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [40, 4, 61, 2, 40], ⟨247, false, (473883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 5,9, false⟩, [41, 5, 62, 3, 9, 53], ⟨579, true, (36631/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [30, 19, 63, 5, 70, 27, 66], ⟨17, true, (134913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [30, 49, 22, 59, 61, 4], ⟨157, true, (29457/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [42, 22, 52, 55, 44, 25], ⟨269, false, (254211/500000)⟩⟩]
def state10 : List Endpoint := [⟨269, false, (254211/500000)⟩, ⟨157, true, (29457/200000)⟩, ⟨17, true, (134913/1000000)⟩, ⟨579, true, (36631/250000)⟩, ⟨247, false, (473883/1000000)⟩, ⟨67, true, (5537/50000)⟩, ⟨156, true, (72871/500000)⟩, ⟨247, true, (305813/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [5, 54], ⟨49, true, (71059/100000)⟩⟩, ⟨.polynomial 33, [9, 55], ⟨249, true, (92957/125000)⟩⟩, ⟨.polynomial 34, [22, 4, 57], ⟨14, true, (2741/6250)⟩⟩, ⟨.polynomial 36, [5, 8, 54], ⟨16, true, (338653/1000000)⟩⟩, ⟨.polynomial 45, [11, 25, 59], ⟨124, true, (258687/500000)⟩⟩, ⟨.polynomial 46, [21, 26, 6], ⟨125, true, (16981/40000)⟩⟩, ⟨.polynomial 37, [22, 72, 9], ⟨259, true, (398203/1000000)⟩⟩, ⟨.polynomial 47, [82, 76, 80, 6, 57], ⟨29, true, (23749/200000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (23749/200000)⟩, ⟨259, true, (398203/1000000)⟩, ⟨125, true, (16981/40000)⟩, ⟨124, true, (258687/500000)⟩, ⟨16, true, (338653/1000000)⟩, ⟨14, true, (2741/6250)⟩, ⟨249, true, (92957/125000)⟩, ⟨49, true, (71059/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [5, 61, 7, 64, 51], ⟨46, true, (27567/125000)⟩⟩, ⟨.polynomial 3, [4, 62, 7, 65, 52], ⟨246, true, (242007/1000000)⟩⟩, ⟨.polynomial 5, [4, 72, 77, 73, 57], ⟨156, true, (36459/250000)⟩⟩, ⟨.polynomial 6, [74, 62, 72, 0, 43], ⟨157, true, (73651/500000)⟩⟩, ⟨.polynomial 48, [28, 21, 78, 71, 16], ⟨579, true, (77329/500000)⟩⟩, ⟨.polynomial 40, [5, 23, 82, 11, 62], ⟨129, true, (131751/1000000)⟩⟩, ⟨.polynomial 7, [6, 23, 13, 80, 59], ⟨79, true, (117323/1000000)⟩⟩, ⟨.polynomial 9, [26, 85, 66, 86, 76, 32, 63], ⟨367, true, (165231/1000000)⟩⟩]
def state12 : List Endpoint := [⟨367, true, (165231/1000000)⟩, ⟨79, true, (117323/1000000)⟩, ⟨129, true, (131751/1000000)⟩, ⟨579, true, (77329/500000)⟩, ⟨157, true, (73651/500000)⟩, ⟨156, true, (36459/250000)⟩, ⟨246, true, (242007/1000000)⟩, ⟨46, true, (27567/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [72, 9, 69, 10, 26, 83, 62], ⟨169, true, (160131/1000000)⟩⟩, ⟨.polynomial 41, [71, 10, 26, 84, 70, 33, 63], ⟨679, true, (118001/1000000)⟩⟩, ⟨.polynomial 12, [15, 84, 28, 54, 87, 25, 67], ⟨127, true, (31449/250000)⟩⟩, ⟨.polynomial 42, [10, 85, 73, 11, 24, 17, 19], ⟨47, true, (224037/1000000)⟩⟩, ⟨.polynomial 15, [35, 76, 82, 15, 87, 62, 61], ⟨236, true, (59881/250000)⟩⟩, ⟨.polynomial 17, [95, 30, 91, 19, 57, 78, 70], ⟨257, true, (82167/500000)⟩⟩, ⟨.polynomial 49, [92, 24, 10], ⟨15, true, (75043/200000)⟩⟩, ⟨.polynomial 21, [2, 90, 85], ⟨235, true, (106381/250000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (106381/250000)⟩, ⟨15, true, (75043/200000)⟩, ⟨257, true, (82167/500000)⟩, ⟨236, true, (59881/250000)⟩, ⟨47, true, (224037/1000000)⟩, ⟨127, true, (31449/250000)⟩, ⟨679, true, (118001/1000000)⟩, ⟨169, true, (160131/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨235, true, (106381/250000)⟩, ⟨15, true, (75043/200000)⟩, ⟨257, true, (82167/500000)⟩, ⟨236, true, (59881/250000)⟩, ⟨47, true, (224037/1000000)⟩, ⟨127, true, (31449/250000)⟩, ⟨679, true, (118001/1000000)⟩, ⟨169, true, (160131/1000000)⟩, ⟨367, true, (165231/1000000)⟩, ⟨79, true, (117323/1000000)⟩, ⟨129, true, (131751/1000000)⟩, ⟨579, true, (77329/500000)⟩, ⟨157, true, (73651/500000)⟩, ⟨156, true, (36459/250000)⟩, ⟨246, true, (242007/1000000)⟩, ⟨29, true, (23749/200000)⟩, ⟨16, true, (338653/1000000)⟩, ⟨249, true, (92957/125000)⟩, ⟨49, true, (71059/100000)⟩, ⟨269, false, (254211/500000)⟩, ⟨17, true, (134913/1000000)⟩, ⟨67, true, (5537/50000)⟩, ⟨267, true, (71903/500000)⟩, ⟨478, true, (83697/500000)⟩, ⟨136, false, (106047/200000)⟩, ⟨69, false, (246613/500000)⟩, ⟨26, true, (137207/1000000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 22, 23, 24, 26, 29, 32, 52, 56, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [2, 5, 12], ⟨125, true, (54679/125000)⟩⟩, ⟨.polynomial 44, [3, 55, 12], ⟨259, true, (51499/125000)⟩⟩, ⟨.polynomial 24, [7, 24, 41], ⟨126, true, (181301/500000)⟩⟩, ⟨.polynomial 50, [25, 57, 9], ⟨269, true, (354807/1000000)⟩⟩, ⟨.polynomial 27, [52, 48, 17], ⟨145, true, (82959/250000)⟩⟩, ⟨.polynomial 28, [49, 46, 12], ⟨149, true, (346131/1000000)⟩⟩, ⟨.polynomial 29, [48, 47, 12], ⟨479, true, (304001/1000000)⟩⟩, ⟨.polynomial 51, [8], ⟨13, true, (75043/200000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (75043/200000)⟩, ⟨479, true, (304001/1000000)⟩, ⟨149, true, (346131/1000000)⟩, ⟨145, true, (82959/250000)⟩, ⟨269, true, (354807/1000000)⟩, ⟨126, true, (181301/500000)⟩, ⟨259, true, (51499/125000)⟩, ⟨125, true, (54679/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [3], ⟨134, false, (167041/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 21, 29, 67, 35, 64, 6], ⟨267, true, (18371/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [35, 16, 19, 31, 72, 24, 27], ⟨247, true, (316233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [46, 61, 66, 14, 10, 62], ⟨156, true, (147519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [46, 60, 67, 26, 39, 16, 70], ⟨67, true, (112587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [46, 54, 9, 27, 75, 50], ⟨46, false, (381823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [47, 7, 68, 3, 29, 32], ⟨79, true, (59049/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [48, 8, 69, 4, 48], ⟨247, false, (468239/1000000)⟩⟩]
def state15 : List Endpoint := [⟨247, false, (468239/1000000)⟩, ⟨79, true, (59049/500000)⟩, ⟨46, false, (381823/1000000)⟩, ⟨67, true, (112587/1000000)⟩, ⟨156, true, (147519/1000000)⟩, ⟨247, true, (316233/1000000)⟩, ⟨267, true, (18371/125000)⟩, ⟨134, false, (167041/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 5,9, false⟩, [49, 9, 70, 5, 14, 61], ⟨579, true, (38687/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [36, 23, 71, 7, 77, 33, 74], ⟨17, true, (68967/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 61, 67, 71, 46, 47], ⟨457, false, (433869/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [43, 58, 27, 68, 70, 7], ⟨157, true, (147597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 60, 62, 68, 82, 81, 47], ⟨26, true, (13723/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [52, 28, 62, 65, 54, 31], ⟨269, false, (101571/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [53, 29, 63, 66, 13, 54], ⟨136, false, (131911/250000)⟩⟩, ⟨.polynomial 32, [10, 65], ⟨49, true, (712437/1000000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (712437/1000000)⟩, ⟨136, false, (131911/250000)⟩, ⟨269, false, (101571/200000)⟩, ⟨26, true, (13723/100000)⟩, ⟨157, true, (147597/1000000)⟩, ⟨457, false, (433869/1000000)⟩, ⟨17, true, (68967/500000)⟩, ⟨579, true, (38687/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [14, 66], ⟨249, true, (373409/500000)⟩⟩, ⟨.polynomial 34, [29, 7, 68], ⟨14, true, (454971/1000000)⟩⟩, ⟨.polynomial 36, [8, 13, 65], ⟨16, true, (343521/1000000)⟩⟩, ⟨.polynomial 52, [14, 12, 33], ⟨69, true, (174343/500000)⟩⟩, ⟨.polynomial 45, [17, 33, 71], ⟨124, true, (535029/1000000)⟩⟩, ⟨.polynomial 46, [31, 34, 9], ⟨125, true, (437727/1000000)⟩⟩, ⟨.polynomial 37, [32, 84, 13], ⟨259, true, (206041/500000)⟩⟩, ⟨.polynomial 47, [93, 88, 91, 7, 69], ⟨29, true, (59497/500000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (59497/500000)⟩, ⟨259, true, (206041/500000)⟩, ⟨125, true, (437727/1000000)⟩, ⟨124, true, (535029/1000000)⟩, ⟨69, true, (174343/500000)⟩, ⟨16, true, (343521/1000000)⟩, ⟨14, true, (454971/1000000)⟩, ⟨249, true, (373409/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨29, true, (59497/500000)⟩, ⟨259, true, (206041/500000)⟩, ⟨125, true, (437727/1000000)⟩, ⟨124, true, (535029/1000000)⟩, ⟨69, true, (174343/500000)⟩, ⟨16, true, (343521/1000000)⟩, ⟨14, true, (454971/1000000)⟩, ⟨249, true, (373409/500000)⟩, ⟨49, true, (712437/1000000)⟩, ⟨136, false, (131911/250000)⟩, ⟨269, false, (101571/200000)⟩, ⟨26, true, (13723/100000)⟩, ⟨17, true, (68967/500000)⟩, ⟨247, false, (468239/1000000)⟩, ⟨46, false, (381823/1000000)⟩, ⟨67, true, (112587/1000000)⟩, ⟨247, true, (316233/1000000)⟩, ⟨267, true, (18371/125000)⟩, ⟨13, true, (75043/200000)⟩, ⟨479, true, (304001/1000000)⟩, ⟨149, true, (346131/1000000)⟩, ⟨235, true, (106381/250000)⟩, ⟨257, true, (82167/500000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 21, 22, 24, 25, 26, 32, 34, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 2, [6, 39, 8, 42, 29], ⟨46, true, (5601/25000)⟩⟩, ⟨.polynomial 3, [4, 40, 8, 43, 30], ⟨246, true, (123001/500000)⟩⟩, ⟨.polynomial 5, [4, 50, 55, 51, 35], ⟨156, true, (73779/500000)⟩⟩, ⟨.polynomial 6, [52, 40, 50, 0, 12], ⟨157, true, (18541/125000)⟩⟩, ⟨.polynomial 53, [9, 43, 8, 46, 18], ⟨169, true, (168599/1000000)⟩⟩, ⟨.polynomial 48, [27, 24, 57, 50, 18], ⟨579, true, (81053/500000)⟩⟩, ⟨.polynomial 40, [6, 26, 61, 13, 41], ⟨129, true, (66697/500000)⟩⟩, ⟨.polynomial 7, [7, 26, 15, 59, 38], ⟨79, true, (7399/62500)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (7399/62500)⟩, ⟨129, true, (66697/500000)⟩, ⟨579, true, (81053/500000)⟩, ⟨169, true, (168599/1000000)⟩, ⟨157, true, (18541/125000)⟩, ⟨156, true, (73779/500000)⟩, ⟨246, true, (123001/500000)⟩, ⟨46, true, (5601/25000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 41, [48, 9, 27, 61, 47, 30, 40], ⟨679, true, (4859/40000)⟩⟩, ⟨.polynomial 12, [15, 61, 29, 34, 64, 25, 44], ⟨127, true, (129841/1000000)⟩⟩, ⟨.polynomial 42, [9, 62, 50, 10, 25, 17, 20], ⟨47, true, (11419/50000)⟩⟩, ⟨.polynomial 15, [32, 53, 59, 14, 64, 39, 38], ⟨236, true, (24327/100000)⟩⟩, ⟨.polynomial 17, [71, 31, 68, 19, 37, 55, 47], ⟨257, true, (83/500)⟩⟩, ⟨.polynomial 54, [70, 50, 41, 28, 31, 53, 49], ⟨367, true, (166199/1000000)⟩⟩, ⟨.polynomial 49, [70, 26, 10], ⟨15, true, (189631/500000)⟩⟩, ⟨.polynomial 21, [3, 68, 63], ⟨235, true, (42927/100000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (42927/100000)⟩, ⟨15, true, (189631/500000)⟩, ⟨367, true, (166199/1000000)⟩, ⟨257, true, (83/500)⟩, ⟨236, true, (24327/100000)⟩, ⟨47, true, (11419/50000)⟩, ⟨127, true, (129841/1000000)⟩, ⟨679, true, (4859/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [3, 6, 12], ⟨125, true, (444169/1000000)⟩⟩, ⟨.polynomial 44, [4, 69, 11], ⟨259, true, (210553/500000)⟩⟩, ⟨.polynomial 24, [8, 35, 55], ⟨126, true, (369809/1000000)⟩⟩, ⟨.polynomial 50, [36, 71, 10], ⟨269, true, (361443/1000000)⟩⟩, ⟨.polynomial 27, [66, 62, 17], ⟨145, true, (166779/500000)⟩⟩, ⟨.polynomial 28, [63, 60, 16], ⟨149, true, (354599/1000000)⟩⟩, ⟨.polynomial 29, [62, 61, 13], ⟨479, true, (12299/40000)⟩⟩, ⟨.polynomial 51, [8], ⟨13, true, (189631/500000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (189631/500000)⟩, ⟨479, true, (12299/40000)⟩, ⟨149, true, (354599/1000000)⟩, ⟨145, true, (166779/500000)⟩, ⟨269, true, (361443/1000000)⟩, ⟨126, true, (369809/1000000)⟩, ⟨259, true, (210553/500000)⟩, ⟨125, true, (444169/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [3], ⟨134, false, (333221/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 21, 37, 81, 36, 78, 6], ⟨267, true, (37049/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [50, 17, 18, 41, 86, 24, 33], ⟨247, true, (320213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [60, 75, 80, 15, 10, 76], ⟨156, true, (74199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [60, 74, 81, 26, 53, 17, 84], ⟨67, true, (56593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [60, 68, 9, 27, 89, 64], ⟨46, false, (187731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [61, 7, 82, 3, 30, 38], ⟨79, true, (59431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [62, 8, 83, 4, 62], ⟨247, false, (92953/200000)⟩⟩]
def state21 : List Endpoint := [⟨247, false, (92953/200000)⟩, ⟨79, true, (59431/500000)⟩, ⟨46, false, (187731/500000)⟩, ⟨67, true, (56593/500000)⟩, ⟨156, true, (74199/500000)⟩, ⟨247, true, (320213/1000000)⟩, ⟨267, true, (37049/250000)⟩, ⟨134, false, (333221/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨247, false, (92953/200000)⟩, ⟨79, true, (59431/500000)⟩, ⟨46, false, (187731/500000)⟩, ⟨67, true, (56593/500000)⟩, ⟨156, true, (74199/500000)⟩, ⟨247, true, (320213/1000000)⟩, ⟨267, true, (37049/250000)⟩, ⟨134, false, (333221/500000)⟩, ⟨13, true, (189631/500000)⟩, ⟨479, true, (12299/40000)⟩, ⟨149, true, (354599/1000000)⟩, ⟨259, true, (210553/500000)⟩, ⟨235, true, (42927/100000)⟩, ⟨367, true, (166199/1000000)⟩, ⟨257, true, (83/500)⟩, ⟨47, true, (11419/50000)⟩, ⟨127, true, (129841/1000000)⟩, ⟨679, true, (4859/40000)⟩, ⟨129, true, (66697/500000)⟩, ⟨169, true, (168599/1000000)⟩, ⟨16, true, (343521/1000000)⟩, ⟨136, false, (131911/250000)⟩, ⟨269, false, (101571/200000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18, 19, 21, 22, 23, 25, 27, 37, 41, 42, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [22, 17, 52, 6, 58, 20, 55], ⟨17, true, (34719/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 42, 48, 52, 27, 28], ⟨457, false, (433589/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [23, 39, 15, 49, 51, 6], ⟨157, true, (148477/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 41, 43, 49, 63, 62, 28], ⟨26, true, (34313/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [33, 23, 43, 46, 35, 22], ⟨269, false, (25377/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [34, 24, 44, 47, 12, 35], ⟨136, false, (526583/1000000)⟩⟩, ⟨.polynomial 32, [9, 46], ⟨49, true, (178259/250000)⟩⟩, ⟨.polynomial 33, [13, 47], ⟨249, true, (374023/500000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (374023/500000)⟩, ⟨49, true, (178259/250000)⟩, ⟨136, false, (526583/1000000)⟩, ⟨269, false, (25377/50000)⟩, ⟨26, true, (34313/250000)⟩, ⟨157, true, (148477/1000000)⟩, ⟨457, false, (433589/1000000)⟩, ⟨17, true, (34719/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [23, 7, 49], ⟨14, true, (14383/31250)⟩⟩, ⟨.polynomial 36, [8, 12, 46], ⟨16, true, (172531/500000)⟩⟩, ⟨.polynomial 52, [13, 11, 27], ⟨69, true, (353523/1000000)⟩⟩, ⟨.polynomial 45, [16, 27, 52], ⟨124, true, (271527/500000)⟩⟩, ⟨.polynomial 46, [26, 28, 9], ⟨125, true, (222159/500000)⟩⟩, ⟨.polynomial 47, [73, 68, 71, 6, 49], ⟨29, true, (4763/40000)⟩⟩, ⟨.polynomial 2, [5, 53, 7, 56, 43], ⟨46, true, (225169/1000000)⟩⟩, ⟨.polynomial 3, [3, 54, 7, 57, 44], ⟨246, true, (123889/500000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (123889/500000)⟩, ⟨46, true, (225169/1000000)⟩, ⟨29, true, (4763/40000)⟩, ⟨125, true, (222159/500000)⟩, ⟨124, true, (271527/500000)⟩, ⟨69, true, (353523/1000000)⟩, ⟨16, true, (172531/500000)⟩, ⟨14, true, (14383/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 5, [3, 64, 69, 65, 49], ⟨156, true, (148417/1000000)⟩⟩, ⟨.polynomial 6, [66, 54, 64, 0, 11], ⟨157, true, (148779/1000000)⟩⟩, ⟨.polynomial 53, [8, 57, 7, 60, 20], ⟨169, true, (34607/200000)⟩⟩, ⟨.polynomial 48, [33, 28, 71, 64, 19], ⟨579, true, (10353/62500)⟩⟩, ⟨.polynomial 40, [6, 30, 75, 12, 55], ⟨129, true, (134781/1000000)⟩⟩, ⟨.polynomial 7, [7, 30, 14, 73, 52], ⟨79, true, (23791/200000)⟩⟩, ⟨.polynomial 41, [62, 33, 31, 75, 61, 36, 54], ⟨679, true, (123429/1000000)⟩⟩, ⟨.polynomial 12, [14, 75, 33, 48, 78, 28, 58], ⟨127, true, (131941/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (131941/1000000)⟩, ⟨679, true, (123429/1000000)⟩, ⟨79, true, (23791/200000)⟩, ⟨129, true, (134781/1000000)⟩, ⟨579, true, (10353/62500)⟩, ⟨169, true, (34607/200000)⟩, ⟨157, true, (148779/1000000)⟩, ⟨156, true, (148417/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [9, 76, 64, 10, 27, 16, 19], ⟨47, true, (229899/1000000)⟩⟩, ⟨.polynomial 15, [37, 67, 73, 13, 78, 53, 52], ⟨236, true, (245289/1000000)⟩⟩, ⟨.polynomial 17, [85, 35, 82, 18, 51, 69, 61], ⟨257, true, (33389/200000)⟩⟩, ⟨.polynomial 54, [84, 64, 55, 30, 35, 67, 63], ⟨367, true, (83571/500000)⟩⟩, ⟨.polynomial 49, [84, 27, 10], ⟨15, true, (76131/200000)⟩⟩, ⟨.polynomial 21, [3, 82, 77], ⟨235, true, (431289/1000000)⟩⟩, ⟨.polynomial 43, [3, 6, 12], ⟨125, true, (89533/200000)⟩⟩, ⟨.polynomial 44, [4, 83, 11], ⟨259, true, (425593/1000000)⟩⟩]
def state25 : List Endpoint := [⟨259, true, (425593/1000000)⟩, ⟨125, true, (89533/200000)⟩, ⟨235, true, (431289/1000000)⟩, ⟨15, true, (76131/200000)⟩, ⟨367, true, (83571/500000)⟩, ⟨257, true, (33389/200000)⟩, ⟨236, true, (245289/1000000)⟩, ⟨47, true, (229899/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [8, 38, 69], ⟨126, true, (373137/1000000)⟩⟩, ⟨.polynomial 50, [39, 85, 10], ⟨269, true, (2917/8000)⟩⟩, ⟨.polynomial 27, [80, 76, 17], ⟨145, true, (334417/1000000)⟩⟩, ⟨.polynomial 28, [77, 74, 16], ⟨149, true, (71807/200000)⟩⟩, ⟨.polynomial 29, [76, 75, 13], ⟨479, true, (309429/1000000)⟩⟩, ⟨.polynomial 51, [8], ⟨13, true, (76131/200000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (665583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 21, 38, 95, 35, 92, 6], ⟨267, true, (29753/200000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (29753/200000)⟩, ⟨134, false, (665583/1000000)⟩, ⟨13, true, (76131/200000)⟩, ⟨479, true, (309429/1000000)⟩, ⟨149, true, (71807/200000)⟩, ⟨145, true, (334417/1000000)⟩, ⟨269, true, (2917/8000)⟩, ⟨126, true, (373137/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨267, true, (29753/200000)⟩, ⟨134, false, (665583/1000000)⟩, ⟨13, true, (76131/200000)⟩, ⟨479, true, (309429/1000000)⟩, ⟨149, true, (71807/200000)⟩, ⟨269, true, (2917/8000)⟩, ⟨259, true, (425593/1000000)⟩, ⟨125, true, (89533/200000)⟩, ⟨235, true, (431289/1000000)⟩, ⟨367, true, (83571/500000)⟩, ⟨257, true, (33389/200000)⟩, ⟨236, true, (245289/1000000)⟩, ⟨47, true, (229899/1000000)⟩, ⟨127, true, (131941/1000000)⟩, ⟨679, true, (123429/1000000)⟩, ⟨79, true, (23791/200000)⟩, ⟨129, true, (134781/1000000)⟩, ⟨169, true, (34607/200000)⟩, ⟨246, true, (123889/500000)⟩, ⟨29, true, (4763/40000)⟩, ⟨16, true, (172531/500000)⟩, ⟨249, true, (374023/500000)⟩, ⟨49, true, (178259/250000)⟩, ⟨136, false, (526583/1000000)⟩, ⟨269, false, (25377/50000)⟩, ⟨67, true, (56593/500000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 30, 32, 33, 34, 35, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [27, 14, 15, 25, 63, 18, 21], ⟨247, true, (32171/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [37, 52, 57, 12, 8, 53], ⟨156, true, (148853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [37, 51, 58, 20, 30, 14, 61], ⟨67, true, (28349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [37, 45, 8, 21, 66, 41], ⟨46, false, (93103/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [38, 7, 59, 3, 23, 26], ⟨79, true, (14903/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [39, 8, 60, 4, 39], ⟨247, false, (462811/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [30, 20, 61, 6, 67, 26, 64], ⟨17, true, (139187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 51, 57, 61, 36, 37], ⟨457, false, (433449/1000000)⟩⟩]
def state27 : List Endpoint := [⟨457, false, (433449/1000000)⟩, ⟨17, true, (139187/1000000)⟩, ⟨247, false, (462811/1000000)⟩, ⟨79, true, (14903/125000)⟩, ⟨46, false, (93103/250000)⟩, ⟨67, true, (28349/250000)⟩, ⟨156, true, (148853/1000000)⟩, ⟨247, true, (32171/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [31, 48, 17, 58, 60, 6], ⟨157, true, (18607/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 50, 52, 58, 72, 71, 37], ⟨26, true, (137263/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [42, 27, 52, 55, 44, 26], ⟨269, false, (507273/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [43, 28, 53, 56, 12, 44], ⟨136, false, (263027/500000)⟩⟩, ⟨.polynomial 32, [9, 55], ⟨49, true, (356623/500000)⟩⟩, ⟨.polynomial 33, [13, 56], ⟨249, true, (149723/200000)⟩⟩, ⟨.polynomial 34, [26, 7, 58], ⟨14, true, (231043/500000)⟩⟩, ⟨.polynomial 36, [8, 12, 55], ⟨16, true, (345583/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (345583/1000000)⟩, ⟨14, true, (231043/500000)⟩, ⟨249, true, (149723/200000)⟩, ⟨49, true, (356623/500000)⟩, ⟨136, false, (263027/500000)⟩, ⟨269, false, (507273/1000000)⟩, ⟨26, true, (137263/1000000)⟩, ⟨157, true, (18607/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [13, 11, 30], ⟨69, true, (356049/1000000)⟩⟩, ⟨.polynomial 45, [16, 30, 61], ⟨124, true, (546651/1000000)⟩⟩, ⟨.polynomial 46, [28, 31, 9], ⟨125, true, (223871/500000)⟩⟩, ⟨.polynomial 47, [82, 77, 80, 6, 58], ⟨29, true, (119103/1000000)⟩⟩, ⟨.polynomial 2, [5, 62, 7, 65, 52], ⟨46, true, (225561/1000000)⟩⟩, ⟨.polynomial 3, [3, 63, 7, 66, 53], ⟨246, true, (248577/1000000)⟩⟩, ⟨.polynomial 5, [3, 73, 78, 74, 58], ⟨156, true, (148863/1000000)⟩⟩, ⟨.polynomial 6, [75, 63, 73, 0, 11], ⟨157, true, (9313/62500)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (9313/62500)⟩, ⟨156, true, (148863/1000000)⟩, ⟨246, true, (248577/1000000)⟩, ⟨46, true, (225561/1000000)⟩, ⟨29, true, (119103/1000000)⟩, ⟨125, true, (223871/500000)⟩, ⟨124, true, (546651/1000000)⟩, ⟨69, true, (356049/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [8, 66, 7, 69, 20], ⟨169, true, (175213/1000000)⟩⟩, ⟨.polynomial 48, [35, 28, 80, 73, 19], ⟨579, true, (167681/1000000)⟩⟩, ⟨.polynomial 40, [6, 30, 84, 12, 64], ⟨129, true, (67747/500000)⟩⟩, ⟨.polynomial 7, [7, 30, 14, 82, 61], ⟨79, true, (14907/125000)⟩⟩, ⟨.polynomial 41, [71, 34, 31, 84, 70, 38, 63], ⟨679, true, (3889/31250)⟩⟩, ⟨.polynomial 12, [14, 84, 33, 57, 87, 28, 67], ⟨127, true, (13287/100000)⟩⟩, ⟨.polynomial 42, [9, 85, 73, 10, 27, 16, 19], ⟨47, true, (115267/500000)⟩⟩, ⟨.polynomial 15, [39, 76, 82, 13, 87, 62, 61], ⟨236, true, (61563/250000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (61563/250000)⟩, ⟨47, true, (115267/500000)⟩, ⟨127, true, (13287/100000)⟩, ⟨679, true, (3889/31250)⟩, ⟨79, true, (14907/125000)⟩, ⟨129, true, (67747/500000)⟩, ⟨579, true, (167681/1000000)⟩, ⟨169, true, (175213/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨236, true, (61563/250000)⟩, ⟨47, true, (115267/500000)⟩, ⟨127, true, (13287/100000)⟩, ⟨679, true, (3889/31250)⟩, ⟨79, true, (14907/125000)⟩, ⟨129, true, (67747/500000)⟩, ⟨579, true, (167681/1000000)⟩, ⟨169, true, (175213/1000000)⟩, ⟨157, true, (9313/62500)⟩, ⟨156, true, (148863/1000000)⟩, ⟨246, true, (248577/1000000)⟩, ⟨29, true, (119103/1000000)⟩, ⟨16, true, (345583/1000000)⟩, ⟨249, true, (149723/200000)⟩, ⟨49, true, (356623/500000)⟩, ⟨136, false, (263027/500000)⟩, ⟨269, false, (507273/1000000)⟩, ⟨26, true, (137263/1000000)⟩, ⟨17, true, (139187/1000000)⟩, ⟨67, true, (28349/250000)⟩, ⟨267, true, (29753/200000)⟩, ⟨13, true, (76131/200000)⟩, ⟨479, true, (309429/1000000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 18, 19, 20, 21, 22, 25, 29, 32, 34, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [59, 22, 56, 13, 25, 43, 35], ⟨257, true, (83731/500000)⟩⟩, ⟨.polynomial 54, [58, 38, 29, 20, 22, 41, 37], ⟨367, true, (167469/1000000)⟩⟩, ⟨.polynomial 49, [58, 20, 10], ⟨15, true, (76239/200000)⟩⟩, ⟨.polynomial 21, [3, 56, 51], ⟨235, true, (108063/250000)⟩⟩, ⟨.polynomial 43, [3, 6, 12], ⟨125, true, (22467/50000)⟩⟩, ⟨.polynomial 44, [4, 57, 11], ⟨259, true, (428143/1000000)⟩⟩, ⟨.polynomial 24, [8, 26, 43], ⟨126, true, (74927/200000)⟩⟩, ⟨.polynomial 50, [27, 59, 10], ⟨269, true, (366213/1000000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (366213/1000000)⟩, ⟨126, true, (74927/200000)⟩, ⟨259, true, (428143/1000000)⟩, ⟨125, true, (22467/50000)⟩, ⟨235, true, (108063/250000)⟩, ⟨15, true, (76239/200000)⟩, ⟨367, true, (167469/1000000)⟩, ⟨257, true, (83731/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 27, [54, 50, 17], ⟨145, true, (334863/1000000)⟩⟩, ⟨.polynomial 28, [51, 48, 16], ⟨149, true, (361213/1000000)⟩⟩, ⟨.polynomial 29, [50, 49, 13], ⟨479, true, (19403/62500)⟩⟩, ⟨.polynomial 51, [8], ⟨13, true, (76239/200000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (665137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 21, 31, 69, 30, 66, 6], ⟨267, true, (149023/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [38, 17, 18, 33, 74, 24, 27], ⟨247, true, (322327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [48, 63, 68, 15, 10, 64], ⟨156, true, (9317/62500)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (9317/62500)⟩, ⟨247, true, (322327/1000000)⟩, ⟨267, true, (149023/1000000)⟩, ⟨134, false, (665137/1000000)⟩, ⟨13, true, (76239/200000)⟩, ⟨479, true, (19403/62500)⟩, ⟨149, true, (361213/1000000)⟩, ⟨145, true, (334863/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [48, 62, 69, 26, 41, 17, 72], ⟨67, true, (28371/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [48, 56, 9, 27, 77, 52], ⟨46, false, (370889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [49, 7, 70, 3, 29, 32], ⟨79, true, (119397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [50, 8, 71, 4, 50], ⟨247, false, (14431/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [36, 23, 72, 6, 78, 32, 75], ⟨17, true, (69653/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 62, 68, 72, 47, 48], ⟨457, false, (13543/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [37, 59, 20, 69, 71, 6], ⟨157, true, (37261/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 61, 63, 69, 83, 82, 48], ⟨26, true, (34317/250000)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (34317/250000)⟩, ⟨157, true, (37261/250000)⟩, ⟨457, false, (13543/31250)⟩, ⟨17, true, (69653/500000)⟩, ⟨247, false, (14431/31250)⟩, ⟨79, true, (119397/1000000)⟩, ⟨46, false, (370889/1000000)⟩, ⟨67, true, (28371/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [53, 31, 63, 66, 55, 29], ⟨269, false, (507137/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [54, 32, 64, 67, 12, 55], ⟨136, false, (525779/1000000)⟩⟩, ⟨.polynomial 32, [9, 66], ⟨49, true, (356667/500000)⟩⟩, ⟨.polynomial 33, [13, 67], ⟨249, true, (748873/1000000)⟩⟩, ⟨.polynomial 34, [29, 7, 69], ⟨14, true, (11571/25000)⟩⟩, ⟨.polynomial 36, [8, 12, 66], ⟨16, true, (34579/100000)⟩⟩, ⟨.polynomial 52, [13, 11, 33], ⟨69, true, (357329/1000000)⟩⟩, ⟨.polynomial 45, [16, 33, 72], ⟨124, true, (548197/1000000)⟩⟩]
def state34 : List Endpoint := [⟨124, true, (548197/1000000)⟩, ⟨69, true, (357329/1000000)⟩, ⟨16, true, (34579/100000)⟩, ⟨14, true, (11571/25000)⟩, ⟨249, true, (748873/1000000)⟩, ⟨49, true, (356667/500000)⟩, ⟨136, false, (525779/1000000)⟩, ⟨269, false, (507137/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨124, true, (548197/1000000)⟩, ⟨69, true, (357329/1000000)⟩, ⟨16, true, (34579/100000)⟩, ⟨14, true, (11571/25000)⟩, ⟨249, true, (748873/1000000)⟩, ⟨49, true, (356667/500000)⟩, ⟨136, false, (525779/1000000)⟩, ⟨269, false, (507137/1000000)⟩, ⟨26, true, (34317/250000)⟩, ⟨157, true, (37261/250000)⟩, ⟨17, true, (69653/500000)⟩, ⟨247, false, (14431/31250)⟩, ⟨46, false, (370889/1000000)⟩, ⟨67, true, (28371/250000)⟩, ⟨247, true, (322327/1000000)⟩, ⟨267, true, (149023/1000000)⟩, ⟨13, true, (76239/200000)⟩, ⟨479, true, (19403/62500)⟩, ⟨149, true, (361213/1000000)⟩, ⟨259, true, (428143/1000000)⟩, ⟨235, true, (108063/250000)⟩, ⟨257, true, (83731/500000)⟩, ⟨127, true, (13287/100000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 22, 26, 28, 31, 34, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [21, 22, 9], ⟨125, true, (14043/31250)⟩⟩, ⟨.polynomial 47, [61, 56, 59, 6, 37], ⟨29, true, (23823/200000)⟩⟩, ⟨.polynomial 2, [5, 41, 7, 44, 31], ⟨46, true, (112861/500000)⟩⟩, ⟨.polynomial 3, [3, 42, 7, 45, 32], ⟨246, true, (62231/250000)⟩⟩, ⟨.polynomial 5, [3, 52, 57, 53, 37], ⟨156, true, (149077/1000000)⟩⟩, ⟨.polynomial 6, [54, 42, 52, 0, 11], ⟨157, true, (149123/1000000)⟩⟩, ⟨.polynomial 53, [8, 45, 7, 48, 18], ⟨169, true, (88153/500000)⟩⟩, ⟨.polynomial 48, [28, 24, 59, 52, 18], ⟨579, true, (84383/500000)⟩⟩]
def state35 : List Endpoint := [⟨579, true, (84383/500000)⟩, ⟨169, true, (88153/500000)⟩, ⟨157, true, (149123/1000000)⟩, ⟨156, true, (149077/1000000)⟩, ⟨246, true, (62231/250000)⟩, ⟨46, true, (112861/500000)⟩, ⟨29, true, (23823/200000)⟩, ⟨125, true, (14043/31250)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [6, 26, 63, 12, 43], ⟨129, true, (135841/1000000)⟩⟩, ⟨.polynomial 7, [7, 26, 14, 61, 40], ⟨79, true, (11941/100000)⟩⟩, ⟨.polynomial 41, [50, 29, 27, 63, 49, 31, 42], ⟨679, true, (31253/250000)⟩⟩, ⟨.polynomial 12, [14, 63, 29, 36, 66, 25, 46], ⟨127, true, (133297/1000000)⟩⟩, ⟨.polynomial 42, [9, 64, 52, 10, 25, 16, 19], ⟨47, true, (46163/200000)⟩⟩, ⟨.polynomial 15, [33, 55, 61, 13, 66, 41, 40], ⟨236, true, (123341/500000)⟩⟩, ⟨.polynomial 17, [73, 31, 70, 18, 39, 57, 49], ⟨257, true, (10483/62500)⟩⟩, ⟨.polynomial 54, [72, 52, 43, 28, 31, 55, 51], ⟨367, true, (419/2500)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (419/2500)⟩, ⟨257, true, (10483/62500)⟩, ⟨236, true, (123341/500000)⟩, ⟨47, true, (46163/200000)⟩, ⟨127, true, (133297/1000000)⟩, ⟨679, true, (31253/250000)⟩, ⟨79, true, (11941/100000)⟩, ⟨129, true, (135841/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [72, 26, 10], ⟨15, true, (381429/1000000)⟩⟩, ⟨.polynomial 21, [3, 70, 65], ⟨235, true, (216341/500000)⟩⟩, ⟨.polynomial 43, [3, 6, 12], ⟨125, true, (112537/250000)⟩⟩, ⟨.polynomial 44, [4, 71, 11], ⟨259, true, (214747/500000)⟩⟩, ⟨.polynomial 24, [8, 35, 57], ⟨126, true, (9383/25000)⟩⟩, ⟨.polynomial 50, [36, 73, 10], ⟨269, true, (73407/200000)⟩⟩, ⟨.polynomial 27, [68, 64, 17], ⟨145, true, (335077/1000000)⟩⟩, ⟨.polynomial 28, [65, 62, 16], ⟨149, true, (181153/500000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (181153/500000)⟩, ⟨145, true, (335077/1000000)⟩, ⟨269, true, (73407/200000)⟩, ⟨126, true, (9383/25000)⟩, ⟨259, true, (214747/500000)⟩, ⟨125, true, (112537/250000)⟩, ⟨235, true, (216341/500000)⟩, ⟨15, true, (381429/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [64, 63, 13], ⟨479, true, (77753/250000)⟩⟩, ⟨.polynomial 51, [8], ⟨13, true, (381429/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨134, false, (664923/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 21, 37, 83, 35, 80, 6], ⟨267, true, (74571/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [52, 17, 18, 41, 88, 24, 32], ⟨247, true, (161299/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [62, 77, 82, 15, 10, 78], ⟨156, true, (149177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [62, 76, 83, 26, 55, 17, 86], ⟨67, true, (56761/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [62, 70, 9, 27, 91, 66], ⟨46, false, (370101/1000000)⟩⟩]
def state38 : List Endpoint := [⟨46, false, (370101/1000000)⟩, ⟨67, true, (56761/500000)⟩, ⟨156, true, (149177/1000000)⟩, ⟨247, true, (161299/500000)⟩, ⟨267, true, (74571/500000)⟩, ⟨134, false, (664923/1000000)⟩, ⟨13, true, (381429/1000000)⟩, ⟨479, true, (77753/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨46, false, (370101/1000000)⟩, ⟨67, true, (56761/500000)⟩, ⟨156, true, (149177/1000000)⟩, ⟨247, true, (161299/500000)⟩, ⟨267, true, (74571/500000)⟩, ⟨134, false, (664923/1000000)⟩, ⟨13, true, (381429/1000000)⟩, ⟨479, true, (77753/250000)⟩, ⟨149, true, (181153/500000)⟩, ⟨259, true, (214747/500000)⟩, ⟨235, true, (216341/500000)⟩, ⟨367, true, (419/2500)⟩, ⟨257, true, (10483/62500)⟩, ⟨47, true, (46163/200000)⟩, ⟨127, true, (133297/1000000)⟩, ⟨679, true, (31253/250000)⟩, ⟨129, true, (135841/1000000)⟩, ⟨169, true, (88153/500000)⟩, ⟨29, true, (23823/200000)⟩, ⟨16, true, (34579/100000)⟩, ⟨49, true, (356667/500000)⟩, ⟨136, false, (525779/1000000)⟩, ⟨269, false, (507137/1000000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 16, 17, 19, 20, 21, 23, 25, 30, 34, 37, 38, 39, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [31, 7, 52, 3, 18, 20], ⟨79, true, (1867/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [32, 8, 53, 4, 32], ⟨247, false, (115307/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [24, 17, 54, 6, 60, 21, 57], ⟨17, true, (139357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 44, 50, 54, 29, 30], ⟨457, false, (433341/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [25, 41, 15, 51, 53, 6], ⟨157, true, (149141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 43, 45, 51, 65, 64, 30], ⟨26, true, (137271/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [35, 23, 45, 48, 37, 22], ⟨269, false, (50707/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [36, 24, 46, 49, 12, 37], ⟨136, false, (525647/1000000)⟩⟩]
def state39 : List Endpoint := [⟨136, false, (525647/1000000)⟩, ⟨269, false, (50707/100000)⟩, ⟨26, true, (137271/1000000)⟩, ⟨157, true, (149141/1000000)⟩, ⟨457, false, (433341/1000000)⟩, ⟨17, true, (139357/1000000)⟩, ⟨247, false, (115307/250000)⟩, ⟨79, true, (1867/15625)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [9, 48], ⟨49, true, (178343/250000)⟩⟩, ⟨.polynomial 33, [13, 49], ⟨249, true, (11703/15625)⟩⟩, ⟨.polynomial 34, [23, 7, 51], ⟨14, true, (115793/250000)⟩⟩, ⟨.polynomial 36, [8, 12, 48], ⟨16, true, (345879/1000000)⟩⟩, ⟨.polynomial 52, [13, 11, 27], ⟨69, true, (179011/500000)⟩⟩, ⟨.polynomial 45, [16, 27, 54], ⟨124, true, (109779/200000)⟩⟩, ⟨.polynomial 46, [26, 28, 9], ⟨125, true, (225083/500000)⟩⟩, ⟨.polynomial 47, [75, 70, 73, 6, 51], ⟨29, true, (1489/12500)⟩⟩]
def state40 : List Endpoint := [⟨29, true, (1489/12500)⟩, ⟨125, true, (225083/500000)⟩, ⟨124, true, (109779/200000)⟩, ⟨69, true, (179011/500000)⟩, ⟨16, true, (345879/1000000)⟩, ⟨14, true, (115793/250000)⟩, ⟨249, true, (11703/15625)⟩, ⟨49, true, (178343/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 2, [5, 55, 7, 58, 45], ⟨46, true, (225793/1000000)⟩⟩, ⟨.polynomial 3, [3, 56, 7, 59, 46], ⟨246, true, (6227/25000)⟩⟩, ⟨.polynomial 5, [3, 66, 71, 67, 51], ⟨156, true, (7459/50000)⟩⟩, ⟨.polynomial 6, [68, 56, 66, 0, 11], ⟨157, true, (149179/1000000)⟩⟩, ⟨.polynomial 53, [8, 59, 7, 62, 20], ⟨169, true, (88439/500000)⟩⟩, ⟨.polynomial 48, [33, 28, 73, 66, 19], ⟨579, true, (169357/1000000)⟩⟩, ⟨.polynomial 40, [6, 30, 77, 12, 57], ⟨129, true, (68007/500000)⟩⟩, ⟨.polynomial 7, [7, 30, 14, 75, 54], ⟨79, true, (59747/500000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (59747/500000)⟩, ⟨129, true, (68007/500000)⟩, ⟨579, true, (169357/1000000)⟩, ⟨169, true, (88439/500000)⟩, ⟨157, true, (149179/1000000)⟩, ⟨156, true, (7459/50000)⟩, ⟨246, true, (6227/25000)⟩, ⟨46, true, (225793/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [64, 33, 31, 77, 63, 36, 56], ⟨679, true, (125313/1000000)⟩⟩, ⟨.polynomial 12, [14, 77, 33, 50, 80, 28, 60], ⟨127, true, (133501/1000000)⟩⟩, ⟨.polynomial 42, [9, 78, 66, 10, 27, 16, 19], ⟨47, true, (115471/500000)⟩⟩, ⟨.polynomial 15, [37, 69, 75, 13, 80, 55, 54], ⟨236, true, (61719/250000)⟩⟩, ⟨.polynomial 17, [87, 35, 84, 18, 53, 71, 63], ⟨257, true, (2623/15625)⟩⟩, ⟨.polynomial 54, [86, 66, 57, 30, 35, 69, 65], ⟨367, true, (167657/1000000)⟩⟩, ⟨.polynomial 21, [2, 83, 78], ⟨235, true, (108219/250000)⟩⟩, ⟨.polynomial 43, [2, 5, 11], ⟨125, true, (56319/125000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (56319/125000)⟩, ⟨235, true, (108219/250000)⟩, ⟨367, true, (167657/1000000)⟩, ⟨257, true, (2623/15625)⟩, ⟨236, true, (61719/250000)⟩, ⟨47, true, (115471/500000)⟩, ⟨127, true, (133501/1000000)⟩, ⟨679, true, (125313/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [3, 84, 10], ⟨259, true, (430229/1000000)⟩⟩, ⟨.polynomial 24, [7, 37, 70], ⟨126, true, (375643/1000000)⟩⟩, ⟨.polynomial 50, [38, 86, 9], ⟨269, true, (73491/200000)⟩⟩, ⟨.polynomial 27, [81, 77, 16], ⟨145, true, (16759/50000)⟩⟩, ⟨.polynomial 28, [78, 75, 15], ⟨149, true, (181439/500000)⟩⟩, ⟨.polynomial 29, [77, 76, 12], ⟨479, true, (311313/1000000)⟩⟩, ⟨.polynomial 30, [2], ⟨134, false, (33241/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 19, 36, 95, 33, 92, 5], ⟨267, true, (74599/500000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (74599/500000)⟩, ⟨134, false, (33241/50000)⟩, ⟨479, true, (311313/1000000)⟩, ⟨149, true, (181439/500000)⟩, ⟨145, true, (16759/50000)⟩, ⟨269, true, (73491/200000)⟩, ⟨126, true, (375643/1000000)⟩, ⟨259, true, (430229/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨267, true, (74599/500000)⟩, ⟨134, false, (33241/50000)⟩, ⟨479, true, (311313/1000000)⟩, ⟨149, true, (181439/500000)⟩, ⟨269, true, (73491/200000)⟩, ⟨259, true, (430229/1000000)⟩, ⟨125, true, (56319/125000)⟩, ⟨235, true, (108219/250000)⟩, ⟨367, true, (167657/1000000)⟩, ⟨257, true, (2623/15625)⟩, ⟨236, true, (61719/250000)⟩, ⟨47, true, (115471/500000)⟩, ⟨127, true, (133501/1000000)⟩, ⟨679, true, (125313/1000000)⟩, ⟨79, true, (59747/500000)⟩, ⟨129, true, (68007/500000)⟩, ⟨169, true, (88439/500000)⟩, ⟨246, true, (6227/25000)⟩, ⟨29, true, (1489/12500)⟩, ⟨16, true, (345879/1000000)⟩, ⟨249, true, (11703/15625)⟩, ⟨49, true, (178343/250000)⟩, ⟨136, false, (525647/1000000)⟩, ⟨269, false, (50707/100000)⟩, ⟨67, true, (56761/500000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (135891625517/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (48162940581/250000000000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 28, 30, 31, 32, 33, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [26, 13, 14, 24, 62, 17, 20], ⟨247, true, (322721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [36, 51, 56, 11, 7, 52], ⟨156, true, (14923/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [36, 50, 57, 19, 29, 13, 60], ⟨67, true, (5677/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [36, 44, 7, 20, 65, 40], ⟨46, false, (369699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [37, 6, 58, 3, 22, 25], ⟨79, true, (23907/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [28, 18, 59, 5, 65, 24, 62], ⟨17, true, (139379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [7, 49, 55, 59, 34, 35], ⟨457, false, (108331/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [29, 46, 15, 56, 58, 5], ⟨157, true, (37297/250000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (37297/250000)⟩, ⟨457, false, (108331/250000)⟩, ⟨17, true, (139379/1000000)⟩, ⟨79, true, (23907/200000)⟩, ⟨46, false, (369699/1000000)⟩, ⟨67, true, (5677/50000)⟩, ⟨156, true, (14923/100000)⟩, ⟨247, true, (322721/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [1, 48, 50, 56, 70, 69, 35], ⟨26, true, (17159/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [40, 25, 50, 53, 42, 24], ⟨269, false, (507037/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [41, 26, 51, 54, 11, 42], ⟨136, false, (32849/62500)⟩⟩, ⟨.polynomial 32, [8, 53], ⟨49, true, (71339/100000)⟩⟩, ⟨.polynomial 33, [12, 54], ⟨249, true, (93631/125000)⟩⟩, ⟨.polynomial 34, [24, 7, 56], ⟨14, true, (463321/1000000)⟩⟩, ⟨.polynomial 36, [8, 11, 53], ⟨16, true, (345919/1000000)⟩⟩, ⟨.polynomial 52, [12, 10, 28], ⟨69, true, (89597/250000)⟩⟩]
def state45 : List Endpoint := [⟨69, true, (89597/250000)⟩, ⟨16, true, (345919/1000000)⟩, ⟨14, true, (463321/1000000)⟩, ⟨249, true, (93631/125000)⟩, ⟨49, true, (71339/100000)⟩, ⟨136, false, (32849/62500)⟩, ⟨269, false, (507037/1000000)⟩, ⟨26, true, (17159/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [15, 28, 59], ⟨124, true, (274611/500000)⟩⟩, ⟨.polynomial 46, [26, 29, 9], ⟨125, true, (450561/1000000)⟩⟩, ⟨.polynomial 47, [80, 75, 78, 6, 56], ⟨29, true, (59561/500000)⟩⟩, ⟨.polynomial 2, [5, 60, 7, 63, 50], ⟨46, true, (9033/40000)⟩⟩, ⟨.polynomial 3, [3, 61, 7, 64, 51], ⟨246, true, (124577/500000)⟩⟩, ⟨.polynomial 5, [3, 71, 76, 72, 56], ⟨156, true, (149231/1000000)⟩⟩, ⟨.polynomial 6, [73, 61, 71, 0, 11], ⟨157, true, (74603/500000)⟩⟩, ⟨.polynomial 53, [8, 64, 7, 67, 19], ⟨169, true, (44293/250000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (44293/250000)⟩, ⟨157, true, (74603/500000)⟩, ⟨156, true, (149231/1000000)⟩, ⟨246, true, (124577/500000)⟩, ⟨46, true, (9033/40000)⟩, ⟨29, true, (59561/500000)⟩, ⟨125, true, (450561/1000000)⟩, ⟨124, true, (274611/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [5, 27, 81, 11, 61], ⟨129, true, (136103/1000000)⟩⟩, ⟨.polynomial 7, [6, 27, 13, 79, 58], ⟨79, true, (59769/500000)⟩⟩, ⟨.polynomial 41, [68, 31, 28, 81, 67, 35, 60], ⟨679, true, (31369/250000)⟩⟩, ⟨.polynomial 12, [13, 81, 30, 54, 84, 26, 64], ⟨127, true, (133603/1000000)⟩⟩, ⟨.polynomial 42, [8, 82, 70, 9, 25, 15, 18], ⟨47, true, (115501/500000)⟩⟩, ⟨.polynomial 15, [36, 73, 79, 12, 84, 59, 58], ⟨236, true, (49393/200000)⟩⟩, ⟨.polynomial 16, [91, 71, 85, 18, 21, 75, 63], ⟨56, true, (5607/50000)⟩⟩, ⟨.polynomial 17, [92, 33, 89, 18, 58, 76, 68], ⟨257, true, (41987/250000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (41987/250000)⟩, ⟨56, true, (5607/50000)⟩, ⟨236, true, (49393/200000)⟩, ⟨47, true, (115501/500000)⟩, ⟨127, true, (133603/1000000)⟩, ⟨679, true, (31369/250000)⟩, ⟨79, true, (59769/500000)⟩, ⟨129, true, (136103/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨257, true, (41987/250000)⟩, ⟨56, true, (5607/50000)⟩, ⟨236, true, (49393/200000)⟩, ⟨47, true, (115501/500000)⟩, ⟨127, true, (133603/1000000)⟩, ⟨679, true, (31369/250000)⟩, ⟨79, true, (59769/500000)⟩, ⟨129, true, (136103/1000000)⟩, ⟨169, true, (44293/250000)⟩, ⟨157, true, (74603/500000)⟩, ⟨156, true, (149231/1000000)⟩, ⟨246, true, (124577/500000)⟩, ⟨29, true, (59561/500000)⟩, ⟨16, true, (345919/1000000)⟩, ⟨249, true, (93631/125000)⟩, ⟨49, true, (71339/100000)⟩, ⟨269, false, (507037/1000000)⟩, ⟨26, true, (17159/125000)⟩, ⟨17, true, (139379/1000000)⟩, ⟨67, true, (5677/50000)⟩, ⟨267, true, (74599/500000)⟩, ⟨478, true, (83697/500000)⟩, ⟨69, false, (246613/500000)⟩, ⟨27, true, (12991/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨139, false, (302059752547/500000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨245, false, (168508848253/250000000000)⟩, ⟨235, false, (356641/500000)⟩, ⟨15, false, (146311414197/250000000000)⟩, ⟨49, false, (5183936271/6250000000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 19, 20, 22, 23, 26, 29, 32, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [3, 18, 38], ⟨14, true, (463381/1000000)⟩⟩, ⟨.polynomial 21, [3, 49, 45], ⟨235, true, (86593/200000)⟩⟩, ⟨.polynomial 43, [2, 6, 11], ⟨125, true, (450757/1000000)⟩⟩, ⟨.polynomial 24, [7, 23, 38], ⟨126, true, (375801/1000000)⟩⟩, ⟨.polynomial 50, [24, 51, 9], ⟨269, true, (183837/500000)⟩⟩, ⟨.polynomial 27, [47, 44, 15], ⟨145, true, (335231/1000000)⟩⟩, ⟨.polynomial 29, [43, 42, 11], ⟨479, true, (77869/250000)⟩⟩, ⟨.polynomial 30, [1], ⟨134, false, (664769/1000000)⟩⟩]
def state48 : List Endpoint := [⟨134, false, (664769/1000000)⟩, ⟨479, true, (77869/250000)⟩, ⟨145, true, (335231/1000000)⟩, ⟨269, true, (183837/500000)⟩, ⟨126, true, (375801/1000000)⟩, ⟨125, true, (450757/1000000)⟩, ⟨235, true, (86593/200000)⟩, ⟨14, true, (463381/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 17, 26, 59, 25, 56, 4], ⟨267, true, (74613/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [31, 14, 15, 28, 63, 20, 23], ⟨247, true, (16139/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 54, 58, 12, 7, 55], ⟨156, true, (149257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 53, 59, 22, 34, 14, 62], ⟨67, true, (28387/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [41, 48, 7, 23, 66, 45], ⟨46, false, (369489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [42, 6, 60, 3, 25, 28], ⟨79, true, (2989/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [43, 7, 61, 4, 43], ⟨247, false, (115191/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [31, 20, 62, 6, 68, 28, 65], ⟨17, true, (13939/100000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (13939/100000)⟩, ⟨247, false, (115191/250000)⟩, ⟨79, true, (2989/25000)⟩, ⟨46, false, (369489/1000000)⟩, ⟨67, true, (28387/250000)⟩, ⟨156, true, (149257/1000000)⟩, ⟨247, true, (16139/50000)⟩, ⟨267, true, (74613/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [43, 24, 52, 55, 15, 31], ⟨46, true, (225837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [44, 25, 53, 56, 46, 24], ⟨269, false, (25351/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [45, 26, 54, 57, 10, 46], ⟨136, false, (525553/1000000)⟩⟩, ⟨.polynomial 32, [7, 56], ⟨49, true, (356699/500000)⟩⟩, ⟨.polynomial 33, [11, 57], ⟨249, true, (187269/250000)⟩⟩, ⟨.polynomial 56, [4, 22, 63], ⟨45, true, (430977/1000000)⟩⟩, ⟨.polynomial 34, [25, 6, 60], ⟨14, true, (14481/31250)⟩⟩, ⟨.polynomial 36, [7, 11, 58], ⟨16, true, (172969/500000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (172969/500000)⟩, ⟨14, true, (14481/31250)⟩, ⟨45, true, (430977/1000000)⟩, ⟨249, true, (187269/250000)⟩, ⟨49, true, (356699/500000)⟩, ⟨136, false, (525553/1000000)⟩, ⟨269, false, (25351/50000)⟩, ⟨46, true, (225837/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨16, true, (172969/500000)⟩, ⟨14, true, (14481/31250)⟩, ⟨45, true, (430977/1000000)⟩, ⟨249, true, (187269/250000)⟩, ⟨49, true, (356699/500000)⟩, ⟨136, false, (525553/1000000)⟩, ⟨269, false, (25351/50000)⟩, ⟨17, true, (13939/100000)⟩, ⟨247, false, (115191/250000)⟩, ⟨79, true, (2989/25000)⟩, ⟨46, false, (369489/1000000)⟩, ⟨67, true, (28387/250000)⟩, ⟨156, true, (149257/1000000)⟩, ⟨247, true, (16139/50000)⟩, ⟨479, true, (77869/250000)⟩, ⟨235, true, (86593/200000)⟩, ⟨257, true, (41987/250000)⟩, ⟨127, true, (133603/1000000)⟩, ⟨679, true, (31369/250000)⟩, ⟨478, true, (83697/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (542217/1000000)⟩, ⟨134, true, (457783/1000000)⟩, ⟨149, false, (121148879397/250000000000)⟩, ⟨249, false, (21631/25000)⟩, ⟨14, false, (345057/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (37985380163/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (1066063729/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 22, 24, 28, 29, 45, 48, 49, 50, 51, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [11, 9, 18], ⟨69, true, (44823/125000)⟩⟩, ⟨.polynomial 45, [14, 18, 30], ⟨124, true, (549383/1000000)⟩⟩, ⟨.polynomial 57, [35, 32, 14], ⟨145, true, (335257/1000000)⟩⟩, ⟨.polynomial 47, [48, 44, 47, 7, 28], ⟨29, true, (119123/1000000)⟩⟩, ⟨.polynomial 58, [47, 35, 6, 41, 24], ⟨48, true, (223339/1000000)⟩⟩, ⟨.polynomial 2, [6, 32, 9, 35, 28], ⟨46, true, (2823/12500)⟩⟩, ⟨.polynomial 59, [28, 37, 43, 3, 26], ⟨148, true, (241021/1000000)⟩⟩, ⟨.polynomial 6, [43, 33, 41, 19, 12], ⟨157, true, (149219/1000000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (149219/1000000)⟩, ⟨148, true, (241021/1000000)⟩, ⟨46, true, (2823/12500)⟩, ⟨48, true, (223339/1000000)⟩, ⟨29, true, (119123/1000000)⟩, ⟨145, true, (335257/1000000)⟩, ⟨124, true, (549383/1000000)⟩, ⟨69, true, (44823/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [8, 35, 7, 38, 18], ⟨169, true, (177327/1000000)⟩⟩, ⟨.polynomial 48, [25, 23, 47, 41, 17], ⟨579, true, (33969/200000)⟩⟩, ⟨.polynomial 7, [6, 24, 14, 48, 34], ⟨79, true, (59781/500000)⟩⟩, ⟨.polynomial 42, [5, 49, 39, 7, 22, 14, 17], ⟨47, true, (231031/1000000)⟩⟩, ⟨.polynomial 15, [27, 42, 47, 10, 51, 34, 33], ⟨236, true, (7719/31250)⟩⟩, ⟨.polynomial 55, [1, 20, 42], ⟨14, true, (463421/1000000)⟩⟩, ⟨.polynomial 49, [56, 21, 6], ⟨15, true, (381609/1000000)⟩⟩, ⟨.polynomial 19, [57, 4, 5], ⟨59, true, (382407/1000000)⟩⟩]
def state52 : List Endpoint := [⟨59, true, (382407/1000000)⟩, ⟨15, true, (381609/1000000)⟩, ⟨14, true, (463421/1000000)⟩, ⟨236, true, (7719/31250)⟩, ⟨47, true, (231031/1000000)⟩, ⟨79, true, (59781/500000)⟩, ⟨579, true, (33969/200000)⟩, ⟨169, true, (177327/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨59, true, (382407/1000000)⟩, ⟨15, true, (381609/1000000)⟩, ⟨14, true, (463421/1000000)⟩, ⟨236, true, (7719/31250)⟩, ⟨169, true, (177327/1000000)⟩, ⟨148, true, (241021/1000000)⟩, ⟨48, true, (223339/1000000)⟩, ⟨145, true, (335257/1000000)⟩, ⟨16, true, (172969/500000)⟩, ⟨249, true, (187269/250000)⟩, ⟨49, true, (356699/500000)⟩, ⟨478, true, (83697/500000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 7, 9, 11, 13, 16, 19, 20, 35, 43, 44, 46, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 21, [3, 19, 15], ⟨235, true, (27063/62500)⟩⟩, ⟨.polynomial 28, [15, 13, 5], ⟨149, true, (363327/1000000)⟩⟩, ⟨.polynomial 51, [3], ⟨13, true, (381609/1000000)⟩⟩, ⟨.polynomial 30, [10], ⟨134, false, (664743/1000000)⟩⟩]
def state53 : List Endpoint := [⟨134, false, (664743/1000000)⟩, ⟨13, true, (381609/1000000)⟩, ⟨149, true, (363327/1000000)⟩, ⟨235, true, (27063/62500)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-381609/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-223339/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-356699/500000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-463421/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-382407/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-27063/62500),[])]
def factor10 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-187269/250000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((664743/1000000),[])]
def factor13 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-241021/1000000),[])]
def factor15 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((664743/1000000),[])]
def factor16 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-363327/1000000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-172969/500000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-83697/500000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,9,1,7) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[3, 8]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
def factor33 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-381609/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (381609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((381609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (223339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((223339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (356699/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((356699/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (463421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((463421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (382407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((382407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨235, true, (27063/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((27063/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (187269/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((187269/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (664743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((664743/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (241021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((241021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (335257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((335257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (363327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((363327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (172969/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((172969/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (83697/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((83697/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,9,1,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨15, true, (381609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((381609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((33631/250000),(32599/125000)), ((14819/100000),(405851/1000000)), ((645011/1000000),(836959/1000000)), ((436717/1000000),(704931/1000000)), ((645011/1000000),(836959/1000000)), ((597871/1000000),(47631/62500)), ((551167/1000000),(186453/250000)), ((115111/200000),(769039/1000000)), ((240323/1000000),(344839/1000000)), ((123321/250000),(598023/1000000)), ((206617/250000),1), ((33631/250000),(55369/125000)), ((14819/100000),(384839/1000000)), ((35959/40000),1)]

def box0 : Box := [((130383/1000000),(132139/500000)), ((134801/1000000),(431271/1000000)), ((289743/500000),(424021/500000)), ((214969/500000),(371091/500000)), ((289743/500000),(424021/500000)), ((148451/250000),(12817/15625)), ((492419/1000000),(188897/250000)), ((280931/500000),(808237/1000000)), ((227047/1000000),(382881/1000000)), ((118113/250000),(628969/1000000)), ((97093/125000),1), ((65087/500000),(518843/1000000)), ((3369/25000),(408301/1000000)), ((884149/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(130383/1000000)⟩, ⟨1,1,true,(134801/1000000)⟩, ⟨2,5,true,(580371/1000000)⟩, ⟨3,11,false,(518843/1000000)⟩, ⟨4,0,false,(132139/500000)⟩, ⟨4,13,true,(884149/1000000)⟩, ⟨5,5,true,(148451/250000)⟩, ⟨6,12,false,(408301/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((130383/1000000),(132139/500000)), ((134801/1000000),(207517/500000)), ((289743/500000),(211997/250000)), ((214969/500000),(358111/500000)), ((588663/1000000),(424021/500000)), ((148451/250000),(12817/15625)), ((492419/1000000),(188897/250000)), ((280931/500000),(808237/1000000)), ((227047/1000000),(382881/1000000)), ((118113/250000),(628969/1000000)), ((77867/100000),1), ((13039/100000),(518843/1000000)), ((134801/1000000),(202447/500000)), ((884149/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(134801/1000000)⟩, ⟨8,11,true,(13039/100000)⟩, ⟨9,1,false,(207517/500000)⟩, ⟨10,12,false,(202447/500000)⟩, ⟨11,2,false,(211997/250000)⟩, ⟨11,10,true,(77867/100000)⟩, ⟨12,3,false,(358111/500000)⟩, ⟨13,4,true,(588663/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((130383/1000000),(132139/500000)), ((134801/1000000),(207517/500000)), ((289743/500000),(211997/250000)), ((214969/500000),(714313/1000000)), ((588663/1000000),(424021/500000)), ((148451/250000),(77733/100000)), ((534723/1000000),(188897/250000)), ((281849/500000),(808237/1000000)), ((227801/1000000),(382881/1000000)), ((118113/250000),(628969/1000000)), ((77867/100000),1), ((13039/100000),(497749/1000000)), ((134801/1000000),(202447/500000)), ((445391/500000),1)]
def cutGroup2 : List Cut := [⟨14,11,false,(249117/500000)⟩, ⟨15,3,false,(714313/1000000)⟩, ⟨16,5,false,(77733/100000)⟩, ⟨16,13,true,(445391/500000)⟩, ⟨17,6,true,(534723/1000000)⟩, ⟨18,11,false,(497749/1000000)⟩, ⟨19,7,true,(281849/500000)⟩, ⟨20,8,true,(227801/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((163/1250),(132139/500000)), ((134801/1000000),(207517/500000)), ((588663/1000000),(211997/250000)), ((214969/500000),(714313/1000000)), ((588663/1000000),(211997/250000)), ((148451/250000),(77733/100000)), ((534723/1000000),(94379/125000)), ((281849/500000),(3907/5000)), ((227801/1000000),(379273/1000000)), ((473643/1000000),(628969/1000000)), ((77867/100000),1), ((163/1250),(497749/1000000)), ((134801/1000000),(202447/500000)), ((445391/500000),1)]
def cutGroup3 : List Cut := [⟨21,6,false,(94379/125000)⟩, ⟨22,7,false,(3907/5000)⟩, ⟨23,8,false,(379273/1000000)⟩, ⟨23,9,true,(473643/1000000)⟩, ⟨24,2,true,(588663/1000000)⟩, ⟨24,4,false,(211997/250000)⟩, ⟨25,0,true,(163/1250)⟩, ⟨26,11,true,(163/1250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((133433/1000000),(132139/500000)), ((28751/200000),(207517/500000)), ((588663/1000000),(84073/100000)), ((86891/200000),(714313/1000000)), ((588663/1000000),(84073/100000)), ((148451/250000),(77733/100000)), ((534723/1000000),(94379/125000)), ((281849/500000),(3907/5000)), ((227801/1000000),(379273/1000000)), ((473643/1000000),(611721/1000000)), ((77867/100000),1), ((163/1250),(244111/500000)), ((28751/200000),(202447/500000)), ((445391/500000),1)]
def cutGroup4 : List Cut := [⟨27,2,false,(84073/100000)⟩, ⟨27,11,false,(244111/500000)⟩, ⟨28,4,false,(84073/100000)⟩, ⟨29,12,true,(28751/200000)⟩, ⟨30,1,true,(28751/200000)⟩, ⟨31,3,true,(86891/200000)⟩, ⟨32,9,false,(611721/1000000)⟩, ⟨0,0,true,(133433/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((133433/1000000),(261779/1000000)), ((144433/1000000),(207517/500000)), ((118531/200000),(84073/100000)), ((86891/200000),(714313/1000000)), ((118531/200000),(84073/100000)), ((298427/500000),(77733/100000)), ((534723/1000000),(94379/125000)), ((281849/500000),(3907/5000)), ((227801/1000000),(379273/1000000)), ((473643/1000000),(611721/1000000)), ((77867/100000),1), ((133563/1000000),(244111/500000)), ((144433/1000000),(399441/1000000)), ((445391/500000),1)]
def cutGroup5 : List Cut := [⟨1,1,true,(144433/1000000)⟩, ⟨2,2,true,(118531/200000)⟩, ⟨4,0,false,(261779/1000000)⟩, ⟨5,5,true,(298427/500000)⟩, ⟨6,12,false,(399441/1000000)⟩, ⟨33,4,true,(118531/200000)⟩, ⟨7,12,true,(144433/1000000)⟩, ⟨8,11,true,(133563/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((133433/1000000),(261779/1000000)), ((144433/1000000),(203861/500000)), ((118531/200000),(839863/1000000)), ((86891/200000),(142281/200000)), ((148869/250000),(84073/100000)), ((298427/500000),(77733/100000)), ((534723/1000000),(94379/125000)), ((281849/500000),(3907/5000)), ((227801/1000000),(379273/1000000)), ((473643/1000000),(611721/1000000)), ((159803/200000),1), ((133563/1000000),(241817/500000)), ((144433/1000000),(389547/1000000)), ((445391/500000),1)]
def cutGroup6 : List Cut := [⟨9,1,false,(203861/500000)⟩, ⟨10,12,false,(389547/1000000)⟩, ⟨11,2,false,(839863/1000000)⟩, ⟨11,10,true,(159803/200000)⟩, ⟨11,11,false,(243003/500000)⟩, ⟨12,3,false,(142281/200000)⟩, ⟨13,4,true,(148869/250000)⟩, ⟨14,11,false,(241817/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((133433/1000000),(261779/1000000)), ((144433/1000000),(203861/500000)), ((118531/200000),(839863/1000000)), ((86891/200000),(355431/500000)), ((148869/250000),(84073/100000)), ((298427/500000),(382857/500000)), ((273563/500000),(747541/1000000)), ((283661/500000),(386509/500000)), ((237433/1000000),(379273/1000000)), ((473643/1000000),(611721/1000000)), ((159803/200000),1), ((133563/1000000),(241817/500000)), ((144433/1000000),(389547/1000000)), ((448459/500000),1)]
def cutGroup7 : List Cut := [⟨15,3,false,(355431/500000)⟩, ⟨16,5,false,(382857/500000)⟩, ⟨16,13,true,(448459/500000)⟩, ⟨17,6,true,(273563/500000)⟩, ⟨19,7,true,(283661/500000)⟩, ⟨20,8,true,(237433/1000000)⟩, ⟨21,6,false,(747541/1000000)⟩, ⟨22,7,false,(386509/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((13373/100000),(261779/1000000)), ((144433/1000000),(203861/500000)), ((624627/1000000),(838859/1000000)), ((86891/200000),(355431/500000)), ((624627/1000000),(839863/1000000)), ((298427/500000),(382857/500000)), ((273563/500000),(747541/1000000)), ((283661/500000),(386509/500000)), ((237433/1000000),(89177/250000)), ((24439/50000),(611721/1000000)), ((159803/200000),1), ((13373/100000),(241817/500000)), ((144433/1000000),(389547/1000000)), ((448459/500000),1)]
def cutGroup8 : List Cut := [⟨23,4,true,(624627/1000000)⟩, ⟨23,8,false,(89177/250000)⟩, ⟨23,9,true,(24439/50000)⟩, ⟨24,2,true,(624627/1000000)⟩, ⟨24,4,false,(839863/1000000)⟩, ⟨25,0,true,(13373/100000)⟩, ⟨26,11,true,(13373/100000)⟩, ⟨27,2,false,(838859/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2689/20000),(261779/1000000)), ((147323/1000000),(203861/500000)), ((624627/1000000),(838859/1000000)), ((436187/1000000),(355431/500000)), ((624627/1000000),(838859/1000000)), ((298427/500000),(382857/500000)), ((273563/500000),(747541/1000000)), ((283661/500000),(386509/500000)), ((237433/1000000),(89177/250000)), ((24439/50000),(300563/500000)), ((159803/200000),1), ((13373/100000),(463109/1000000)), ((29431/200000),(389547/1000000)), ((448459/500000),1)]
def cutGroup9 : List Cut := [⟨27,11,false,(463109/1000000)⟩, ⟨28,4,false,(838859/1000000)⟩, ⟨29,12,true,(29431/200000)⟩, ⟨30,1,true,(29431/200000)⟩, ⟨31,3,true,(436187/1000000)⟩, ⟨32,9,false,(300563/500000)⟩, ⟨0,0,true,(2689/20000)⟩, ⟨1,1,true,(147323/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((2689/20000),(32599/125000)), ((147323/1000000),(405851/1000000)), ((624627/1000000),(104831/125000)), ((436187/1000000),(355431/500000)), ((624627/1000000),(838859/1000000)), ((597871/1000000),(382857/500000)), ((273563/500000),(747541/1000000)), ((283661/500000),(386509/500000)), ((237433/1000000),(89177/250000)), ((24439/50000),(300563/500000)), ((206617/250000),1), ((134483/1000000),(463109/1000000)), ((147323/1000000),(384839/1000000)), ((448459/500000),1)]
def cutGroup10 : List Cut := [⟨4,0,false,(32599/125000)⟩, ⟨5,5,true,(597871/1000000)⟩, ⟨7,12,true,(147323/1000000)⟩, ⟨8,11,true,(134483/1000000)⟩, ⟨9,1,false,(405851/1000000)⟩, ⟨10,12,false,(384839/1000000)⟩, ⟨11,2,false,(104831/125000)⟩, ⟨11,10,true,(206617/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((2689/20000),(32599/125000)), ((147323/1000000),(405851/1000000)), ((624627/1000000),(104831/125000)), ((436187/1000000),(704931/1000000)), ((624627/1000000),(838859/1000000)), ((597871/1000000),(47631/62500)), ((551167/1000000),(186453/250000)), ((115111/200000),(769039/1000000)), ((240323/1000000),(89177/250000)), ((24439/50000),(300563/500000)), ((206617/250000),1), ((134483/1000000),(463109/1000000)), ((147323/1000000),(384839/1000000)), ((35959/40000),1)]
def cutGroup11 : List Cut := [⟨12,3,false,(704931/1000000)⟩, ⟨16,5,false,(47631/62500)⟩, ⟨16,13,true,(35959/40000)⟩, ⟨17,6,true,(551167/1000000)⟩, ⟨19,7,true,(115111/200000)⟩, ⟨20,8,true,(240323/1000000)⟩, ⟨21,6,false,(186453/250000)⟩, ⟨22,7,false,(769039/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((33631/250000),(32599/125000)), ((147323/1000000),(405851/1000000)), ((645011/1000000),(836959/1000000)), ((436187/1000000),(704931/1000000)), ((645011/1000000),(104831/125000)), ((597871/1000000),(47631/62500)), ((551167/1000000),(186453/250000)), ((115111/200000),(769039/1000000)), ((240323/1000000),(344839/1000000)), ((123321/250000),(300563/500000)), ((206617/250000),1), ((33631/250000),(463109/1000000)), ((147323/1000000),(384839/1000000)), ((35959/40000),1)]
def cutGroup12 : List Cut := [⟨23,4,true,(645011/1000000)⟩, ⟨23,8,false,(344839/1000000)⟩, ⟨23,9,true,(123321/250000)⟩, ⟨24,2,true,(645011/1000000)⟩, ⟨24,4,false,(104831/125000)⟩, ⟨25,0,true,(33631/250000)⟩, ⟨26,11,true,(33631/250000)⟩, ⟨27,2,false,(836959/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨27,11,false,(55369/125000)⟩, ⟨28,4,false,(836959/1000000)⟩, ⟨29,12,true,(14819/100000)⟩, ⟨30,1,true,(14819/100000)⟩, ⟨31,3,true,(436717/1000000)⟩, ⟨32,9,false,(598023/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (4,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (4,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-346765541657/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-53158553307/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((54041229393/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-31071108291/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19519017791/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2020801969/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-17245307617/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-281560267821/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-12106212541/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-320469794541/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18512894499/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-91501812563/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-3568225319/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-53922803629/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-75043/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((27862092103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,1,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-82725674839/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((45331356099/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-48030350549/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((1329919869/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-53800595957/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (7,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb22 := (Bracket.fact (5,0,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (232073672103/500000000000)⟩, ⟨145, false, (268504145343/500000000000)⟩, ⟨139, false, (14166239087/25000000000)⟩, ⟨136, false, (147289991091/250000000000)⟩, ⟨135, false, (836959/1000000)⟩, ⟨259, false, (688769/1000000)⟩, ⟨249, false, (85181/100000)⟩, ⟨247, false, (94400117199/200000000000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨235, false, (688769/1000000)⟩, ⟨59, false, (149028259761/250000000000)⟩, ⟨15, false, (131313008387/250000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨14, false, (156893/250000)⟩, ⟨45, false, (670558190877/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (14041492173/125000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨347, true, (73835671671/250000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (532876421/4000000000)⟩, ⟨126, true, (320469794541/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (445224868091/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (281560267821/1000000000000)⟩, ⟨124, true, (266233243973/500000000000)⟩, ⟨236, true, (688248669/5000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (337079/1000000)⟩, ⟨45, true, (367481866699/1000000000000)⟩, ⟨37, true, (53158553307/250000000000)⟩, ⟨35, true, (645011/1000000)⟩, ⟨29, true, (532876421/4000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (69750786699/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (53756087051/250000000000)⟩, ⟨24, true, (17930598067/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (232073672103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((232073672103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (268504145343/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((268504145343/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (14166239087/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((14166239087/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (147289991091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((147289991091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (836959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((836959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (688769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((688769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (85181/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((85181/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (94400117199/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((94400117199/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (634839823343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((634839823343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (688769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((688769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (149028259761/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((149028259761/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (131313008387/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((131313008387/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (82069401933/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((82069401933/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (156893/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((156893/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (670558190877/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((670558190877/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,7) true (14041492173/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 7 false
              [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((-14041492173/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (73835671671/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-73835671671/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (532876421/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-532876421/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (320469794541/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-320469794541/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (445224868091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-445224868091/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (281560267821/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-281560267821/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (266233243973/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-266233243973/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (688248669/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-688248669/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (337079/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-337079/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (367481866699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-367481866699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (53158553307/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-53158553307/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (645011/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-645011/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (532876421/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-532876421/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (69750786699/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-69750786699/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (53756087051/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-53756087051/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (17930598067/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-17930598067/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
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
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(-1,[29, 479]), (-1,[49, 279]), (1,[79, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(1,[247, 59]), (-1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (1,[169, 245]), (-1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (1,[479]), (-1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (-1,[(0,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (-1,[(2,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 7 0 1 6 9
def clause : Clause := [[(-1,[16, 279]), (-1,[169, 27]), (1,[69, 127]), (-1,[19, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 9 0 4 6 7
def clause : Clause := [[(-1,[46, 279]), (-1,[467, 29]), (-1,[67, 249]), (1,[47, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(-1,[67, 149]), (1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(1,[46, 169]), (-1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(-1,[27, 479]), (-1,[47, 279]), (1,[79, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(-1,[26, 567]), (1,[56, 267]), (-1,[67, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(1,[47, 679]), (-1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 2 4 7 9
def clause : Clause := [[(1,[247, 69]), (-1,[479, 26]), (-1,[279, 46]), (-1,[249, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(-1,[16]), (1,[69]), (1,[19]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [[(-1,[46, 79]), (1,[47, 69]), (-1,[49, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (-1,[249, 67]), (1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,4,7,9⟩
def clause : Clause := [[(1,[46, 679]), (-1,[67, 469]), (-1,[69, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [41, 36, 29], ⟨235, true, (323649/1000000)⟩⟩, ⟨.polynomial 1, [32, 29, 22], ⟨134, true, (240671/500000)⟩⟩, ⟨.polynomial 2, [30, 29, 17], ⟨136, true, (298331/1000000)⟩⟩, ⟨.polynomial 3, [3, 25, 21], ⟨169, false, (69537/250000)⟩⟩, ⟨.polynomial 4, [44, 22, 42, 26, 4], ⟨246, true, (245743/1000000)⟩⟩, ⟨.polynomial 5, [59, 34, 54, 41, 14], ⟨56, true, (29031/250000)⟩⟩, ⟨.polynomial 6, [43, 35, 42, 36, 15], ⟨156, true, (76911/500000)⟩⟩, ⟨.polynomial 7, [37, 22, 35, 0, 10], ⟨157, true, (13383/100000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (13383/100000)⟩, ⟨156, true, (76911/500000)⟩, ⟨56, true, (29031/250000)⟩, ⟨246, true, (245743/1000000)⟩, ⟨169, false, (69537/250000)⟩, ⟨136, true, (298331/1000000)⟩, ⟨134, true, (240671/500000)⟩, ⟨235, true, (323649/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 25, 53, 40, 14], ⟨79, true, (29851/250000)⟩⟩, ⟨.polynomial 9, [26, 63, 41, 56, 47, 53, 16], ⟨59, true, (42031/125000)⟩⟩, ⟨.polynomial 10, [7, 54, 25, 59, 38, 4, 21], ⟨367, true, (93793/500000)⟩⟩, ⟨.polynomial 11, [30, 1, 28, 5, 29, 55, 25], ⟨679, true, (13481/125000)⟩⟩, ⟨.polynomial 12, [51, 55, 29, 65, 44, 58, 18], ⟨17, true, (98003/1000000)⟩⟩, ⟨.polynomial 13, [35, 48, 31, 50, 33, 49, 21], ⟨169, true, (73483/500000)⟩⟩, ⟨.polynomial 14, [61, 46, 38, 64, 58, 52, 19], ⟨47, true, (24661/125000)⟩⟩, ⟨.polynomial 15, [59, 35, 6, 41, 5, 36, 28], ⟨579, true, (144257/1000000)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (144257/1000000)⟩, ⟨47, true, (24661/125000)⟩, ⟨169, true, (73483/500000)⟩, ⟨17, true, (98003/1000000)⟩, ⟨679, true, (13481/125000)⟩, ⟨367, true, (93793/500000)⟩, ⟨59, true, (42031/125000)⟩, ⟨79, true, (29851/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 38, 45, 56, 52, 14, 17], ⟨236, true, (231623/1000000)⟩⟩, ⟨.polynomial 17, [71, 34, 61, 55, 68, 40, 29], ⟨257, true, (4057/25000)⟩⟩, ⟨.polynomial 18, [5, 60, 33], ⟨16, true, (284003/1000000)⟩⟩, ⟨.polynomial 19, [2, 55, 48], ⟨235, true, (417623/1000000)⟩⟩, ⟨.polynomial 20, [15, 56, 45], ⟨245, true, (431743/1000000)⟩⟩, ⟨.polynomial 21, [16, 27, 39], ⟨269, false, (513067/1000000)⟩⟩, ⟨.polynomial 22, [4, 54, 6], ⟨259, true, (399537/1000000)⟩⟩, ⟨.polynomial 23, [52, 12, 39], ⟨357, true, (186793/500000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (186793/500000)⟩, ⟨259, true, (399537/1000000)⟩, ⟨269, false, (513067/1000000)⟩, ⟨245, true, (431743/1000000)⟩, ⟨235, true, (417623/1000000)⟩, ⟨16, true, (284003/1000000)⟩, ⟨257, true, (4057/25000)⟩, ⟨236, true, (231623/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [52, 13, 39], ⟨136, true, (186793/500000)⟩⟩, ⟨.polynomial 25, [50, 47, 18], ⟨145, true, (169911/500000)⟩⟩, ⟨.polynomial 26, [48, 44, 12], ⟨149, true, (166483/500000)⟩⟩, ⟨.polynomial 27, [46, 45, 15], ⟨479, true, (36731/125000)⟩⟩, ⟨.polynomial 28, [2], ⟨134, false, (330089/500000)⟩⟩, ⟨.polynomial 28, [27], ⟨145, false, (259329/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 22, 17, 74, 82, 66, 64], ⟨267, true, (145123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 15, 22, 75, 86, 10, 69], ⟨247, true, (310167/1000000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (310167/1000000)⟩, ⟨267, true, (145123/1000000)⟩, ⟨145, false, (259329/500000)⟩, ⟨134, false, (330089/500000)⟩, ⟨479, true, (36731/125000)⟩, ⟨149, true, (166483/500000)⟩, ⟨145, true, (169911/500000)⟩, ⟨136, true, (186793/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [41, 61, 68, 15, 83, 80, 76], ⟨67, true, (109153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [39, 5, 65, 1, 83, 78], ⟨79, true, (60863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 5,9, false⟩, [40, 6, 66, 2, 11, 57], ⟨579, true, (147981/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 23, 67, 4, 88, 16, 78], ⟨17, true, (127621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 57, 64, 67, 66, 10], ⟨157, true, (29127/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [41, 30, 12, 66, 93, 91, 90], ⟨26, true, (73733/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 1, 66, 14, 94, 92, 91], ⟨27, true, (53279/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,9, false⟩, [39, 25, 57, 61, 51, 82], ⟨69, false, (23659/50000)⟩⟩]
def state4 : List Endpoint := [⟨69, false, (23659/50000)⟩, ⟨27, true, (53279/500000)⟩, ⟨26, true, (73733/500000)⟩, ⟨157, true, (29127/200000)⟩, ⟨17, true, (127621/1000000)⟩, ⟨579, true, (147981/1000000)⟩, ⟨79, true, (60863/500000)⟩, ⟨67, true, (109153/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨69, false, (23659/50000)⟩, ⟨27, true, (53279/500000)⟩, ⟨26, true, (73733/500000)⟩, ⟨17, true, (127621/1000000)⟩, ⟨579, true, (147981/1000000)⟩, ⟨79, true, (60863/500000)⟩, ⟨67, true, (109153/1000000)⟩, ⟨267, true, (145123/1000000)⟩, ⟨145, false, (259329/500000)⟩, ⟨134, false, (330089/500000)⟩, ⟨479, true, (36731/125000)⟩, ⟨149, true, (166483/500000)⟩, ⟨136, true, (186793/500000)⟩, ⟨235, true, (417623/1000000)⟩, ⟨257, true, (4057/25000)⟩, ⟨47, true, (24661/125000)⟩, ⟨169, true, (73483/500000)⟩, ⟨679, true, (13481/125000)⟩, ⟨156, true, (76911/500000)⟩, ⟨56, true, (29031/250000)⟩, ⟨169, false, (69537/250000)⟩, ⟨134, true, (240671/500000)⟩, ⟨149, false, (232073672103/500000000000)⟩, ⟨139, false, (14166239087/25000000000)⟩, ⟨135, false, (836959/1000000)⟩, ⟨249, false, (85181/100000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨235, false, (688769/1000000)⟩, ⟨15, false, (131313008387/250000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨14, false, (156893/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (532876421/4000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (445224868091/1000000000000)⟩, ⟨124, true, (266233243973/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (645011/1000000)⟩, ⟨29, true, (532876421/4000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (53756087051/250000000000)⟩, ⟨24, true, (17930598067/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 20, 22, 25, 26, 28, 33, 34, 36, 38, 40, 42, 44, 46, 48, 49, 51, 52, 53, 55, 56, 58, 59, 61, 62, 63, 65, 68, 69, 70, 72, 73, 76, 77, 80, 83, 84, 89, 90, 93, 94, 95, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [22, 16, 33, 36, 25, 43], ⟨269, false, (60471/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [23, 17, 34, 37, 10, 24], ⟨136, false, (12729/25000)⟩⟩, ⟨.polynomial 29, [8, 36], ⟨49, true, (709003/1000000)⟩⟩, ⟨.polynomial 30, [10, 37], ⟨249, true, (744973/1000000)⟩⟩, ⟨.polynomial 31, [19, 7, 39], ⟨14, true, (417909/1000000)⟩⟩, ⟨.polynomial 32, [8, 11, 36], ⟨16, true, (164887/500000)⟩⟩, ⟨.polynomial 33, [12, 11, 23], ⟨69, true, (338727/1000000)⟩⟩, ⟨.polynomial 34, [21, 49, 11], ⟨259, true, (403261/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (403261/1000000)⟩, ⟨69, true, (338727/1000000)⟩, ⟨16, true, (164887/500000)⟩, ⟨14, true, (417909/1000000)⟩, ⟨249, true, (744973/1000000)⟩, ⟨49, true, (709003/1000000)⟩, ⟨136, false, (12729/25000)⟩, ⟨269, false, (60471/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [3, 41, 5, 44, 30], ⟨46, true, (56449/250000)⟩⟩, ⟨.polynomial 4, [55, 42, 5, 45, 31], ⟨246, true, (255957/1000000)⟩⟩, ⟨.polynomial 7, [51, 41, 49, 28, 8], ⟨157, true, (154857/1000000)⟩⟩, ⟨.polynomial 36, [61, 22, 58, 7, 40], ⟨129, true, (34617/250000)⟩⟩, ⟨.polynomial 8, [62, 22, 9, 54, 37], ⟨79, true, (30841/250000)⟩⟩, ⟨.polynomial 10, [25, 61, 44, 62, 52, 32, 41], ⟨367, true, (200911/1000000)⟩⟩, ⟨.polynomial 13, [50, 6, 47, 59, 25, 58, 40], ⟨169, true, (6923/40000)⟩⟩, ⟨.polynomial 37, [9, 57, 0, 16, 62, 22, 15], ⟨127, true, (132313/1000000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (132313/1000000)⟩, ⟨169, true, (6923/40000)⟩, ⟨367, true, (200911/1000000)⟩, ⟨79, true, (30841/250000)⟩, ⟨129, true, (34617/250000)⟩, ⟨157, true, (154857/1000000)⟩, ⟨246, true, (255957/1000000)⟩, ⟨46, true, (56449/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [7, 58, 50, 66, 22, 12, 15], ⟨47, true, (118553/500000)⟩⟩, ⟨.polynomial 39, [23, 28, 4, 53, 10, 52, 47], ⟨679, true, (126389/1000000)⟩⟩, ⟨.polynomial 16, [31, 54, 58, 64, 62, 39, 26], ⟨236, true, (64167/250000)⟩⟩, ⟨.polynomial 40, [71, 52, 63, 16, 21, 56, 44], ⟨56, true, (14623/125000)⟩⟩, ⟨.polynomial 17, [72, 30, 68, 16, 21, 57, 49], ⟨257, true, (173483/1000000)⟩⟩, ⟨.polynomial 19, [2, 65, 61], ⟨235, true, (110667/250000)⟩⟩, ⟨.polynomial 41, [1, 6, 11], ⟨125, true, (460653/1000000)⟩⟩, ⟨.polynomial 42, [7, 30, 54], ⟨126, true, (92609/250000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (92609/250000)⟩, ⟨125, true, (460653/1000000)⟩, ⟨235, true, (110667/250000)⟩, ⟨257, true, (173483/1000000)⟩, ⟨56, true, (14623/125000)⟩, ⟨236, true, (64167/250000)⟩, ⟨679, true, (126389/1000000)⟩, ⟨47, true, (118553/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [31, 66, 6], ⟨269, true, (11391/31250)⟩⟩, ⟨.polynomial 24, [64, 11, 56], ⟨136, true, (386911/1000000)⟩⟩, ⟨.polynomial 26, [62, 59, 11], ⟨149, true, (14363/40000)⟩⟩, ⟨.polynomial 27, [61, 60, 9], ⟨479, true, (312389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 17, 31, 76, 30, 72, 4], ⟨267, true, (7909/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [29, 11, 16, 35, 82, 19, 25], ⟨247, true, (329777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [57, 70, 74, 11, 7, 71], ⟨156, true, (31181/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [57, 69, 75, 21, 32, 14, 79], ⟨67, true, (1814/15625)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (1814/15625)⟩, ⟨156, true, (31181/200000)⟩, ⟨247, true, (329777/1000000)⟩, ⟨267, true, (7909/50000)⟩, ⟨479, true, (312389/1000000)⟩, ⟨149, true, (14363/40000)⟩, ⟨136, true, (386911/1000000)⟩, ⟨269, true, (11391/31250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [57, 65, 7, 22, 85, 61], ⟨46, false, (360319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [58, 5, 75, 3, 83, 30], ⟨79, true, (15783/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [33, 16, 76, 5, 85, 28, 81], ⟨17, true, (138517/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [59, 4, 9, 75, 89, 87, 86], ⟨26, true, (149409/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [34, 67, 22, 75, 77, 5], ⟨157, true, (77619/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [59, 22, 70, 73, 62, 25], ⟨269, false, (120679/250000)⟩⟩, ⟨.polynomial 29, [6, 72], ⟨49, true, (357973/500000)⟩⟩, ⟨.polynomial 30, [10, 73], ⟨249, true, (75803/100000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (75803/100000)⟩, ⟨49, true, (357973/500000)⟩, ⟨269, false, (120679/250000)⟩, ⟨157, true, (77619/500000)⟩, ⟨26, true, (149409/1000000)⟩, ⟨17, true, (138517/1000000)⟩, ⟨79, true, (15783/125000)⟩, ⟨46, false, (360319/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨249, true, (75803/100000)⟩, ⟨49, true, (357973/500000)⟩, ⟨269, false, (120679/250000)⟩, ⟨157, true, (77619/500000)⟩, ⟨26, true, (149409/1000000)⟩, ⟨17, true, (138517/1000000)⟩, ⟨79, true, (15783/125000)⟩, ⟨46, false, (360319/1000000)⟩, ⟨67, true, (1814/15625)⟩, ⟨247, true, (329777/1000000)⟩, ⟨267, true, (7909/50000)⟩, ⟨479, true, (312389/1000000)⟩, ⟨149, true, (14363/40000)⟩, ⟨136, true, (386911/1000000)⟩, ⟨235, true, (110667/250000)⟩, ⟨257, true, (173483/1000000)⟩, ⟨56, true, (14623/125000)⟩, ⟨679, true, (126389/1000000)⟩, ⟨127, true, (132313/1000000)⟩, ⟨136, false, (12729/25000)⟩, ⟨69, false, (23659/50000)⟩, ⟨27, true, (53279/500000)⟩, ⟨145, false, (259329/500000)⟩, ⟨169, false, (69537/250000)⟩, ⟨134, true, (240671/500000)⟩, ⟨149, false, (232073672103/500000000000)⟩, ⟨139, false, (14166239087/25000000000)⟩, ⟨135, false, (836959/1000000)⟩, ⟨249, false, (85181/100000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨235, false, (688769/1000000)⟩, ⟨15, false, (131313008387/250000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨14, false, (156893/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (645011/1000000)⟩, ⟨29, true, (532876421/4000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (53756087051/250000000000)⟩, ⟨24, true, (17930598067/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 38, 40, 41, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 94] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 32, [5, 8, 34], ⟨16, true, (347613/1000000)⟩⟩, ⟨.polynomial 33, [9, 7, 18], ⟨69, true, (368749/1000000)⟩⟩, ⟨.polynomial 44, [11, 20, 40], ⟨124, true, (55509/100000)⟩⟩, ⟨.polynomial 45, [18, 21, 6], ⟨125, true, (230517/500000)⟩⟩, ⟨.polynomial 4, [1, 40, 4, 43, 29], ⟨246, true, (131553/500000)⟩⟩, ⟨.polynomial 6, [1, 48, 51, 49, 35], ⟨156, true, (38989/250000)⟩⟩, ⟨.polynomial 7, [50, 40, 48, 0, 25], ⟨157, true, (155247/1000000)⟩⟩, ⟨.polynomial 46, [6, 43, 5, 46, 30], ⟨46, true, (119759/500000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (119759/500000)⟩, ⟨157, true, (155247/1000000)⟩, ⟨156, true, (38989/250000)⟩, ⟨246, true, (131553/500000)⟩, ⟨125, true, (230517/500000)⟩, ⟨124, true, (55509/100000)⟩, ⟨69, true, (368749/1000000)⟩, ⟨16, true, (347613/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 46, [7, 44, 6, 47, 15], ⟨169, true, (2889/15625)⟩⟩, ⟨.polynomial 36, [59, 21, 56, 9, 41], ⟨129, true, (28837/200000)⟩⟩, ⟨.polynomial 8, [60, 21, 11, 55, 38], ⟨79, true, (63511/500000)⟩⟩, ⟨.polynomial 10, [24, 59, 45, 60, 53, 27, 42], ⟨367, true, (101711/500000)⟩⟩, ⟨.polynomial 37, [11, 57, 3, 33, 59, 22, 32], ⟨127, true, (141047/1000000)⟩⟩, ⟨.polynomial 38, [5, 58, 50, 63, 21, 13, 15], ⟨47, true, (127061/500000)⟩⟩, ⟨.polynomial 39, [22, 26, 3, 53, 12, 52, 47], ⟨679, true, (69947/500000)⟩⟩, ⟨.polynomial 16, [29, 54, 58, 12, 61, 39, 37], ⟨236, true, (53043/200000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (53043/200000)⟩, ⟨679, true, (69947/500000)⟩, ⟨47, true, (127061/500000)⟩, ⟨127, true, (141047/1000000)⟩, ⟨367, true, (101711/500000)⟩, ⟨79, true, (63511/500000)⟩, ⟨129, true, (28837/200000)⟩, ⟨169, true, (2889/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 40, [68, 52, 62, 17, 20, 56, 44], ⟨56, true, (23591/200000)⟩⟩, ⟨.polynomial 17, [69, 28, 65, 17, 38, 57, 49], ⟨257, true, (8991/50000)⟩⟩, ⟨.polynomial 19, [2, 64, 61], ⟨235, true, (90243/200000)⟩⟩, ⟨.polynomial 41, [1, 6, 12], ⟨125, true, (238057/500000)⟩⟩, ⟨.polynomial 42, [7, 30, 54], ⟨126, true, (392227/1000000)⟩⟩, ⟨.polynomial 43, [31, 66, 6], ⟨269, true, (195537/500000)⟩⟩, ⟨.polynomial 24, [64, 10, 56], ⟨136, true, (194711/500000)⟩⟩, ⟨.polynomial 25, [64, 62, 17], ⟨145, true, (85489/250000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (85489/250000)⟩, ⟨136, true, (194711/500000)⟩, ⟨269, true, (195537/500000)⟩, ⟨126, true, (392227/1000000)⟩, ⟨125, true, (238057/500000)⟩, ⟨235, true, (90243/200000)⟩, ⟨257, true, (8991/50000)⟩, ⟨56, true, (23591/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [63, 60, 15], ⟨149, true, (23181/62500)⟩⟩, ⟨.polynomial 27, [62, 61, 10], ⟨479, true, (162947/500000)⟩⟩, ⟨.polynomial 28, [2], ⟨134, false, (164511/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 20, 32, 75, 31, 73, 6], ⟨267, true, (162653/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [48, 13, 17, 36, 81, 23, 28], ⟨247, true, (343793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [59, 72, 75, 13, 9, 73], ⟨156, true, (19749/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [59, 71, 76, 25, 51, 16, 78], ⟨67, true, (118589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [59, 67, 9, 26, 84, 63], ⟨46, false, (334727/1000000)⟩⟩]
def state13 : List Endpoint := [⟨46, false, (334727/1000000)⟩, ⟨67, true, (118589/1000000)⟩, ⟨156, true, (19749/125000)⟩, ⟨247, true, (343793/1000000)⟩, ⟨267, true, (162653/1000000)⟩, ⟨134, false, (164511/250000)⟩, ⟨479, true, (162947/500000)⟩, ⟨149, true, (23181/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, true⟩, [60, 68, 10, 27, 22, 7], ⟨169, true, (186023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [61, 7, 78, 4, 83, 34], ⟨79, true, (64567/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [62, 8, 79, 5, 62], ⟨247, false, (108229/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [37, 20, 80, 7, 86, 34, 82], ⟨17, true, (142053/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [63, 6, 13, 79, 90, 88, 87], ⟨26, true, (5991/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [56, 71, 25, 79, 81, 7], ⟨157, true, (155619/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [63, 5, 74, 77, 66, 28], ⟨269, false, (481571/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [64, 6, 75, 78, 12, 65], ⟨136, false, (507881/1000000)⟩⟩]
def state14 : List Endpoint := [⟨136, false, (507881/1000000)⟩, ⟨269, false, (481571/1000000)⟩, ⟨157, true, (155619/1000000)⟩, ⟨26, true, (5991/40000)⟩, ⟨17, true, (142053/1000000)⟩, ⟨247, false, (108229/250000)⟩, ⟨79, true, (64567/500000)⟩, ⟨169, true, (186023/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨136, false, (507881/1000000)⟩, ⟨269, false, (481571/1000000)⟩, ⟨157, true, (155619/1000000)⟩, ⟨26, true, (5991/40000)⟩, ⟨17, true, (142053/1000000)⟩, ⟨247, false, (108229/250000)⟩, ⟨79, true, (64567/500000)⟩, ⟨169, true, (186023/1000000)⟩, ⟨46, false, (334727/1000000)⟩, ⟨67, true, (118589/1000000)⟩, ⟨247, true, (343793/1000000)⟩, ⟨267, true, (162653/1000000)⟩, ⟨479, true, (162947/500000)⟩, ⟨136, true, (194711/500000)⟩, ⟨235, true, (90243/200000)⟩, ⟨257, true, (8991/50000)⟩, ⟨56, true, (23591/200000)⟩, ⟨679, true, (69947/500000)⟩, ⟨47, true, (127061/500000)⟩, ⟨127, true, (141047/1000000)⟩, ⟨69, false, (23659/50000)⟩, ⟨27, true, (53279/500000)⟩, ⟨145, false, (259329/500000)⟩, ⟨169, false, (69537/250000)⟩, ⟨134, true, (240671/500000)⟩, ⟨149, false, (232073672103/500000000000)⟩, ⟨139, false, (14166239087/25000000000)⟩, ⟨135, false, (836959/1000000)⟩, ⟨249, false, (85181/100000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨235, false, (688769/1000000)⟩, ⟨15, false, (131313008387/250000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨14, false, (156893/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (645011/1000000)⟩, ⟨29, true, (532876421/4000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (53756087051/250000000000)⟩, ⟨24, true, (17930598067/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 21, 22, 23, 25, 26, 27, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [4, 9, 34], ⟨16, true, (176821/500000)⟩⟩, ⟨.polynomial 33, [10, 7, 18], ⟨69, true, (387617/1000000)⟩⟩, ⟨.polynomial 44, [12, 21, 40], ⟨124, true, (7223/12500)⟩⟩, ⟨.polynomial 47, [13, 48, 15], ⟨249, true, (762687/1000000)⟩⟩, ⟨.polynomial 45, [19, 23, 6], ⟨125, true, (238243/500000)⟩⟩, ⟨.polynomial 3, [44, 41, 12], ⟨149, true, (372023/1000000)⟩⟩, ⟨.polynomial 4, [3, 42, 2, 45, 31], ⟨246, true, (268597/1000000)⟩⟩, ⟨.polynomial 6, [2, 50, 53, 51, 37], ⟨156, true, (158043/1000000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (158043/1000000)⟩, ⟨246, true, (268597/1000000)⟩, ⟨149, true, (372023/1000000)⟩, ⟨125, true, (238243/500000)⟩, ⟨249, true, (762687/1000000)⟩, ⟨124, true, (7223/12500)⟩, ⟨69, true, (387617/1000000)⟩, ⟨16, true, (176821/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 7, [52, 42, 50, 0, 8], ⟨157, true, (7801/50000)⟩⟩, ⟨.polynomial 46, [8, 45, 7, 48, 32], ⟨46, true, (247843/1000000)⟩⟩, ⟨.polynomial 46, [9, 46, 8, 49, 18], ⟨169, true, (4119/20000)⟩⟩, ⟨.polynomial 48, [32, 23, 29, 56, 16], ⟨79, true, (67403/500000)⟩⟩, ⟨.polynomial 36, [62, 6, 59, 8, 44], ⟨129, true, (29363/200000)⟩⟩, ⟨.polynomial 10, [26, 61, 47, 62, 55, 29, 44], ⟨367, true, (204039/1000000)⟩⟩, ⟨.polynomial 37, [13, 59, 3, 35, 61, 25, 34], ⟨127, true, (36963/250000)⟩⟩, ⟨.polynomial 38, [5, 60, 52, 65, 24, 11, 16], ⟨47, true, (65351/250000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (65351/250000)⟩, ⟨127, true, (36963/250000)⟩, ⟨367, true, (204039/1000000)⟩, ⟨129, true, (29363/200000)⟩, ⟨79, true, (67403/500000)⟩, ⟨169, true, (4119/20000)⟩, ⟨46, true, (247843/1000000)⟩, ⟨157, true, (7801/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [25, 10, 4, 55, 14, 54, 49], ⟨679, true, (147717/1000000)⟩⟩, ⟨.polynomial 16, [31, 56, 60, 14, 63, 41, 39], ⟨236, true, (270827/1000000)⟩⟩, ⟨.polynomial 17, [70, 30, 66, 14, 39, 58, 50], ⟨257, true, (91943/500000)⟩⟩, ⟨.polynomial 49, [28, 7, 2], ⟨69, true, (50139/125000)⟩⟩, ⟨.polynomial 19, [2, 66, 63], ⟨235, true, (456827/1000000)⟩⟩, ⟨.polynomial 41, [2, 6, 12], ⟨125, true, (243879/500000)⟩⟩, ⟨.polynomial 42, [7, 33, 56], ⟨126, true, (80701/200000)⟩⟩, ⟨.polynomial 43, [34, 68, 6], ⟨269, true, (40337/100000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (40337/100000)⟩, ⟨126, true, (80701/200000)⟩, ⟨125, true, (243879/500000)⟩, ⟨235, true, (456827/1000000)⟩, ⟨69, true, (50139/125000)⟩, ⟨257, true, (91943/500000)⟩, ⟨236, true, (270827/1000000)⟩, ⟨679, true, (147717/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [66, 10, 58], ⟨136, true, (390039/1000000)⟩⟩, ⟨.polynomial 25, [66, 64, 17], ⟨145, true, (344043/1000000)⟩⟩, ⟨.polynomial 27, [63, 62, 9], ⟨479, true, (333717/1000000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (655957/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 19, 32, 76, 31, 74, 5], ⟨267, true, (164841/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [49, 12, 17, 38, 82, 22, 25], ⟨247, true, (43869/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [60, 73, 76, 12, 8, 74], ⟨156, true, (31913/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [60, 72, 77, 24, 52, 15, 79], ⟨67, true, (14957/125000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (14957/125000)⟩, ⟨156, true, (31913/200000)⟩, ⟨247, true, (43869/125000)⟩, ⟨267, true, (164841/1000000)⟩, ⟨134, false, (655957/1000000)⟩, ⟨479, true, (333717/1000000)⟩, ⟨145, true, (344043/1000000)⟩, ⟨136, true, (390039/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [60, 68, 8, 25, 85, 64], ⟨46, false, (1009/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [61, 6, 78, 3, 86, 65], ⟨47, false, (169659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [62, 7, 79, 4, 62], ⟨247, false, (425093/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [36, 18, 80, 6, 86, 34, 82], ⟨17, true, (71667/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [63, 5, 11, 79, 90, 88, 87], ⟨26, true, (29973/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [37, 71, 23, 79, 81, 6], ⟨157, true, (156299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,7, false⟩, [63, 27, 74, 77, 3, 23, 83], ⟨267, false, (41297/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,9, false⟩, [64, 28, 75, 78, 67, 26], ⟨269, false, (120261/250000)⟩⟩]
def state19 : List Endpoint := [⟨269, false, (120261/250000)⟩, ⟨267, false, (41297/200000)⟩, ⟨157, true, (156299/1000000)⟩, ⟨26, true, (29973/200000)⟩, ⟨17, true, (71667/500000)⟩, ⟨247, false, (425093/1000000)⟩, ⟨47, false, (169659/500000)⟩, ⟨46, false, (1009/3125)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨269, false, (120261/250000)⟩, ⟨267, false, (41297/200000)⟩, ⟨157, true, (156299/1000000)⟩, ⟨26, true, (29973/200000)⟩, ⟨17, true, (71667/500000)⟩, ⟨247, false, (425093/1000000)⟩, ⟨47, false, (169659/500000)⟩, ⟨46, false, (1009/3125)⟩, ⟨67, true, (14957/125000)⟩, ⟨247, true, (43869/125000)⟩, ⟨267, true, (164841/1000000)⟩, ⟨134, false, (655957/1000000)⟩, ⟨479, true, (333717/1000000)⟩, ⟨136, true, (390039/1000000)⟩, ⟨235, true, (456827/1000000)⟩, ⟨69, true, (50139/125000)⟩, ⟨257, true, (91943/500000)⟩, ⟨679, true, (147717/1000000)⟩, ⟨47, true, (65351/250000)⟩, ⟨127, true, (36963/250000)⟩, ⟨79, true, (67403/500000)⟩, ⟨169, true, (4119/20000)⟩, ⟨46, true, (247843/1000000)⟩, ⟨69, false, (23659/50000)⟩, ⟨27, true, (53279/500000)⟩, ⟨145, false, (259329/500000)⟩, ⟨169, false, (69537/250000)⟩, ⟨134, true, (240671/500000)⟩, ⟨149, false, (232073672103/500000000000)⟩, ⟨139, false, (14166239087/25000000000)⟩, ⟨135, false, (836959/1000000)⟩, ⟨249, false, (85181/100000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨235, false, (688769/1000000)⟩, ⟨15, false, (131313008387/250000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨14, false, (156893/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (645011/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (53756087051/250000000000)⟩, ⟨24, true, (17930598067/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 19, 20, 21, 23, 24, 25, 28, 29, 30, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [28, 21, 39, 42, 11, 29], ⟨136, false, (506631/1000000)⟩⟩, ⟨.polynomial 50, [23, 16, 40], ⟨49, true, (148391/200000)⟩⟩, ⟨.polynomial 32, [6, 10, 39], ⟨16, true, (35599/100000)⟩⟩, ⟨.polynomial 33, [11, 23, 20], ⟨69, true, (402179/1000000)⟩⟩, ⟨.polynomial 44, [13, 23, 45], ⟨124, true, (147951/250000)⟩⟩, ⟨.polynomial 47, [14, 53, 17], ⟨249, true, (777669/1000000)⟩⟩, ⟨.polynomial 45, [22, 25, 8], ⟨125, true, (488037/1000000)⟩⟩, ⟨.polynomial 51, [62, 57, 60, 5, 43], ⟨29, true, (136521/1000000)⟩⟩]
def state20 : List Endpoint := [⟨29, true, (136521/1000000)⟩, ⟨125, true, (488037/1000000)⟩, ⟨249, true, (777669/1000000)⟩, ⟨124, true, (147951/250000)⟩, ⟨69, true, (402179/1000000)⟩, ⟨16, true, (35599/100000)⟩, ⟨49, true, (148391/200000)⟩, ⟨136, false, (506631/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [3, 47, 2, 50, 36], ⟨246, true, (274397/1000000)⟩⟩, ⟨.polynomial 6, [2, 55, 58, 56, 42], ⟨156, true, (79801/500000)⟩⟩, ⟨.polynomial 7, [57, 47, 55, 0, 9], ⟨157, true, (156691/1000000)⟩⟩, ⟨.polynomial 52, [14, 49, 19, 60, 12], ⟨56, true, (121391/1000000)⟩⟩, ⟨.polynomial 46, [9, 51, 8, 54, 38], ⟨46, true, (253497/1000000)⟩⟩, ⟨.polynomial 46, [10, 52, 9, 55, 20], ⟨169, true, (218377/1000000)⟩⟩, ⟨.polynomial 48, [38, 26, 32, 62, 19], ⟨79, true, (140841/1000000)⟩⟩, ⟨.polynomial 53, [23, 27, 0, 55, 21], ⟨679, true, (78141/500000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (78141/500000)⟩, ⟨79, true, (140841/1000000)⟩, ⟨169, true, (218377/1000000)⟩, ⟨46, true, (253497/1000000)⟩, ⟨56, true, (121391/1000000)⟩, ⟨157, true, (156691/1000000)⟩, ⟨156, true, (79801/500000)⟩, ⟨246, true, (274397/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 10, [29, 67, 53, 68, 61, 4, 50], ⟨367, true, (51189/250000)⟩⟩, ⟨.polynomial 54, [29, 20, 65, 4, 11, 25, 40], ⟨247, true, (352171/1000000)⟩⟩, ⟨.polynomial 37, [15, 66, 4, 42, 68, 28, 41], ⟨127, true, (75771/500000)⟩⟩, ⟨.polynomial 38, [6, 67, 59, 11, 27, 13, 19], ⟨47, true, (268841/1000000)⟩⟩, ⟨.polynomial 16, [34, 62, 66, 15, 69, 47, 45], ⟨236, true, (274337/1000000)⟩⟩, ⟨.polynomial 17, [75, 33, 72, 15, 45, 64, 56], ⟨257, true, (93817/500000)⟩⟩, ⟨.polynomial 55, [19, 45, 8], ⟨19, true, (101187/1000000)⟩⟩, ⟨.polynomial 49, [31, 8, 7], ⟨69, true, (416779/1000000)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (416779/1000000)⟩, ⟨19, true, (101187/1000000)⟩, ⟨257, true, (93817/500000)⟩, ⟨236, true, (274337/1000000)⟩, ⟨47, true, (268841/1000000)⟩, ⟨127, true, (75771/500000)⟩, ⟨247, true, (352171/1000000)⟩, ⟨367, true, (51189/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨69, true, (416779/1000000)⟩, ⟨19, true, (101187/1000000)⟩, ⟨257, true, (93817/500000)⟩, ⟨236, true, (274337/1000000)⟩, ⟨47, true, (268841/1000000)⟩, ⟨127, true, (75771/500000)⟩, ⟨247, true, (352171/1000000)⟩, ⟨367, true, (51189/250000)⟩, ⟨679, true, (78141/500000)⟩, ⟨79, true, (140841/1000000)⟩, ⟨169, true, (218377/1000000)⟩, ⟨46, true, (253497/1000000)⟩, ⟨157, true, (156691/1000000)⟩, ⟨246, true, (274397/1000000)⟩, ⟨29, true, (136521/1000000)⟩, ⟨16, true, (35599/100000)⟩, ⟨26, true, (29973/200000)⟩, ⟨17, true, (71667/500000)⟩, ⟨67, true, (14957/125000)⟩, ⟨267, true, (164841/1000000)⟩, ⟨479, true, (333717/1000000)⟩, ⟨69, false, (23659/50000)⟩, ⟨27, true, (53279/500000)⟩, ⟨169, false, (69537/250000)⟩, ⟨149, false, (232073672103/500000000000)⟩, ⟨135, false, (836959/1000000)⟩, ⟨249, false, (85181/100000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨235, false, (688769/1000000)⟩, ⟨15, false, (131313008387/250000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨14, false, (156893/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (53756087051/250000000000)⟩, ⟨24, true, (17930598067/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 21, 27, 28, 32, 34, 36, 47, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [6, 41, 20], ⟨249, true, (97361/125000)⟩⟩, ⟨.polynomial 41, [3, 6, 13], ⟨125, true, (495867/1000000)⟩⟩, ⟨.polynomial 42, [7, 21, 34], ⟨126, true, (409383/1000000)⟩⟩, ⟨.polynomial 24, [41, 10, 35], ⟨136, true, (97689/250000)⟩⟩, ⟨.polynomial 27, [38, 37, 12], ⟨479, true, (171141/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [35, 38, 5, 16, 35], ⟨46, false, (77729/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [36, 39, 6, 17, 20, 32], ⟨269, false, (238353/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 19, 24, 50, 23, 49, 4], ⟨267, true, (165981/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (165981/1000000)⟩, ⟨269, false, (238353/500000)⟩, ⟨46, false, (77729/250000)⟩, ⟨479, true, (171141/500000)⟩, ⟨136, true, (97689/250000)⟩, ⟨126, true, (409383/1000000)⟩, ⟨125, true, (495867/1000000)⟩, ⟨249, true, (97361/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [29, 16, 17, 26, 54, 21, 7], ⟨247, true, (359229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [37, 48, 51, 12, 7, 49], ⟨156, true, (8033/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [37, 47, 52, 23, 32, 14, 53], ⟨67, true, (24149/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [37, 6, 52, 2, 57, 41], ⟨47, false, (329263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [38, 7, 53, 3, 38], ⟨247, false, (26033/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 21, 54, 5, 57, 28, 14], ⟨17, true, (36789/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [39, 4, 10, 53, 61, 59, 58], ⟨26, true, (14997/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,9, false⟩, [39, 25, 48, 51, 45, 16], ⟨69, false, (471539/1000000)⟩⟩]
def state24 : List Endpoint := [⟨69, false, (471539/1000000)⟩, ⟨26, true, (14997/100000)⟩, ⟨17, true, (36789/250000)⟩, ⟨247, false, (26033/62500)⟩, ⟨47, false, (329263/1000000)⟩, ⟨67, true, (24149/200000)⟩, ⟨156, true, (8033/50000)⟩, ⟨247, true, (359229/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [27, 16, 49], ⟨49, true, (190819/250000)⟩⟩, ⟨.polynomial 32, [3, 6, 49], ⟨16, true, (360901/1000000)⟩⟩, ⟨.polynomial 33, [7, 27, 26], ⟨69, true, (104467/250000)⟩⟩, ⟨.polynomial 44, [10, 24, 54], ⟨124, true, (603771/1000000)⟩⟩, ⟨.polynomial 47, [11, 61, 15], ⟨249, true, (794511/1000000)⟩⟩, ⟨.polynomial 51, [67, 22, 65, 4, 52], ⟨29, true, (7101/50000)⟩⟩, ⟨.polynomial 57, [33, 31, 5, 11, 6], ⟨47, true, (67791/250000)⟩⟩, ⟨.polynomial 4, [3, 56, 2, 59, 47], ⟨246, true, (28017/100000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (28017/100000)⟩, ⟨47, true, (67791/250000)⟩, ⟨29, true, (7101/50000)⟩, ⟨249, true, (794511/1000000)⟩, ⟨124, true, (603771/1000000)⟩, ⟨69, true, (104467/250000)⟩, ⟨16, true, (360901/1000000)⟩, ⟨49, true, (190819/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨246, true, (28017/100000)⟩, ⟨47, true, (67791/250000)⟩, ⟨29, true, (7101/50000)⟩, ⟨249, true, (794511/1000000)⟩, ⟨69, true, (104467/250000)⟩, ⟨16, true, (360901/1000000)⟩, ⟨69, false, (471539/1000000)⟩, ⟨26, true, (14997/100000)⟩, ⟨247, false, (26033/62500)⟩, ⟨47, false, (329263/1000000)⟩, ⟨67, true, (24149/200000)⟩, ⟨46, false, (77729/250000)⟩, ⟨479, true, (171141/500000)⟩, ⟨27, true, (53279/500000)⟩, ⟨169, false, (69537/250000)⟩, ⟨249, false, (85181/100000)⟩, ⟨245, false, (634839823343/1000000000000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (17930598067/100000000000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 18, 19, 46, 47, 50, 51, 54, 56, 57, 58, 60, 61, 65, 66, 67, 68, 70] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [5, 19, 4, 21, 14], ⟨46, true, (8137/31250)⟩⟩, ⟨.polynomial 46, [6, 20, 5, 22, 12], ⟨169, true, (116471/500000)⟩⟩, ⟨.polynomial 48, [15, 14, 3, 25, 10], ⟨79, true, (37027/250000)⟩⟩, ⟨.polynomial 53, [13, 15, 0, 23, 12], ⟨679, true, (20919/125000)⟩⟩, ⟨.polynomial 54, [16, 11, 27, 3, 7, 14, 10], ⟨247, true, (181831/500000)⟩⟩, ⟨.polynomial 58, [32, 1, 8, 15, 7, 25, 22], ⟨267, true, (169549/1000000)⟩⟩, ⟨.polynomial 59, [5, 23, 25], ⟨69, false, (467311/1000000)⟩⟩, ⟨.polynomial 59, [6, 11, 26], ⟨49, true, (192813/250000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (192813/250000)⟩, ⟨69, false, (467311/1000000)⟩, ⟨267, true, (169549/1000000)⟩, ⟨247, true, (181831/500000)⟩, ⟨679, true, (20919/125000)⟩, ⟨79, true, (37027/250000)⟩, ⟨169, true, (116471/500000)⟩, ⟨46, true, (8137/31250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [13, 1, 6], ⟨19, true, (31633/250000)⟩⟩, ⟨.polynomial 49, [19, 6, 5], ⟨69, true, (87241/200000)⟩⟩, ⟨.polynomial 56, [5, 33, 22], ⟨249, true, (24967/31250)⟩⟩, ⟨.polynomial 27, [31, 30, 7], ⟨479, true, (44169/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,4, true⟩, [29, 31, 2, 11, 29], ⟨46, false, (29149/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [30, 32, 3, 12, 15, 28], ⟨269, false, (93787/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,4, false⟩, [7, 10, 11, 24, 13, 6], ⟨47, true, (281803/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,4, false⟩, [8, 11, 12, 25, 42, 15, 4], ⟨247, true, (371377/1000000)⟩⟩]
def state27 : List Endpoint := [⟨247, true, (371377/1000000)⟩, ⟨47, true, (281803/1000000)⟩, ⟨269, false, (93787/200000)⟩, ⟨46, false, (29149/100000)⟩, ⟨479, true, (44169/125000)⟩, ⟨249, true, (24967/31250)⟩, ⟨69, true, (87241/200000)⟩, ⟨19, true, (31633/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [32, 38, 40, 16, 29, 1, 41], ⟨67, true, (30661/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [32, 5, 40, 1, 44, 34], ⟨47, false, (316267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [33, 6, 41, 2, 33], ⟨247, false, (202729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [34, 7, 42, 3, 34], ⟨479, false, (387433/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 16, 43, 14, 46, 25, 11], ⟨17, true, (79127/500000)⟩⟩, ⟨.barycentric ⟨(4,9,7), 6, 2,7, false⟩, [1, 17, 40, 41, 2, 44], ⟨267, false, (188481/1000000)⟩⟩, ⟨.polynomial 32, [1, 5, 40], ⟨16, true, (186949/500000)⟩⟩, ⟨.polynomial 33, [6, 20, 19], ⟨69, true, (54763/125000)⟩⟩]
def state28 : List Endpoint := [⟨69, true, (54763/125000)⟩, ⟨16, true, (186949/500000)⟩, ⟨267, false, (188481/1000000)⟩, ⟨17, true, (79127/500000)⟩, ⟨479, false, (387433/1000000)⟩, ⟨247, false, (202729/500000)⟩, ⟨47, false, (316267/1000000)⟩, ⟨67, true, (30661/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨69, true, (54763/125000)⟩, ⟨16, true, (186949/500000)⟩, ⟨267, false, (188481/1000000)⟩, ⟨47, false, (316267/1000000)⟩, ⟨67, true, (30661/250000)⟩, ⟨46, false, (29149/100000)⟩, ⟨479, true, (44169/125000)⟩, ⟨27, true, (53279/500000)⟩, ⟨169, false, (69537/250000)⟩, ⟨49, false, (82069401933/100000000000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 6, 7, 11, 12, 37, 38, 41, 43, 44, 45, 47] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [1, 10, 0, 12, 8], ⟨46, true, (33937/125000)⟩⟩, ⟨.polynomial 60, [5, 11, 1, 12, 6], ⟨679, true, (89453/500000)⟩⟩, ⟨.polynomial 61, [9, 0, 6, 15, 4], ⟨79, true, (161659/1000000)⟩⟩, ⟨.polynomial 53, [7, 9, 0, 14, 6], ⟨679, true, (184561/1000000)⟩⟩, ⟨.polynomial 59, [3, 13, 14], ⟨69, false, (456199/1000000)⟩⟩, ⟨.polynomial 49, [0, 2, 1], ⟨67, false, (109979/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, false, (109979/1000000)⟩, ⟨69, false, (456199/1000000)⟩, ⟨679, true, (184561/1000000)⟩, ⟨79, true, (161659/1000000)⟩, ⟨679, true, (89453/500000)⟩, ⟨46, true, (33937/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 10) (u := 0) (low := (30661/250000)) (high := (109979/1000000))
    hstate29 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9))) : False := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hEHP hAQS hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
  exact Stage2.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpppmm
