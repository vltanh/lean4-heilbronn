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

/-! The scalar contradiction of the EF/HA route Rmpmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpppmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,8,1) false, Bracket.fact (6,8,9) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (4,6,9) true] ++ base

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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (4,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) true hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,9) false
    exact h
  let tb19 := (Bracket.fact (6,8,9) false) :: tb18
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
  have hf22 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb23 := (Bracket.fact (5,2,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨457, false, (445281989881/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨134, false, (409386788277/500000000000)⟩, ⟨345, false, (436507/1000000)⟩, ⟨259, false, (73223/100000)⟩, ⟨125, false, (80484819659/100000000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨39, false, (5069688591/6250000000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨25, false, (31415447751/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (214096605287/1000000000000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (92366841867/250000000000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (112126051341/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (811389316701/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((811389316701/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (57483187979/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((57483187979/125000000000))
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
    cap_seed hs (3,5,9) true (73223/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((73223/100000))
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
    cap_seed hs (3,4,1) true (409386788277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((409386788277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (436507/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((436507/1000000))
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
    cap_seed hs (2,5,1) true (80484819659/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((80484819659/100000000000))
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
    cap_seed hs (2,4,1) true (430499627073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((430499627073/500000000000))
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
    cap_seed hs (2,3,9) true (73223/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((73223/100000))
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
    cap_seed hs (0,4,1) true (373023/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((373023/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5069688591/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5069688591/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (319638559401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((319638559401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (856887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((856887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (31415447751/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((31415447751/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (214096605287/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-214096605287/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (92366841867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-92366841867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (31152644511/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-31152644511/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(1,[46, 359]), (-1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(1,[146, 359]), (-1,[169, 345]), (-1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 6 3 5 1 8
def clause : Clause := [[(-1,[135, 468]), (1,[158, 346]), (-1,[138, 456]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(-1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 8 2 4 1 6
def clause : Clause := [[(-1,[124, 568]), (-1,[146, 258]), (-1,[126, 458]), (1,[246, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (-1,[124, 67]), (1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (1,[145, 369]), (-1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (5,9,1,7,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,2,3,6,9⟩
def clause : Clause := [[(1,[235, 569]), (-1,[256, 359]), (-1,[259, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(1,[246, 359]), (-1,[469, 235]), (-1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (-1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (3,2,0,7,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,9) 6
def clause : Clause := [[(1,[459]), (-1,[456]), (-1,[569]), (-1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,7,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,7,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 45, 30], ⟨136, false, (670887/1000000)⟩⟩, ⟨.polynomial 1, [81, 71, 78, 73, 22], ⟨13, true, (62351/500000)⟩⟩, ⟨.polynomial 2, [82, 48, 0, 64, 22], ⟨123, true, (28981/250000)⟩⟩, ⟨.polynomial 3, [0, 46, 64, 49, 17], ⟨138, true, (102867/1000000)⟩⟩, ⟨.polynomial 4, [54, 0, 51, 50, 10], ⟨358, true, (96807/1000000)⟩⟩, ⟨.polynomial 5, [54, 41, 52, 44, 12], ⟨148, true, (154037/1000000)⟩⟩, ⟨.polynomial 6, [84, 51, 78, 62, 20], ⟨56, true, (94477/1000000)⟩⟩, ⟨.polynomial 7, [64, 52, 63, 53, 21], ⟨156, true, (13507/100000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (13507/100000)⟩, ⟨56, true, (94477/1000000)⟩, ⟨148, true, (154037/1000000)⟩, ⟨358, true, (96807/1000000)⟩, ⟨138, true, (102867/1000000)⟩, ⟨123, true, (28981/250000)⟩, ⟨13, true, (62351/500000)⟩, ⟨136, false, (670887/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 37, 54, 43, 11], ⟨359, true, (186091/500000)⟩⟩, ⟨.polynomial 8, [59, 38, 55, 44, 13], ⟨145, true, (282609/1000000)⟩⟩, ⟨.polynomial 9, [59, 39, 51, 0, 15], ⟨149, true, (35051/250000)⟩⟩, ⟨.polynomial 10, [57, 36, 53, 3, 10], ⟨157, true, (114927/1000000)⟩⟩, ⟨.polynomial 11, [52, 90, 63, 84, 72, 81, 27], ⟨237, true, (74401/500000)⟩⟩, ⟨.polynomial 12, [72, 80, 3, 88, 71, 82, 22], ⟨47, true, (15311/125000)⟩⟩, ⟨.polynomial 13, [86, 65, 58, 88, 83, 74, 22], ⟨37, true, (3561/25000)⟩⟩, ⟨.polynomial 14, [46, 87, 79, 65, 86, 60, 19], ⟨46, true, (80767/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (80767/500000)⟩, ⟨37, true, (3561/25000)⟩, ⟨47, true, (15311/125000)⟩, ⟨237, true, (74401/500000)⟩, ⟨157, true, (114927/1000000)⟩, ⟨149, true, (35051/250000)⟩, ⟨145, true, (282609/1000000)⟩, ⟨359, true, (186091/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [40, 66, 47, 62, 5, 61, 20], ⟨146, true, (3879/31250)⟩⟩, ⟨.polynomial 16, [79, 0, 62, 75, 73, 66, 20], ⟨236, true, (109961/500000)⟩⟩, ⟨.polynomial 17, [63, 52, 46, 67, 62, 1, 21], ⟨367, true, (76053/500000)⟩⟩, ⟨.polynomial 18, [65, 51, 15, 57, 14, 2, 19], ⟨346, true, (21229/200000)⟩⟩, ⟨.polynomial 19, [66, 51, 49, 0, 61, 58, 24], ⟨146, true, (137061/1000000)⟩⟩, ⟨.polynomial 20, [50, 69, 62, 58, 12, 55, 26], ⟨479, true, (154471/1000000)⟩⟩, ⟨.polynomial 21, [101, 10, 80, 91, 99, 59, 39], ⟨257, true, (7637/62500)⟩⟩, ⟨.polynomial 22, [81, 50, 2, 78, 77, 59, 23], ⟨246, true, (68119/500000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (68119/500000)⟩, ⟨257, true, (7637/62500)⟩, ⟨479, true, (154471/1000000)⟩, ⟨146, true, (137061/1000000)⟩, ⟨346, true, (21229/200000)⟩, ⟨367, true, (76053/500000)⟩, ⟨236, true, (109961/500000)⟩, ⟨146, true, (3879/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [103, 49, 82, 89, 101, 57, 41], ⟨267, true, (94183/1000000)⟩⟩, ⟨.polynomial 24, [75, 49, 71, 56, 74, 51, 28], ⟨369, true, (214283/1000000)⟩⟩, ⟨.polynomial 25, [10, 19, 64], ⟨45, true, (349011/1000000)⟩⟩, ⟨.polynomial 26, [96, 94, 15], ⟨15, true, (300927/1000000)⟩⟩, ⟨.polynomial 27, [10, 84, 73], ⟨235, true, (202961/500000)⟩⟩, ⟨.polynomial 28, [16, 80, 69], ⟨239, true, (167401/500000)⟩⟩, ⟨.polynomial 29, [6, 86, 68], ⟨245, true, (161119/500000)⟩⟩, ⟨.polynomial 30, [6, 82, 53], ⟨269, true, (280183/1000000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (280183/1000000)⟩, ⟨245, true, (161119/500000)⟩, ⟨239, true, (167401/500000)⟩, ⟨235, true, (202961/500000)⟩, ⟨15, true, (300927/1000000)⟩, ⟨45, true, (349011/1000000)⟩, ⟨369, true, (214283/1000000)⟩, ⟨267, true, (94183/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (280183/1000000)⟩, ⟨245, true, (161119/500000)⟩, ⟨239, true, (167401/500000)⟩, ⟨235, true, (202961/500000)⟩, ⟨15, true, (300927/1000000)⟩, ⟨45, true, (349011/1000000)⟩, ⟨369, true, (214283/1000000)⟩, ⟨257, true, (7637/62500)⟩, ⟨479, true, (154471/1000000)⟩, ⟨146, true, (137061/1000000)⟩, ⟨346, true, (21229/200000)⟩, ⟨367, true, (76053/500000)⟩, ⟨236, true, (109961/500000)⟩, ⟨46, true, (80767/500000)⟩, ⟨37, true, (3561/25000)⟩, ⟨47, true, (15311/125000)⟩, ⟨157, true, (114927/1000000)⟩, ⟨156, true, (13507/100000)⟩, ⟨56, true, (94477/1000000)⟩, ⟨148, true, (154037/1000000)⟩, ⟨358, true, (96807/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨457, false, (445281989881/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨259, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨39, false, (5069688591/6250000000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (112126051341/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 58, 60, 61, 63, 66, 67, 68, 70, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 88, 90, 93, 95, 98, 99, 100, 101, 104, 105, 107, 108, 109, 110, 111, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [52, 11, 42], ⟨357, true, (169053/500000)⟩⟩, ⟨.polynomial 32, [53, 7, 42], ⟨359, true, (400283/1000000)⟩⟩, ⟨.polynomial 33, [53, 13, 42], ⟨136, true, (169053/500000)⟩⟩, ⟨.polynomial 34, [51, 12, 20], ⟨145, true, (365131/1000000)⟩⟩, ⟨.polynomial 35, [7, 34], ⟨234, true, (132589/1000000)⟩⟩, ⟨.polynomial 36, [51, 28], ⟨579, true, (157559/1000000)⟩⟩, ⟨.polynomial 37, [10], ⟨13, true, (300927/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (634869/1000000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (634869/1000000)⟩, ⟨13, true, (300927/1000000)⟩, ⟨579, true, (157559/1000000)⟩, ⟨234, true, (132589/1000000)⟩, ⟨145, true, (365131/1000000)⟩, ⟨136, true, (169053/500000)⟩, ⟨359, true, (400283/1000000)⟩, ⟨357, true, (169053/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [61], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,6, false⟩, [45, 58, 72, 23, 22, 19, 53], ⟨467, true, (25591/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [44, 26, 75, 77, 84, 11, 71], ⟨247, true, (235743/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 27, 76, 78, 80, 67, 66], ⟨347, true, (214169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [45, 6, 75, 79, 83, 72, 12], ⟨267, true, (7809/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [45, 65, 73, 25, 83, 27, 80], ⟨67, true, (99279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,9, false⟩, [46, 66, 74, 26, 45, 41], ⟨269, false, (63923/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [47, 67, 75, 27, 73, 65, 58], ⟨169, true, (116623/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (116623/1000000)⟩, ⟨269, false, (63923/100000)⟩, ⟨67, true, (99279/1000000)⟩, ⟨267, true, (7809/62500)⟩, ⟨347, true, (214169/1000000)⟩, ⟨247, true, (235743/1000000)⟩, ⟨467, true, (25591/250000)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 6,9, false⟩, [45, 61, 75, 5, 16, 60, 0], ⟨679, true, (59843/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 0, 74, 4, 89, 83, 81], ⟨17, true, (6003/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 63, 69, 6, 93, 92, 90], ⟨27, true, (20683/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 64, 70, 7, 75, 45], ⟨357, false, (292439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 65, 71, 8, 11, 44], ⟨457, false, (27371/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 66, 72, 9, 74, 17], ⟨157, true, (38787/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 67, 73, 10, 20, 68, 65], ⟨579, true, (165259/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [49, 40, 20, 75, 77, 70, 42], ⟨468, true, (12453/125000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (12453/125000)⟩, ⟨579, true, (165259/1000000)⟩, ⟨157, true, (38787/250000)⟩, ⟨457, false, (27371/62500)⟩, ⟨357, false, (292439/500000)⟩, ⟨27, true, (20683/200000)⟩, ⟨17, true, (6003/50000)⟩, ⟨679, true, (59843/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 66, 35, 76, 74, 67, 63], ⟨169, true, (4903/40000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [4, 67, 15, 73, 99, 98, 6], ⟨26, true, (8393/62500)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 5,9, false⟩, [5, 68, 16, 74, 72, 3], ⟨569, true, (47171/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,3, false⟩, [49, 0, 71, 75, 22, 30, 29], ⟨236, true, (5719/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 1, 72, 76, 83, 81, 78], ⟨136, true, (15871/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [51, 2, 73, 77, 17, 28, 78], ⟨367, true, (83713/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [52, 3, 74, 78, 75, 8, 69], ⟨167, true, (3299/31250)⟩⟩, ⟨.polynomial 40, [73, 0], ⟨135, true, (352709/500000)⟩⟩]
def state7 : List Endpoint := [⟨135, true, (352709/500000)⟩, ⟨167, true, (3299/31250)⟩, ⟨367, true, (83713/500000)⟩, ⟨136, true, (15871/40000)⟩, ⟨236, true, (5719/25000)⟩, ⟨569, true, (47171/500000)⟩, ⟨26, true, (8393/62500)⟩, ⟨169, true, (4903/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨135, true, (352709/500000)⟩, ⟨167, true, (3299/31250)⟩, ⟨367, true, (83713/500000)⟩, ⟨136, true, (15871/40000)⟩, ⟨236, true, (5719/25000)⟩, ⟨569, true, (47171/500000)⟩, ⟨26, true, (8393/62500)⟩, ⟨169, true, (4903/40000)⟩, ⟨468, true, (12453/125000)⟩, ⟨579, true, (165259/1000000)⟩, ⟨157, true, (38787/250000)⟩, ⟨357, false, (292439/500000)⟩, ⟨27, true, (20683/200000)⟩, ⟨17, true, (6003/50000)⟩, ⟨679, true, (59843/500000)⟩, ⟨67, true, (99279/1000000)⟩, ⟨267, true, (7809/62500)⟩, ⟨347, true, (214169/1000000)⟩, ⟨247, true, (235743/1000000)⟩, ⟨467, true, (25591/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (634869/1000000)⟩, ⟨13, true, (300927/1000000)⟩, ⟨145, true, (365131/1000000)⟩, ⟨45, true, (349011/1000000)⟩, ⟨369, true, (214283/1000000)⟩, ⟨257, true, (7637/62500)⟩, ⟨479, true, (154471/1000000)⟩, ⟨146, true, (137061/1000000)⟩, ⟨47, true, (15311/125000)⟩, ⟨56, true, (94477/1000000)⟩, ⟨358, true, (96807/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 28, 37, 38, 39, 40, 41, 47, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 92, 93, 94, 95, 96, 99, 100, 101, 104, 105, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [29, 13, 51], ⟨14, true, (83887/250000)⟩⟩, ⟨.polynomial 42, [14, 16, 2], ⟨16, true, (324907/1000000)⟩⟩, ⟨.polynomial 43, [6, 64, 59], ⟨235, true, (10369/25000)⟩⟩, ⟨.polynomial 44, [21, 64, 30], ⟨249, true, (241607/500000)⟩⟩, ⟨.polynomial 45, [30, 65, 13], ⟨259, true, (380451/1000000)⟩⟩, ⟨.polynomial 46, [21, 66, 19], ⟨269, true, (33763/100000)⟩⟩, ⟨.polynomial 47, [63, 8, 54], ⟨357, true, (176713/500000)⟩⟩, ⟨.polynomial 48, [64, 32, 12], ⟨359, true, (3213/8000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (3213/8000)⟩, ⟨357, true, (176713/500000)⟩, ⟨269, true, (33763/100000)⟩, ⟨259, true, (380451/1000000)⟩, ⟨249, true, (241607/500000)⟩, ⟨235, true, (10369/25000)⟩, ⟨16, true, (324907/1000000)⟩, ⟨14, true, (83887/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [61, 27, 56], ⟨457, true, (72091/250000)⟩⟩, ⟨.polynomial 2, [82, 9, 31, 6, 55], ⟨123, true, (111109/500000)⟩⟩, ⟨.polynomial 3, [0, 41, 74, 10, 51], ⟨138, true, (118973/1000000)⟩⟩, ⟨.polynomial 4, [71, 0, 69, 11, 32], ⟨358, true, (130153/1000000)⟩⟩, ⟨.polynomial 5, [71, 64, 70, 35, 32], ⟨148, true, (24591/100000)⟩⟩, ⟨.polynomial 50, [75, 5, 8, 70, 54], ⟨569, true, (9933/100000)⟩⟩, ⟨.polynomial 51, [14, 62, 71, 24, 25], ⟨156, true, (34209/250000)⟩⟩, ⟨.polynomial 52, [5, 66, 78, 71, 36], ⟨127, true, (105567/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (105567/1000000)⟩, ⟨156, true, (34209/250000)⟩, ⟨569, true, (9933/100000)⟩, ⟨148, true, (24591/100000)⟩, ⟨358, true, (130153/1000000)⟩, ⟨138, true, (118973/1000000)⟩, ⟨123, true, (111109/500000)⟩, ⟨457, true, (72091/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [16, 67, 72, 39, 37], ⟨157, true, (156821/1000000)⟩⟩, ⟨.polynomial 54, [16, 74, 45, 85, 15, 77, 53], ⟨46, true, (90407/500000)⟩⟩, ⟨.polynomial 55, [68, 15, 12, 78, 14, 75, 53], ⟨246, true, (4501/25000)⟩⟩, ⟨.polynomial 56, [43, 75, 10, 41, 86, 78, 55], ⟨47, true, (23417/125000)⟩⟩, ⟨.polynomial 57, [91, 71, 87, 83, 32, 43, 64], ⟨257, true, (135231/1000000)⟩⟩, ⟨.polynomial 16, [18, 49, 78, 84, 83, 80, 55], ⟨236, true, (129939/500000)⟩⟩, ⟨.polynomial 17, [79, 73, 70, 81, 15, 50, 56], ⟨367, true, (88471/500000)⟩⟩, ⟨.polynomial 18, [23, 31, 12, 76, 11, 51, 55], ⟨346, true, (61117/500000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (61117/500000)⟩, ⟨367, true, (88471/500000)⟩, ⟨236, true, (129939/500000)⟩, ⟨257, true, (135231/1000000)⟩, ⟨47, true, (23417/125000)⟩, ⟨246, true, (4501/25000)⟩, ⟨46, true, (90407/500000)⟩, ⟨157, true, (156821/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [24, 74, 73, 0, 79, 77, 59], ⟨146, true, (28111/200000)⟩⟩, ⟨.polynomial 20, [74, 42, 80, 16, 17, 76, 61], ⟨479, true, (40181/250000)⟩⟩, ⟨.polynomial 24, [86, 33, 26, 76, 85, 12, 60], ⟨369, true, (11443/50000)⟩⟩, ⟨.polynomial 25, [9, 57, 80], ⟨45, true, (368291/1000000)⟩⟩, ⟨.polynomial 26, [95, 41, 11], ⟨15, true, (369881/1000000)⟩⟩, ⟨.polynomial 27, [7, 91, 86], ⟨235, true, (222939/500000)⟩⟩, ⟨.polynomial 29, [11, 92, 83], ⟨245, true, (9151/25000)⟩⟩, ⟨.polynomial 58, [10, 15, 14], ⟨125, true, (397619/1000000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (397619/1000000)⟩, ⟨245, true, (9151/25000)⟩, ⟨235, true, (222939/500000)⟩, ⟨15, true, (369881/1000000)⟩, ⟨45, true, (368291/1000000)⟩, ⟨369, true, (11443/50000)⟩, ⟨479, true, (40181/250000)⟩, ⟨146, true, (28111/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨125, true, (397619/1000000)⟩, ⟨245, true, (9151/25000)⟩, ⟨235, true, (222939/500000)⟩, ⟨15, true, (369881/1000000)⟩, ⟨45, true, (368291/1000000)⟩, ⟨369, true, (11443/50000)⟩, ⟨479, true, (40181/250000)⟩, ⟨146, true, (28111/200000)⟩, ⟨346, true, (61117/500000)⟩, ⟨367, true, (88471/500000)⟩, ⟨236, true, (129939/500000)⟩, ⟨257, true, (135231/1000000)⟩, ⟨47, true, (23417/125000)⟩, ⟨246, true, (4501/25000)⟩, ⟨157, true, (156821/1000000)⟩, ⟨127, true, (105567/1000000)⟩, ⟨156, true, (34209/250000)⟩, ⟨569, true, (9933/100000)⟩, ⟨148, true, (24591/100000)⟩, ⟨358, true, (130153/1000000)⟩, ⟨123, true, (111109/500000)⟩, ⟨269, true, (33763/100000)⟩, ⟨135, true, (352709/500000)⟩, ⟨136, true, (15871/40000)⟩, ⟨26, true, (8393/62500)⟩, ⟨169, true, (4903/40000)⟩, ⟨579, true, (165259/1000000)⟩, ⟨357, false, (292439/500000)⟩, ⟨27, true, (20683/200000)⟩, ⟨17, true, (6003/50000)⟩, ⟨56, true, (94477/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 26, 32, 35, 38, 39, 41, 43, 44, 45, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [11, 60, 26], ⟨259, true, (39349/100000)⟩⟩, ⟨.polynomial 31, [57, 10, 48], ⟨357, true, (181471/500000)⟩⟩, ⟨.polynomial 32, [58, 7, 19], ⟨359, true, (42119/100000)⟩⟩, ⟨.polynomial 34, [55, 10, 19], ⟨145, true, (370391/1000000)⟩⟩, ⟨.polynomial 60, [56, 53, 21], ⟨459, true, (28533/100000)⟩⟩, ⟨.polynomial 61, [7, 32], ⟨237, true, (47739/250000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (369881/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (629609/1000000)⟩⟩]
def state12 : List Endpoint := [⟨134, false, (629609/1000000)⟩, ⟨13, true, (369881/1000000)⟩, ⟨237, true, (47739/250000)⟩, ⟨459, true, (28533/100000)⟩, ⟨145, true, (370391/1000000)⟩, ⟨359, true, (42119/100000)⟩, ⟨357, true, (181471/500000)⟩, ⟨259, true, (39349/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [30], ⟨345, false, (147291/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 23, 38, 75, 80, 10, 71], ⟨247, true, (31333/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [52, 24, 39, 76, 78, 69, 68], ⟨347, true, (44823/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 37, 75, 77, 35, 72, 32], ⟨267, true, (139261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [52, 68, 73, 22, 12, 34], ⟨156, true, (28019/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [53, 69, 74, 23, 12, 10], ⟨569, true, (103471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [53, 67, 74, 8, 83, 7, 79], ⟨17, true, (64083/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [54, 68, 75, 9, 28, 23, 64], ⟨467, true, (107767/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (107767/1000000)⟩, ⟨17, true, (64083/500000)⟩, ⟨569, true, (103471/1000000)⟩, ⟨156, true, (28019/200000)⟩, ⟨267, true, (139261/1000000)⟩, ⟨347, true, (44823/200000)⟩, ⟨247, true, (31333/125000)⟩, ⟨345, false, (147291/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [54, 68, 77, 29, 44, 28, 82], ⟨67, true, (53571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 6,9, false⟩, [54, 67, 32, 7, 38, 66, 42], ⟨679, true, (128033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 68, 73, 7, 90, 89, 87], ⟨27, true, (51751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [11, 69, 74, 8, 39, 81], ⟨127, true, (106449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [12, 70, 75, 9, 79, 55], ⟨357, false, (116521/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 71, 76, 10, 12, 54], ⟨457, false, (435263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 72, 77, 11, 44, 18], ⟨157, true, (39727/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 73, 78, 12, 20, 18, 71], ⟨579, true, (84943/500000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (84943/500000)⟩, ⟨157, true, (39727/250000)⟩, ⟨457, false, (435263/1000000)⟩, ⟨357, false, (116521/200000)⟩, ⟨127, true, (106449/1000000)⟩, ⟨27, true, (51751/500000)⟩, ⟨679, true, (128033/1000000)⟩, ⟨67, true, (53571/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [59, 11, 47, 80, 81, 75, 42], ⟨468, true, (21919/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 72, 34, 81, 79, 73, 71], ⟨169, true, (12269/100000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [4, 73, 10, 78, 97, 96, 7], ⟨26, true, (3387/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [59, 13, 76, 79, 85, 49, 81], ⟨136, true, (402359/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [60, 14, 77, 80, 17, 26, 81], ⟨367, true, (44273/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [61, 15, 78, 81, 79, 6, 75], ⟨167, true, (13291/125000)⟩⟩, ⟨.polynomial 40, [77, 0], ⟨135, true, (353089/500000)⟩⟩, ⟨.polynomial 41, [43, 16, 81], ⟨14, true, (204251/500000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (204251/500000)⟩, ⟨135, true, (353089/500000)⟩, ⟨167, true, (13291/125000)⟩, ⟨367, true, (44273/250000)⟩, ⟨136, true, (402359/1000000)⟩, ⟨26, true, (3387/25000)⟩, ⟨169, true, (12269/100000)⟩, ⟨468, true, (21919/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [17, 15, 2], ⟨16, true, (85409/250000)⟩⟩, ⟨.polynomial 62, [16, 97, 15], ⟨69, true, (13127/40000)⟩⟩, ⟨.polynomial 44, [24, 94, 40], ⟨249, true, (126097/250000)⟩⟩, ⟨.polynomial 63, [46, 15, 12], ⟨125, true, (100147/250000)⟩⟩, ⟨.polynomial 45, [47, 96, 12], ⟨259, true, (398117/1000000)⟩⟩, ⟨.polynomial 46, [25, 97, 19], ⟨269, true, (180147/500000)⟩⟩, ⟨.polynomial 47, [94, 9, 85], ⟨357, true, (90773/250000)⟩⟩, ⟨.polynomial 48, [95, 44, 25], ⟨359, true, (425331/1000000)⟩⟩]
def state16 : List Endpoint := [⟨359, true, (425331/1000000)⟩, ⟨357, true, (90773/250000)⟩, ⟨269, true, (180147/500000)⟩, ⟨259, true, (398117/1000000)⟩, ⟨125, true, (100147/250000)⟩, ⟨249, true, (126097/250000)⟩, ⟨69, true, (13127/40000)⟩, ⟨16, true, (85409/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨359, true, (425331/1000000)⟩, ⟨357, true, (90773/250000)⟩, ⟨269, true, (180147/500000)⟩, ⟨259, true, (398117/1000000)⟩, ⟨125, true, (100147/250000)⟩, ⟨249, true, (126097/250000)⟩, ⟨69, true, (13127/40000)⟩, ⟨16, true, (85409/250000)⟩, ⟨14, true, (204251/500000)⟩, ⟨135, true, (353089/500000)⟩, ⟨136, true, (402359/1000000)⟩, ⟨26, true, (3387/25000)⟩, ⟨169, true, (12269/100000)⟩, ⟨468, true, (21919/200000)⟩, ⟨579, true, (84943/500000)⟩, ⟨357, false, (116521/200000)⟩, ⟨27, true, (51751/500000)⟩, ⟨467, true, (107767/1000000)⟩, ⟨17, true, (64083/500000)⟩, ⟨156, true, (28019/200000)⟩, ⟨347, true, (44823/200000)⟩, ⟨345, false, (147291/500000)⟩, ⟨134, false, (629609/1000000)⟩, ⟨13, true, (369881/1000000)⟩, ⟨235, true, (222939/500000)⟩, ⟨45, true, (368291/1000000)⟩, ⟨146, true, (28111/200000)⟩, ⟨358, true, (130153/1000000)⟩, ⟨56, true, (94477/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 21, 24, 25, 27, 29, 31, 32, 33, 42, 44, 47, 59, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 64, [49, 26, 19], ⟨145, true, (7473/20000)⟩⟩, ⟨.polynomial 49, [50, 18, 45], ⟨457, true, (293767/1000000)⟩⟩, ⟨.polynomial 2, [71, 11, 25, 26, 44], ⟨123, true, (269109/1000000)⟩⟩, ⟨.polynomial 3, [0, 30, 63, 12, 40], ⟨138, true, (34381/250000)⟩⟩, ⟨.polynomial 4, [60, 0, 58, 13, 26], ⟨358, true, (135569/1000000)⟩⟩, ⟨.polynomial 5, [60, 53, 59, 4, 26], ⟨148, true, (258131/1000000)⟩⟩, ⟨.polynomial 7, [10, 59, 64, 15, 43], ⟨156, true, (140569/1000000)⟩⟩, ⟨.polynomial 50, [65, 7, 10, 60, 44], ⟨569, true, (20917/200000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (20917/200000)⟩, ⟨156, true, (140569/1000000)⟩, ⟨148, true, (258131/1000000)⟩, ⟨358, true, (135569/1000000)⟩, ⟨138, true, (34381/250000)⟩, ⟨123, true, (269109/1000000)⟩, ⟨457, true, (293767/1000000)⟩, ⟨145, true, (7473/20000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 65, [17, 56, 3, 7, 37], ⟨345, true, (143371/1000000)⟩⟩, ⟨.polynomial 52, [6, 56, 68, 61, 31], ⟨127, true, (907/8000)⟩⟩, ⟨.polynomial 53, [19, 57, 62, 9, 32], ⟨157, true, (79751/500000)⟩⟩, ⟨.polynomial 54, [19, 64, 37, 75, 18, 2, 44], ⟨46, true, (96963/500000)⟩⟩, ⟨.polynomial 55, [58, 36, 14, 3, 17, 65, 44], ⟨246, true, (95619/500000)⟩⟩, ⟨.polynomial 56, [38, 65, 11, 36, 76, 68, 46], ⟨47, true, (42993/200000)⟩⟩, ⟨.polynomial 57, [81, 61, 77, 73, 30, 13, 54], ⟨257, true, (17057/125000)⟩⟩, ⟨.polynomial 16, [39, 41, 68, 74, 73, 70, 46], ⟨236, true, (270351/1000000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (270351/1000000)⟩, ⟨257, true, (17057/125000)⟩, ⟨47, true, (42993/200000)⟩, ⟨246, true, (95619/500000)⟩, ⟨46, true, (96963/500000)⟩, ⟨157, true, (79751/500000)⟩, ⟨127, true, (907/8000)⟩, ⟨345, true, (143371/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 17, [69, 63, 60, 71, 17, 42, 47], ⟨367, true, (181607/1000000)⟩⟩, ⟨.polynomial 18, [26, 30, 13, 66, 12, 43, 46], ⟨346, true, (134631/1000000)⟩⟩, ⟨.polynomial 19, [27, 64, 63, 0, 69, 67, 50], ⟨146, true, (71113/500000)⟩⟩, ⟨.polynomial 20, [64, 39, 70, 17, 19, 66, 52], ⟨479, true, (33227/200000)⟩⟩, ⟨.polynomial 24, [11, 32, 29, 66, 75, 12, 51], ⟨369, true, (23327/100000)⟩⟩, ⟨.polynomial 25, [9, 49, 70], ⟨45, true, (381403/1000000)⟩⟩, ⟨.polynomial 26, [85, 40, 11], ⟨15, true, (95167/250000)⟩⟩, ⟨.polynomial 27, [7, 81, 76], ⟨235, true, (456351/1000000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (456351/1000000)⟩, ⟨15, true, (95167/250000)⟩, ⟨45, true, (381403/1000000)⟩, ⟨369, true, (23327/100000)⟩, ⟨479, true, (33227/200000)⟩, ⟨146, true, (71113/500000)⟩, ⟨346, true, (134631/1000000)⟩, ⟨367, true, (181607/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [11, 82, 73], ⟨245, true, (188619/500000)⟩⟩, ⟨.polynomial 58, [10, 15, 14], ⟨125, true, (409333/1000000)⟩⟩, ⟨.polynomial 59, [11, 83, 40], ⟨259, true, (199671/500000)⟩⟩, ⟨.polynomial 31, [80, 10, 71], ⟨357, true, (367607/1000000)⟩⟩, ⟨.polynomial 32, [81, 7, 20], ⟨359, true, (86171/200000)⟩⟩, ⟨.polynomial 34, [78, 10, 22], ⟨145, true, (75159/200000)⟩⟩, ⟨.polynomial 60, [79, 76, 22], ⟨459, true, (58117/200000)⟩⟩, ⟨.polynomial 61, [7, 46], ⟨237, true, (24557/125000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (24557/125000)⟩, ⟨459, true, (58117/200000)⟩, ⟨145, true, (75159/200000)⟩, ⟨359, true, (86171/200000)⟩, ⟨357, true, (367607/1000000)⟩, ⟨259, true, (199671/500000)⟩, ⟨125, true, (409333/1000000)⟩, ⟨245, true, (188619/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [9], ⟨13, true, (95167/250000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (124841/200000)⟩⟩, ⟨.polynomial 39, [25], ⟨135, false, (856629/1000000)⟩⟩, ⟨.polynomial 39, [44], ⟨345, false, (146911/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [76, 83, 54, 22, 42, 82, 48], ⟨679, true, (130871/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 26, 55, 100, 105, 12, 96], ⟨247, true, (255469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 27, 56, 101, 103, 29, 93], ⟨347, true, (224907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [77, 53, 100, 102, 50, 97, 41], ⟨267, true, (71587/500000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (71587/500000)⟩, ⟨347, true, (224907/1000000)⟩, ⟨247, true, (255469/1000000)⟩, ⟨679, true, (130871/1000000)⟩, ⟨345, false, (146911/500000)⟩, ⟨135, false, (856629/1000000)⟩, ⟨134, false, (124841/200000)⟩, ⟨13, true, (95167/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨267, true, (71587/500000)⟩, ⟨347, true, (224907/1000000)⟩, ⟨247, true, (255469/1000000)⟩, ⟨679, true, (130871/1000000)⟩, ⟨345, false, (146911/500000)⟩, ⟨135, false, (856629/1000000)⟩, ⟨134, false, (124841/200000)⟩, ⟨13, true, (95167/250000)⟩, ⟨237, true, (24557/125000)⟩, ⟨459, true, (58117/200000)⟩, ⟨145, true, (75159/200000)⟩, ⟨359, true, (86171/200000)⟩, ⟨357, true, (367607/1000000)⟩, ⟨259, true, (199671/500000)⟩, ⟨125, true, (409333/1000000)⟩, ⟨235, true, (456351/1000000)⟩, ⟨45, true, (381403/1000000)⟩, ⟨369, true, (23327/100000)⟩, ⟨479, true, (33227/200000)⟩, ⟨146, true, (71113/500000)⟩, ⟨346, true, (134631/1000000)⟩, ⟨367, true, (181607/1000000)⟩, ⟨236, true, (270351/1000000)⟩, ⟨257, true, (17057/125000)⟩, ⟨47, true, (42993/200000)⟩, ⟨246, true, (95619/500000)⟩, ⟨345, true, (143371/1000000)⟩, ⟨148, true, (258131/1000000)⟩, ⟨358, true, (135569/1000000)⟩, ⟨123, true, (269109/1000000)⟩, ⟨135, true, (353089/500000)⟩, ⟨136, true, (402359/1000000)⟩, ⟨27, true, (51751/500000)⟩, ⟨56, true, (94477/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 34, 35, 37, 49, 50, 56, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [41, 57, 61, 22, 14, 30], ⟨156, true, (1771/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [42, 58, 62, 23, 14, 12], ⟨569, true, (52721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [42, 56, 62, 10, 71, 9, 67], ⟨17, true, (2024/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [43, 57, 63, 11, 28, 23, 53], ⟨467, true, (27691/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [43, 57, 65, 29, 36, 28, 70], ⟨67, true, (27721/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [11, 56, 61, 6, 77, 76, 74], ⟨27, true, (103593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [12, 57, 62, 7, 35, 68], ⟨127, true, (114357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [13, 58, 63, 8, 33, 12], ⟨357, false, (580011/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, false, (580011/1000000)⟩, ⟨127, true, (114357/1000000)⟩, ⟨27, true, (103593/1000000)⟩, ⟨67, true, (27721/250000)⟩, ⟨467, true, (27691/250000)⟩, ⟨17, true, (2024/15625)⟩, ⟨569, true, (52721/500000)⟩, ⟨156, true, (1771/12500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [14, 59, 64, 9, 12, 44], ⟨457, false, (86821/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 60, 65, 10, 39, 19], ⟨157, true, (80601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 61, 66, 11, 21, 19, 59], ⟨579, true, (86387/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 10, 42, 68, 69, 63, 38], ⟨468, true, (110927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 60, 33, 69, 67, 61, 59], ⟨169, true, (122823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [49, 12, 32, 66, 81, 80, 20], ⟨36, true, (377943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [5, 62, 10, 67, 85, 84, 8], ⟨26, true, (8509/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 13, 65, 68, 74, 45, 70], ⟨136, true, (20161/50000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (20161/50000)⟩, ⟨26, true, (8509/62500)⟩, ⟨36, true, (377943/1000000)⟩, ⟨169, true, (122823/1000000)⟩, ⟨468, true, (110927/1000000)⟩, ⟨579, true, (86387/500000)⟩, ⟨157, true, (80601/500000)⟩, ⟨457, false, (86821/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [51, 14, 66, 69, 67, 6, 63], ⟨167, true, (13349/125000)⟩⟩, ⟨.polynomial 40, [65, 0], ⟨135, true, (353321/500000)⟩⟩, ⟨.polynomial 66, [4, 51, 75], ⟨35, true, (28271/50000)⟩⟩, ⟨.polynomial 41, [43, 16, 70], ⟨14, true, (437501/1000000)⟩⟩, ⟨.polynomial 42, [17, 15, 3], ⟨16, true, (86803/250000)⟩⟩, ⟨.polynomial 62, [16, 85, 24], ⟨69, true, (66951/200000)⟩⟩, ⟨.polynomial 44, [24, 82, 40], ⟨249, true, (128651/250000)⟩⟩, ⟨.polynomial 63, [46, 16, 13], ⟨125, true, (82403/200000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (82403/200000)⟩, ⟨249, true, (128651/250000)⟩, ⟨69, true, (66951/200000)⟩, ⟨16, true, (86803/250000)⟩, ⟨14, true, (437501/1000000)⟩, ⟨35, true, (28271/50000)⟩, ⟨135, true, (353321/500000)⟩, ⟨167, true, (13349/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [47, 84, 13], ⟨259, true, (40223/100000)⟩⟩, ⟨.polynomial 46, [25, 85, 28], ⟨269, true, (73409/200000)⟩⟩, ⟨.polynomial 48, [83, 43, 24], ⟨359, true, (13491/31250)⟩⟩, ⟨.polynomial 64, [80, 46, 26], ⟨145, true, (188453/500000)⟩⟩, ⟨.polynomial 49, [81, 24, 76], ⟨457, true, (74191/250000)⟩⟩, ⟨.polynomial 2, [101, 11, 36, 44, 75], ⟨123, true, (11177/40000)⟩⟩, ⟨.polynomial 3, [0, 58, 93, 12, 71], ⟨138, true, (35371/250000)⟩⟩, ⟨.polynomial 4, [57, 0, 89, 13, 37], ⟨358, true, (137779/1000000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (137779/1000000)⟩, ⟨138, true, (35371/250000)⟩, ⟨123, true, (11177/40000)⟩, ⟨457, true, (74191/250000)⟩, ⟨145, true, (188453/500000)⟩, ⟨359, true, (13491/31250)⟩, ⟨269, true, (73409/200000)⟩, ⟨259, true, (40223/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨358, true, (137779/1000000)⟩, ⟨138, true, (35371/250000)⟩, ⟨123, true, (11177/40000)⟩, ⟨457, true, (74191/250000)⟩, ⟨145, true, (188453/500000)⟩, ⟨359, true, (13491/31250)⟩, ⟨269, true, (73409/200000)⟩, ⟨259, true, (40223/100000)⟩, ⟨125, true, (82403/200000)⟩, ⟨249, true, (128651/250000)⟩, ⟨69, true, (66951/200000)⟩, ⟨16, true, (86803/250000)⟩, ⟨14, true, (437501/1000000)⟩, ⟨35, true, (28271/50000)⟩, ⟨135, true, (353321/500000)⟩, ⟨136, true, (20161/50000)⟩, ⟨26, true, (8509/62500)⟩, ⟨36, true, (377943/1000000)⟩, ⟨169, true, (122823/1000000)⟩, ⟨468, true, (110927/1000000)⟩, ⟨579, true, (86387/500000)⟩, ⟨357, false, (580011/1000000)⟩, ⟨27, true, (103593/1000000)⟩, ⟨17, true, (2024/15625)⟩, ⟨347, true, (224907/1000000)⟩, ⟨345, false, (146911/500000)⟩, ⟨135, false, (856629/1000000)⟩, ⟨134, false, (124841/200000)⟩, ⟨13, true, (95167/250000)⟩, ⟨357, true, (367607/1000000)⟩, ⟨235, true, (456351/1000000)⟩, ⟨45, true, (381403/1000000)⟩, ⟨146, true, (71113/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 26, 29, 33, 36, 37, 38, 39, 44, 47, 48, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [58, 51, 57, 4, 25], ⟨148, true, (259829/1000000)⟩⟩, ⟨.polynomial 6, [69, 57, 14, 61, 41], ⟨56, true, (94721/1000000)⟩⟩, ⟨.polynomial 7, [10, 58, 62, 16, 42], ⟨156, true, (142079/1000000)⟩⟩, ⟨.polynomial 50, [63, 8, 10, 59, 43], ⟨569, true, (52959/500000)⟩⟩, ⟨.polynomial 65, [18, 55, 4, 8, 37], ⟨345, true, (28999/200000)⟩⟩, ⟨.polynomial 52, [7, 55, 66, 60, 32], ⟨127, true, (57947/500000)⟩⟩, ⟨.polynomial 53, [20, 56, 61, 10, 33], ⟨157, true, (161437/1000000)⟩⟩, ⟨.polynomial 54, [19, 63, 39, 20, 18, 2, 33], ⟨46, true, (200143/1000000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (200143/1000000)⟩, ⟨157, true, (161437/1000000)⟩, ⟨127, true, (57947/500000)⟩, ⟨345, true, (28999/200000)⟩, ⟨569, true, (52959/500000)⟩, ⟨156, true, (142079/1000000)⟩, ⟨56, true, (94721/1000000)⟩, ⟨148, true, (259829/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [57, 38, 14, 3, 17, 64, 44], ⟨246, true, (196001/1000000)⟩⟩, ⟨.polynomial 56, [40, 64, 12, 37, 74, 67, 35], ⟨47, true, (55371/250000)⟩⟩, ⟨.polynomial 57, [78, 60, 75, 71, 32, 14, 53], ⟨257, true, (68477/500000)⟩⟩, ⟨.polynomial 16, [41, 43, 67, 72, 71, 69, 46], ⟨236, true, (27437/100000)⟩⟩, ⟨.polynomial 17, [68, 62, 59, 70, 41, 44, 47], ⟨367, true, (183853/1000000)⟩⟩, ⟨.polynomial 18, [27, 32, 14, 65, 13, 45, 46], ⟨346, true, (68487/500000)⟩⟩, ⟨.polynomial 19, [28, 63, 62, 0, 68, 66, 50], ⟨146, true, (71291/500000)⟩⟩, ⟨.polynomial 20, [63, 39, 69, 18, 20, 65, 41], ⟨479, true, (8397/50000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (8397/50000)⟩, ⟨146, true, (71291/500000)⟩, ⟨346, true, (68487/500000)⟩, ⟨367, true, (183853/1000000)⟩, ⟨236, true, (27437/100000)⟩, ⟨257, true, (68477/500000)⟩, ⟨47, true, (55371/250000)⟩, ⟨246, true, (196001/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [11, 34, 30, 65, 74, 12, 51], ⟨369, true, (46961/200000)⟩⟩, ⟨.polynomial 67, [34, 15, 73], ⟨35, true, (17677/31250)⟩⟩, ⟨.polynomial 68, [8, 41, 68], ⟨14, true, (22201/50000)⟩⟩, ⟨.polynomial 26, [84, 42, 12], ⟨15, true, (383973/1000000)⟩⟩, ⟨.polynomial 27, [8, 80, 76], ⟨235, true, (46037/100000)⟩⟩, ⟨.polynomial 29, [12, 81, 73], ⟨245, true, (382001/1000000)⟩⟩, ⟨.polynomial 58, [11, 16, 15], ⟨125, true, (82857/200000)⟩⟩, ⟨.polynomial 59, [12, 82, 43], ⟨259, true, (50341/125000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (50341/125000)⟩, ⟨125, true, (82857/200000)⟩, ⟨245, true, (382001/1000000)⟩, ⟨235, true, (46037/100000)⟩, ⟨15, true, (383973/1000000)⟩, ⟨14, true, (22201/50000)⟩, ⟨35, true, (17677/31250)⟩, ⟨369, true, (46961/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [80, 11, 71], ⟨357, true, (369853/1000000)⟩⟩, ⟨.polynomial 32, [81, 8, 21], ⟨359, true, (433723/1000000)⟩⟩, ⟨.polynomial 34, [78, 11, 23], ⟨145, true, (377661/1000000)⟩⟩, ⟨.polynomial 60, [79, 76, 23], ⟨459, true, (145959/500000)⟩⟩, ⟨.polynomial 61, [7, 49], ⟨237, true, (199353/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (383973/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (622339/1000000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (171001/200000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (171001/200000)⟩, ⟨134, false, (622339/1000000)⟩, ⟨13, true, (383973/1000000)⟩, ⟨237, true, (199353/1000000)⟩, ⟨459, true, (145959/500000)⟩, ⟨145, true, (377661/1000000)⟩, ⟨359, true, (433723/1000000)⟩, ⟨357, true, (369853/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 39, [46], ⟨345, false, (146679/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [76, 83, 56, 23, 43, 82, 51], ⟨679, true, (13199/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 27, 57, 99, 103, 12, 95], ⟨247, true, (256891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 28, 58, 100, 101, 30, 93], ⟨347, true, (28293/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [77, 56, 99, 101, 52, 96, 42], ⟨267, true, (144527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [77, 93, 97, 25, 105, 19], ⟨56, true, (2961/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [78, 94, 98, 26, 15, 52], ⟨156, true, (4449/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [79, 95, 99, 27, 15, 13], ⟨569, true, (106237/1000000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (106237/1000000)⟩, ⟨156, true, (4449/31250)⟩, ⟨56, true, (2961/31250)⟩, ⟨267, true, (144527/1000000)⟩, ⟨347, true, (28293/125000)⟩, ⟨247, true, (256891/1000000)⟩, ⟨679, true, (13199/100000)⟩, ⟨345, false, (146679/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨569, true, (106237/1000000)⟩, ⟨156, true, (4449/31250)⟩, ⟨56, true, (2961/31250)⟩, ⟨267, true, (144527/1000000)⟩, ⟨347, true, (28293/125000)⟩, ⟨247, true, (256891/1000000)⟩, ⟨679, true, (13199/100000)⟩, ⟨345, false, (146679/500000)⟩, ⟨135, false, (171001/200000)⟩, ⟨134, false, (622339/1000000)⟩, ⟨13, true, (383973/1000000)⟩, ⟨237, true, (199353/1000000)⟩, ⟨459, true, (145959/500000)⟩, ⟨145, true, (377661/1000000)⟩, ⟨359, true, (433723/1000000)⟩, ⟨357, true, (369853/1000000)⟩, ⟨235, true, (46037/100000)⟩, ⟨14, true, (22201/50000)⟩, ⟨35, true, (17677/31250)⟩, ⟨369, true, (46961/200000)⟩, ⟨479, true, (8397/50000)⟩, ⟨146, true, (71291/500000)⟩, ⟨346, true, (68487/500000)⟩, ⟨367, true, (183853/1000000)⟩, ⟨257, true, (68477/500000)⟩, ⟨47, true, (55371/250000)⟩, ⟨246, true, (196001/1000000)⟩, ⟨46, true, (200143/1000000)⟩, ⟨345, true, (28999/200000)⟩, ⟨148, true, (259829/1000000)⟩, ⟨358, true, (137779/1000000)⟩, ⟨123, true, (11177/40000)⟩, ⟨135, true, (353321/500000)⟩, ⟨136, true, (20161/50000)⟩, ⟨27, true, (103593/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 39, 40, 42, 54, 55, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [41, 55, 61, 11, 26, 22, 51], ⟨467, true, (111667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 55, 63, 27, 35, 26, 68], ⟨67, true, (3493/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 22, 63, 7, 71, 19, 68], ⟨17, true, (130293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [12, 55, 60, 7, 75, 74, 72], ⟨27, true, (12953/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 56, 61, 8, 35, 67], ⟨127, true, (116241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [14, 57, 62, 9, 33, 13], ⟨357, false, (577801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 58, 63, 10, 13, 43], ⟨457, false, (43367/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 59, 64, 11, 39, 20], ⟨157, true, (81017/500000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (81017/500000)⟩, ⟨457, false, (43367/100000)⟩, ⟨357, false, (577801/1000000)⟩, ⟨127, true, (116241/1000000)⟩, ⟨27, true, (12953/125000)⟩, ⟨17, true, (130293/1000000)⟩, ⟨67, true, (3493/31250)⟩, ⟨467, true, (111667/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 60, 65, 12, 22, 20, 58], ⟨579, true, (173641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [17, 10, 42, 67, 55, 53], ⟨16, false, (569743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 11, 43, 68, 69, 63, 39], ⟨468, true, (55573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 60, 34, 69, 67, 61, 59], ⟨169, true, (122937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [49, 13, 33, 66, 80, 30, 22], ⟨36, true, (47403/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 62, 12, 67, 84, 83, 9], ⟨26, true, (136353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 14, 65, 68, 74, 46, 70], ⟨136, true, (403599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [51, 15, 66, 69, 67, 7, 63], ⟨167, true, (1337/12500)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (1337/12500)⟩, ⟨136, true, (403599/1000000)⟩, ⟨26, true, (136353/1000000)⟩, ⟨36, true, (47403/125000)⟩, ⟨169, true, (122937/1000000)⟩, ⟨468, true, (55573/500000)⟩, ⟨16, false, (569743/1000000)⟩, ⟨579, true, (173641/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 40, [65, 0], ⟨135, true, (70681/100000)⟩⟩, ⟨.polynomial 66, [4, 19, 75], ⟨35, true, (8859/15625)⟩⟩, ⟨.polynomial 69, [45, 20, 72], ⟨45, true, (77579/200000)⟩⟩, ⟨.polynomial 41, [44, 16, 71], ⟨14, true, (444777/1000000)⟩⟩, ⟨.polynomial 42, [17, 18, 4], ⟨16, true, (349029/1000000)⟩⟩, ⟨.polynomial 62, [19, 86, 27], ⟨69, true, (168383/500000)⟩⟩, ⟨.polynomial 44, [27, 83, 42], ⟨249, true, (517831/1000000)⟩⟩, ⟨.polynomial 63, [47, 18, 15], ⟨125, true, (415229/1000000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (415229/1000000)⟩, ⟨249, true, (517831/1000000)⟩, ⟨69, true, (168383/500000)⟩, ⟨16, true, (349029/1000000)⟩, ⟨14, true, (444777/1000000)⟩, ⟨45, true, (77579/200000)⟩, ⟨35, true, (8859/15625)⟩, ⟨135, true, (70681/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [48, 85, 15], ⟨259, true, (80719/200000)⟩⟩, ⟨.polynomial 46, [28, 86, 31], ⟨269, true, (369517/1000000)⟩⟩, ⟨.polynomial 48, [84, 45, 26], ⟨359, true, (217021/500000)⟩⟩, ⟨.polynomial 64, [81, 48, 28], ⟨145, true, (7559/20000)⟩⟩, ⟨.polynomial 49, [82, 27, 77], ⟨457, true, (297667/1000000)⟩⟩, ⟨.polynomial 2, [101, 12, 39, 45, 76], ⟨123, true, (70751/250000)⟩⟩, ⟨.polynomial 3, [0, 60, 94, 13, 72], ⟨138, true, (71511/500000)⟩⟩, ⟨.polynomial 4, [59, 0, 90, 14, 40], ⟨358, true, (2171/15625)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (2171/15625)⟩, ⟨138, true, (71511/500000)⟩, ⟨123, true, (70751/250000)⟩, ⟨457, true, (297667/1000000)⟩, ⟨145, true, (7559/20000)⟩, ⟨359, true, (217021/500000)⟩, ⟨269, true, (369517/1000000)⟩, ⟨259, true, (80719/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [92, 85, 91, 4, 39], ⟨148, true, (260571/1000000)⟩⟩, ⟨.polynomial 6, [103, 91, 15, 95, 75], ⟨56, true, (94919/1000000)⟩⟩, ⟨.polynomial 7, [10, 92, 96, 17, 76], ⟨156, true, (142509/1000000)⟩⟩, ⟨.polynomial 50, [97, 8, 10, 93, 77], ⟨569, true, (106387/1000000)⟩⟩, ⟨.polynomial 65, [19, 89, 4, 8, 71], ⟨345, true, (72867/500000)⟩⟩, ⟨.polynomial 52, [7, 89, 100, 94, 46], ⟨127, true, (14597/125000)⟩⟩, ⟨.polynomial 53, [21, 90, 95, 10, 47], ⟨157, true, (81051/500000)⟩⟩, ⟨.polynomial 54, [19, 97, 60, 21, 18, 2, 47], ⟨46, true, (10121/50000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (10121/50000)⟩, ⟨157, true, (81051/500000)⟩, ⟨127, true, (14597/125000)⟩, ⟨345, true, (72867/500000)⟩, ⟨569, true, (106387/1000000)⟩, ⟨156, true, (142509/1000000)⟩, ⟨56, true, (94919/1000000)⟩, ⟨148, true, (260571/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨46, true, (10121/50000)⟩, ⟨157, true, (81051/500000)⟩, ⟨127, true, (14597/125000)⟩, ⟨345, true, (72867/500000)⟩, ⟨569, true, (106387/1000000)⟩, ⟨156, true, (142509/1000000)⟩, ⟨56, true, (94919/1000000)⟩, ⟨148, true, (260571/1000000)⟩, ⟨358, true, (2171/15625)⟩, ⟨138, true, (71511/500000)⟩, ⟨123, true, (70751/250000)⟩, ⟨457, true, (297667/1000000)⟩, ⟨145, true, (7559/20000)⟩, ⟨359, true, (217021/500000)⟩, ⟨269, true, (369517/1000000)⟩, ⟨249, true, (517831/1000000)⟩, ⟨69, true, (168383/500000)⟩, ⟨45, true, (77579/200000)⟩, ⟨135, true, (70681/100000)⟩, ⟨167, true, (1337/12500)⟩, ⟨136, true, (403599/1000000)⟩, ⟨26, true, (136353/1000000)⟩, ⟨36, true, (47403/125000)⟩, ⟨169, true, (122937/1000000)⟩, ⟨468, true, (55573/500000)⟩, ⟨16, false, (569743/1000000)⟩, ⟨579, true, (173641/1000000)⟩, ⟨357, false, (577801/1000000)⟩, ⟨27, true, (12953/125000)⟩, ⟨17, true, (130293/1000000)⟩, ⟨67, true, (3493/31250)⟩, ⟨347, true, (28293/125000)⟩, ⟨135, false, (171001/200000)⟩, ⟨13, true, (383973/1000000)⟩, ⟨357, true, (369853/1000000)⟩, ⟨235, true, (46037/100000)⟩, ⟨146, true, (71291/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 44, 48, 50, 55, 56, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [53, 35, 14, 3, 15, 60, 40], ⟨246, true, (24723/125000)⟩⟩, ⟨.polynomial 56, [18, 60, 12, 34, 70, 63, 33], ⟨47, true, (56041/250000)⟩⟩, ⟨.polynomial 57, [74, 56, 71, 67, 30, 14, 49], ⟨257, true, (68557/500000)⟩⟩, ⟨.polynomial 16, [38, 39, 63, 68, 67, 65, 42], ⟨236, true, (275693/1000000)⟩⟩, ⟨.polynomial 17, [64, 58, 55, 66, 38, 40, 43], ⟨367, true, (23083/125000)⟩⟩, ⟨.polynomial 18, [23, 29, 14, 61, 13, 41, 42], ⟨346, true, (137629/1000000)⟩⟩, ⟨.polynomial 19, [24, 59, 58, 0, 64, 62, 46], ⟨146, true, (142687/1000000)⟩⟩, ⟨.polynomial 20, [59, 38, 65, 18, 20, 61, 39], ⟨479, true, (168963/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (168963/1000000)⟩, ⟨146, true, (142687/1000000)⟩, ⟨346, true, (137629/1000000)⟩, ⟨367, true, (23083/125000)⟩, ⟨236, true, (275693/1000000)⟩, ⟨257, true, (68557/500000)⟩, ⟨47, true, (56041/250000)⟩, ⟨246, true, (24723/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 24, [11, 31, 26, 61, 70, 12, 47], ⟨369, true, (235401/1000000)⟩⟩, ⟨.polynomial 67, [31, 15, 69], ⟨35, true, (567143/1000000)⟩⟩, ⟨.polynomial 68, [8, 39, 64], ⟨14, true, (447457/1000000)⟩⟩, ⟨.polynomial 26, [80, 40, 12], ⟨15, true, (77079/200000)⟩⟩, ⟨.polynomial 27, [8, 76, 72], ⟨235, true, (461693/1000000)⟩⟩, ⟨.polynomial 29, [12, 77, 69], ⟨245, true, (47973/125000)⟩⟩, ⟨.polynomial 58, [11, 16, 15], ⟨125, true, (51999/125000)⟩⟩, ⟨.polynomial 59, [12, 78, 41], ⟨259, true, (80751/200000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (80751/200000)⟩, ⟨125, true, (51999/125000)⟩, ⟨245, true, (47973/125000)⟩, ⟨235, true, (461693/1000000)⟩, ⟨15, true, (77079/200000)⟩, ⟨14, true, (447457/1000000)⟩, ⟨35, true, (567143/1000000)⟩, ⟨369, true, (235401/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [76, 11, 67], ⟨357, true, (46333/125000)⟩⟩, ⟨.polynomial 32, [77, 8, 21], ⟨359, true, (108697/250000)⟩⟩, ⟨.polynomial 34, [74, 11, 23], ⟨145, true, (94549/250000)⟩⟩, ⟨.polynomial 60, [75, 72, 23], ⟨459, true, (292387/1000000)⟩⟩, ⟨.polynomial 61, [7, 47], ⟨237, true, (50231/250000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (77079/200000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (155451/250000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (427133/500000)⟩⟩]
def state38 : List Endpoint := [⟨135, false, (427133/500000)⟩, ⟨134, false, (155451/250000)⟩, ⟨13, true, (77079/200000)⟩, ⟨237, true, (50231/250000)⟩, ⟨459, true, (292387/1000000)⟩, ⟨145, true, (94549/250000)⟩, ⟨359, true, (108697/250000)⟩, ⟨357, true, (46333/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [42], ⟨345, false, (29319/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [72, 79, 54, 23, 41, 78, 48], ⟨679, true, (66191/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 27, 55, 95, 99, 12, 91], ⟨247, true, (257513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 53, 94, 96, 48, 91, 41], ⟨267, true, (72501/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [53, 47, 58, 57, 98, 90, 22], ⟨347, true, (45451/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [73, 89, 93, 25, 101, 19], ⟨56, true, (4747/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [74, 90, 94, 26, 15, 48], ⟨156, true, (71303/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [75, 91, 95, 27, 15, 13], ⟨569, true, (53251/500000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (53251/500000)⟩, ⟨156, true, (71303/500000)⟩, ⟨56, true, (4747/50000)⟩, ⟨347, true, (45451/200000)⟩, ⟨267, true, (72501/500000)⟩, ⟨247, true, (257513/1000000)⟩, ⟨679, true, (66191/500000)⟩, ⟨345, false, (29319/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨569, true, (53251/500000)⟩, ⟨156, true, (71303/500000)⟩, ⟨56, true, (4747/50000)⟩, ⟨347, true, (45451/200000)⟩, ⟨267, true, (72501/500000)⟩, ⟨247, true, (257513/1000000)⟩, ⟨679, true, (66191/500000)⟩, ⟨345, false, (29319/100000)⟩, ⟨135, false, (427133/500000)⟩, ⟨134, false, (155451/250000)⟩, ⟨13, true, (77079/200000)⟩, ⟨237, true, (50231/250000)⟩, ⟨459, true, (292387/1000000)⟩, ⟨145, true, (94549/250000)⟩, ⟨359, true, (108697/250000)⟩, ⟨357, true, (46333/125000)⟩, ⟨235, true, (461693/1000000)⟩, ⟨14, true, (447457/1000000)⟩, ⟨35, true, (567143/1000000)⟩, ⟨369, true, (235401/1000000)⟩, ⟨479, true, (168963/1000000)⟩, ⟨146, true, (142687/1000000)⟩, ⟨346, true, (137629/1000000)⟩, ⟨367, true, (23083/125000)⟩, ⟨257, true, (68557/500000)⟩, ⟨47, true, (56041/250000)⟩, ⟨246, true, (24723/125000)⟩, ⟨46, true, (10121/50000)⟩, ⟨345, true, (72867/500000)⟩, ⟨148, true, (260571/1000000)⟩, ⟨358, true, (2171/15625)⟩, ⟨123, true, (70751/250000)⟩, ⟨135, true, (70681/100000)⟩, ⟨136, true, (403599/1000000)⟩, ⟨27, true, (12953/125000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 39, 40, 42, 50, 52, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [41, 55, 61, 11, 26, 22, 51], ⟨467, true, (13997/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 55, 63, 27, 35, 26, 68], ⟨67, true, (56071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 22, 63, 7, 71, 19, 68], ⟨17, true, (65329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [12, 55, 60, 6, 75, 74, 72], ⟨27, true, (103633/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 56, 61, 7, 35, 67], ⟨127, true, (29219/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [14, 57, 62, 8, 33, 13], ⟨357, false, (288467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 58, 63, 9, 13, 43], ⟨457, false, (21677/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 59, 64, 10, 39, 20], ⟨157, true, (81139/500000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (81139/500000)⟩, ⟨457, false, (21677/50000)⟩, ⟨357, false, (288467/500000)⟩, ⟨127, true, (29219/250000)⟩, ⟨27, true, (103633/1000000)⟩, ⟨17, true, (65329/500000)⟩, ⟨67, true, (56071/500000)⟩, ⟨467, true, (13997/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 60, 65, 11, 22, 20, 58], ⟨579, true, (8697/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [17, 10, 42, 67, 55, 53], ⟨16, false, (284841/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 11, 43, 68, 69, 63, 39], ⟨468, true, (55621/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 60, 34, 69, 67, 61, 59], ⟨169, true, (61491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [49, 13, 33, 66, 80, 30, 22], ⟨36, true, (379893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 62, 12, 67, 84, 83, 9], ⟨26, true, (68211/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 14, 65, 68, 74, 46, 70], ⟨136, true, (25233/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [51, 15, 66, 69, 67, 7, 63], ⟨167, true, (10701/100000)⟩⟩]
def state41 : List Endpoint := [⟨167, true, (10701/100000)⟩, ⟨136, true, (25233/62500)⟩, ⟨26, true, (68211/500000)⟩, ⟨36, true, (379893/1000000)⟩, ⟨169, true, (61491/500000)⟩, ⟨468, true, (55621/500000)⟩, ⟨16, false, (284841/500000)⟩, ⟨579, true, (8697/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 40, [65, 0], ⟨135, true, (35343/50000)⟩⟩, ⟨.polynomial 66, [4, 19, 75], ⟨35, true, (567833/1000000)⟩⟩, ⟨.polynomial 69, [45, 20, 72], ⟨45, true, (9759/25000)⟩⟩, ⟨.polynomial 41, [44, 16, 71], ⟨14, true, (223911/500000)⟩⟩, ⟨.polynomial 42, [17, 18, 4], ⟨16, true, (34981/100000)⟩⟩, ⟨.polynomial 62, [19, 86, 27], ⟨69, true, (84381/250000)⟩⟩, ⟨.polynomial 44, [27, 83, 42], ⟨249, true, (129869/250000)⟩⟩, ⟨.polynomial 63, [47, 18, 15], ⟨125, true, (104067/250000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (104067/250000)⟩, ⟨249, true, (129869/250000)⟩, ⟨69, true, (84381/250000)⟩, ⟨16, true, (34981/100000)⟩, ⟨14, true, (223911/500000)⟩, ⟨45, true, (9759/25000)⟩, ⟨35, true, (567833/1000000)⟩, ⟨135, true, (35343/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [48, 85, 15], ⟨259, true, (202027/500000)⟩⟩, ⟨.polynomial 46, [29, 86, 31], ⟨269, true, (23149/62500)⟩⟩, ⟨.polynomial 48, [84, 45, 26], ⟨359, true, (434903/1000000)⟩⟩, ⟨.polynomial 64, [81, 48, 28], ⟨145, true, (378293/1000000)⟩⟩, ⟨.polynomial 49, [82, 27, 77], ⟨457, true, (37247/125000)⟩⟩, ⟨.polynomial 2, [101, 12, 39, 45, 76], ⟨123, true, (284369/1000000)⟩⟩, ⟨.polynomial 3, [0, 60, 94, 13, 72], ⟨138, true, (71869/500000)⟩⟩, ⟨.polynomial 4, [59, 0, 90, 14, 40], ⟨358, true, (139409/1000000)⟩⟩]
def state43 : List Endpoint := [⟨358, true, (139409/1000000)⟩, ⟨138, true, (71869/500000)⟩, ⟨123, true, (284369/1000000)⟩, ⟨457, true, (37247/125000)⟩, ⟨145, true, (378293/1000000)⟩, ⟨359, true, (434903/1000000)⟩, ⟨269, true, (23149/62500)⟩, ⟨259, true, (202027/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 5, [92, 85, 91, 4, 39], ⟨148, true, (260829/1000000)⟩⟩, ⟨.polynomial 6, [103, 91, 15, 95, 75], ⟨56, true, (23757/250000)⟩⟩, ⟨.polynomial 7, [10, 92, 96, 17, 76], ⟨156, true, (142647/1000000)⟩⟩, ⟨.polynomial 50, [97, 8, 10, 93, 77], ⟨569, true, (21311/200000)⟩⟩, ⟨.polynomial 65, [19, 89, 4, 8, 71], ⟨345, true, (29203/200000)⟩⟩, ⟨.polynomial 52, [7, 89, 100, 94, 46], ⟨127, true, (117081/1000000)⟩⟩, ⟨.polynomial 53, [21, 90, 95, 10, 47], ⟨157, true, (1623/10000)⟩⟩, ⟨.polynomial 54, [19, 97, 60, 21, 18, 2, 47], ⟨46, true, (203387/1000000)⟩⟩]
def state44 : List Endpoint := [⟨46, true, (203387/1000000)⟩, ⟨157, true, (1623/10000)⟩, ⟨127, true, (117081/1000000)⟩, ⟨345, true, (29203/200000)⟩, ⟨569, true, (21311/200000)⟩, ⟨156, true, (142647/1000000)⟩, ⟨56, true, (23757/250000)⟩, ⟨148, true, (260829/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨46, true, (203387/1000000)⟩, ⟨157, true, (1623/10000)⟩, ⟨127, true, (117081/1000000)⟩, ⟨345, true, (29203/200000)⟩, ⟨569, true, (21311/200000)⟩, ⟨156, true, (142647/1000000)⟩, ⟨56, true, (23757/250000)⟩, ⟨148, true, (260829/1000000)⟩, ⟨358, true, (139409/1000000)⟩, ⟨138, true, (71869/500000)⟩, ⟨123, true, (284369/1000000)⟩, ⟨457, true, (37247/125000)⟩, ⟨145, true, (378293/1000000)⟩, ⟨359, true, (434903/1000000)⟩, ⟨269, true, (23149/62500)⟩, ⟨249, true, (129869/250000)⟩, ⟨69, true, (84381/250000)⟩, ⟨45, true, (9759/25000)⟩, ⟨135, true, (35343/50000)⟩, ⟨167, true, (10701/100000)⟩, ⟨136, true, (25233/62500)⟩, ⟨26, true, (68211/500000)⟩, ⟨36, true, (379893/1000000)⟩, ⟨169, true, (61491/500000)⟩, ⟨468, true, (55621/500000)⟩, ⟨16, false, (284841/500000)⟩, ⟨579, true, (8697/50000)⟩, ⟨357, false, (288467/500000)⟩, ⟨27, true, (103633/1000000)⟩, ⟨17, true, (65329/500000)⟩, ⟨67, true, (56071/500000)⟩, ⟨347, true, (45451/200000)⟩, ⟨135, false, (427133/500000)⟩, ⟨13, true, (77079/200000)⟩, ⟨357, true, (46333/125000)⟩, ⟨235, true, (461693/1000000)⟩, ⟨146, true, (142687/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 43, 48, 50, 55, 56, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [53, 35, 14, 3, 15, 60, 40], ⟨246, true, (49619/250000)⟩⟩, ⟨.polynomial 56, [18, 60, 12, 34, 70, 63, 33], ⟨47, true, (225261/1000000)⟩⟩, ⟨.polynomial 57, [74, 56, 71, 67, 30, 14, 49], ⟨257, true, (68583/500000)⟩⟩, ⟨.polynomial 16, [38, 39, 63, 68, 67, 65, 42], ⟨236, true, (276119/1000000)⟩⟩, ⟨.polynomial 17, [64, 58, 55, 66, 38, 40, 43], ⟨367, true, (92471/500000)⟩⟩, ⟨.polynomial 18, [23, 29, 14, 61, 13, 41, 42], ⟨346, true, (137901/1000000)⟩⟩, ⟨.polynomial 19, [24, 59, 58, 0, 64, 62, 46], ⟨146, true, (17841/125000)⟩⟩, ⟨.polynomial 20, [59, 38, 65, 18, 20, 61, 39], ⟨479, true, (169403/1000000)⟩⟩]
def state45 : List Endpoint := [⟨479, true, (169403/1000000)⟩, ⟨146, true, (17841/125000)⟩, ⟨346, true, (137901/1000000)⟩, ⟨367, true, (92471/500000)⟩, ⟨236, true, (276119/1000000)⟩, ⟨257, true, (68583/500000)⟩, ⟨47, true, (225261/1000000)⟩, ⟨246, true, (49619/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 24, [11, 31, 26, 61, 70, 12, 47], ⟨369, true, (235617/1000000)⟩⟩, ⟨.polynomial 67, [31, 15, 69], ⟨35, true, (567921/1000000)⟩⟩, ⟨.polynomial 68, [8, 39, 64], ⟨14, true, (448919/1000000)⟩⟩, ⟨.polynomial 26, [80, 40, 12], ⟨15, true, (192979/500000)⟩⟩, ⟨.polynomial 27, [8, 76, 72], ⟨235, true, (462119/1000000)⟩⟩, ⟨.polynomial 29, [12, 77, 69], ⟨245, true, (96119/250000)⟩⟩, ⟨.polynomial 58, [11, 16, 15], ⟨125, true, (416547/1000000)⟩⟩, ⟨.polynomial 59, [12, 78, 41], ⟨259, true, (202053/500000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (202053/500000)⟩, ⟨125, true, (416547/1000000)⟩, ⟨245, true, (96119/250000)⟩, ⟨235, true, (462119/1000000)⟩, ⟨15, true, (192979/500000)⟩, ⟨14, true, (448919/1000000)⟩, ⟨35, true, (567921/1000000)⟩, ⟨369, true, (235617/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 31, [76, 11, 67], ⟨357, true, (185471/500000)⟩⟩, ⟨.polynomial 32, [77, 8, 21], ⟨359, true, (108793/250000)⟩⟩, ⟨.polynomial 34, [74, 11, 23], ⟨145, true, (3027/8000)⟩⟩, ⟨.polynomial 60, [75, 72, 23], ⟨459, true, (58511/200000)⟩⟩, ⟨.polynomial 61, [7, 47], ⟨237, true, (201501/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (192979/500000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (4973/8000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (170797/200000)⟩⟩]
def state47 : List Endpoint := [⟨135, false, (170797/200000)⟩, ⟨134, false, (4973/8000)⟩, ⟨13, true, (192979/500000)⟩, ⟨237, true, (201501/1000000)⟩, ⟨459, true, (58511/200000)⟩, ⟨145, true, (3027/8000)⟩, ⟨359, true, (108793/250000)⟩, ⟨357, true, (185471/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [42], ⟨345, false, (14657/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [72, 79, 54, 23, 41, 78, 48], ⟨679, true, (66267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 27, 55, 95, 99, 12, 91], ⟨247, true, (257779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 53, 94, 96, 48, 91, 41], ⟨267, true, (145167/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [53, 47, 58, 57, 98, 90, 22], ⟨347, true, (227643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [73, 89, 93, 25, 101, 19], ⟨56, true, (95039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [74, 90, 94, 26, 15, 48], ⟨156, true, (142683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [75, 91, 95, 27, 15, 13], ⟨569, true, (26649/250000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (26649/250000)⟩, ⟨156, true, (142683/1000000)⟩, ⟨56, true, (95039/1000000)⟩, ⟨347, true, (227643/1000000)⟩, ⟨267, true, (145167/1000000)⟩, ⟨247, true, (257779/1000000)⟩, ⟨679, true, (66267/500000)⟩, ⟨345, false, (14657/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨569, true, (26649/250000)⟩, ⟨156, true, (142683/1000000)⟩, ⟨56, true, (95039/1000000)⟩, ⟨347, true, (227643/1000000)⟩, ⟨267, true, (145167/1000000)⟩, ⟨247, true, (257779/1000000)⟩, ⟨679, true, (66267/500000)⟩, ⟨345, false, (14657/50000)⟩, ⟨135, false, (170797/200000)⟩, ⟨134, false, (4973/8000)⟩, ⟨13, true, (192979/500000)⟩, ⟨237, true, (201501/1000000)⟩, ⟨459, true, (58511/200000)⟩, ⟨145, true, (3027/8000)⟩, ⟨359, true, (108793/250000)⟩, ⟨357, true, (185471/500000)⟩, ⟨235, true, (462119/1000000)⟩, ⟨14, true, (448919/1000000)⟩, ⟨35, true, (567921/1000000)⟩, ⟨369, true, (235617/1000000)⟩, ⟨479, true, (169403/1000000)⟩, ⟨146, true, (17841/125000)⟩, ⟨346, true, (137901/1000000)⟩, ⟨367, true, (92471/500000)⟩, ⟨257, true, (68583/500000)⟩, ⟨47, true, (225261/1000000)⟩, ⟨246, true, (49619/250000)⟩, ⟨46, true, (203387/1000000)⟩, ⟨345, true, (29203/200000)⟩, ⟨148, true, (260829/1000000)⟩, ⟨358, true, (139409/1000000)⟩, ⟨123, true, (284369/1000000)⟩, ⟨135, true, (35343/50000)⟩, ⟨136, true, (25233/62500)⟩, ⟨27, true, (103633/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 39, 40, 42, 50, 52, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [41, 55, 61, 11, 26, 22, 51], ⟨467, true, (112099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 55, 63, 27, 35, 26, 68], ⟨67, true, (112291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 22, 63, 7, 71, 19, 68], ⟨17, true, (65407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [12, 55, 60, 6, 75, 74, 72], ⟨27, true, (103637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 56, 61, 7, 35, 67], ⟨127, true, (58557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [14, 57, 62, 8, 33, 13], ⟨357, false, (115323/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 58, 63, 9, 13, 43], ⟨457, false, (433497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 59, 64, 10, 39, 20], ⟨157, true, (162359/1000000)⟩⟩]
def state49 : List Endpoint := [⟨157, true, (162359/1000000)⟩, ⟨457, false, (433497/1000000)⟩, ⟨357, false, (115323/200000)⟩, ⟨127, true, (58557/500000)⟩, ⟨27, true, (103637/1000000)⟩, ⟨17, true, (65407/500000)⟩, ⟨67, true, (112291/1000000)⟩, ⟨467, true, (112099/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 60, 65, 11, 22, 20, 58], ⟨579, true, (87023/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [17, 10, 42, 67, 55, 53], ⟨16, false, (28483/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 11, 43, 68, 69, 63, 39], ⟨468, true, (27819/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 60, 34, 69, 67, 61, 59], ⟨169, true, (122999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [49, 13, 33, 66, 80, 30, 22], ⟨36, true, (380207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 62, 12, 67, 84, 83, 9], ⟨26, true, (136449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 14, 65, 68, 74, 46, 70], ⟨136, true, (100943/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [51, 15, 66, 69, 67, 7, 63], ⟨167, true, (53513/500000)⟩⟩]
def state50 : List Endpoint := [⟨167, true, (53513/500000)⟩, ⟨136, true, (100943/250000)⟩, ⟨26, true, (136449/1000000)⟩, ⟨36, true, (380207/1000000)⟩, ⟨169, true, (122999/1000000)⟩, ⟨468, true, (27819/250000)⟩, ⟨16, false, (28483/50000)⟩, ⟨579, true, (87023/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [65, 0], ⟨135, true, (176719/250000)⟩⟩, ⟨.polynomial 66, [4, 19, 75], ⟨35, true, (284123/500000)⟩⟩, ⟨.polynomial 69, [45, 20, 72], ⟨45, true, (195713/500000)⟩⟩, ⟨.polynomial 41, [44, 16, 71], ⟨14, true, (17963/40000)⟩⟩, ⟨.polynomial 42, [17, 18, 4], ⟨16, true, (350131/1000000)⟩⟩, ⟨.polynomial 62, [19, 86, 27], ⟨69, true, (13513/40000)⟩⟩, ⟨.polynomial 44, [27, 83, 42], ⟨249, true, (260091/500000)⟩⟩, ⟨.polynomial 63, [47, 18, 15], ⟨125, true, (416639/1000000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (416639/1000000)⟩, ⟨249, true, (260091/500000)⟩, ⟨69, true, (13513/40000)⟩, ⟨16, true, (350131/1000000)⟩, ⟨14, true, (17963/40000)⟩, ⟨45, true, (195713/500000)⟩, ⟨35, true, (284123/500000)⟩, ⟨135, true, (176719/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 45, [48, 85, 15], ⟨259, true, (101053/250000)⟩⟩, ⟨.polynomial 46, [29, 86, 31], ⟨269, true, (370701/1000000)⟩⟩, ⟨.polynomial 48, [84, 45, 26], ⟨359, true, (435213/1000000)⟩⟩, ⟨.polynomial 64, [81, 48, 28], ⟨145, true, (378411/1000000)⟩⟩, ⟨.polynomial 49, [82, 27, 77], ⟨457, true, (298099/1000000)⟩⟩, ⟨.polynomial 2, [101, 12, 39, 45, 76], ⟨123, true, (142433/500000)⟩⟩, ⟨.polynomial 3, [0, 60, 94, 13, 72], ⟨138, true, (28803/200000)⟩⟩, ⟨.polynomial 4, [59, 0, 90, 14, 40], ⟨358, true, (69791/500000)⟩⟩]
def state52 : List Endpoint := [⟨358, true, (69791/500000)⟩, ⟨138, true, (28803/200000)⟩, ⟨123, true, (142433/500000)⟩, ⟨457, true, (298099/1000000)⟩, ⟨145, true, (378411/1000000)⟩, ⟨359, true, (435213/1000000)⟩, ⟨269, true, (370701/1000000)⟩, ⟨259, true, (101053/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 5, [92, 85, 91, 4, 39], ⟨148, true, (260911/1000000)⟩⟩, ⟨.polynomial 6, [103, 91, 15, 95, 75], ⟨56, true, (2377/25000)⟩⟩, ⟨.polynomial 7, [10, 92, 96, 17, 76], ⟨156, true, (17837/125000)⟩⟩, ⟨.polynomial 50, [97, 8, 10, 93, 77], ⟨569, true, (53307/500000)⟩⟩, ⟨.polynomial 65, [19, 89, 4, 8, 71], ⟨345, true, (73059/500000)⟩⟩, ⟨.polynomial 52, [7, 89, 100, 94, 46], ⟨127, true, (117189/1000000)⟩⟩, ⟨.polynomial 53, [21, 90, 95, 10, 47], ⟨157, true, (162367/1000000)⟩⟩, ⟨.polynomial 54, [19, 97, 60, 21, 18, 2, 47], ⟨46, true, (25473/125000)⟩⟩]
def state53 : List Endpoint := [⟨46, true, (25473/125000)⟩, ⟨157, true, (162367/1000000)⟩, ⟨127, true, (117189/1000000)⟩, ⟨345, true, (73059/500000)⟩, ⟨569, true, (53307/500000)⟩, ⟨156, true, (17837/125000)⟩, ⟨56, true, (2377/25000)⟩, ⟨148, true, (260911/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨46, true, (25473/125000)⟩, ⟨157, true, (162367/1000000)⟩, ⟨127, true, (117189/1000000)⟩, ⟨345, true, (73059/500000)⟩, ⟨569, true, (53307/500000)⟩, ⟨156, true, (17837/125000)⟩, ⟨56, true, (2377/25000)⟩, ⟨148, true, (260911/1000000)⟩, ⟨358, true, (69791/500000)⟩, ⟨138, true, (28803/200000)⟩, ⟨123, true, (142433/500000)⟩, ⟨457, true, (298099/1000000)⟩, ⟨145, true, (378411/1000000)⟩, ⟨359, true, (435213/1000000)⟩, ⟨269, true, (370701/1000000)⟩, ⟨249, true, (260091/500000)⟩, ⟨69, true, (13513/40000)⟩, ⟨45, true, (195713/500000)⟩, ⟨135, true, (176719/250000)⟩, ⟨167, true, (53513/500000)⟩, ⟨136, true, (100943/250000)⟩, ⟨26, true, (136449/1000000)⟩, ⟨36, true, (380207/1000000)⟩, ⟨169, true, (122999/1000000)⟩, ⟨468, true, (27819/250000)⟩, ⟨16, false, (28483/50000)⟩, ⟨579, true, (87023/500000)⟩, ⟨357, false, (115323/200000)⟩, ⟨27, true, (103637/1000000)⟩, ⟨17, true, (65407/500000)⟩, ⟨67, true, (112291/1000000)⟩, ⟨347, true, (227643/1000000)⟩, ⟨135, false, (170797/200000)⟩, ⟨13, true, (192979/500000)⟩, ⟨357, true, (185471/500000)⟩, ⟨235, true, (462119/1000000)⟩, ⟨146, true, (17841/125000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 43, 48, 50, 55, 56, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 55, [53, 35, 14, 3, 15, 60, 40], ⟨246, true, (39747/200000)⟩⟩, ⟨.polynomial 56, [18, 60, 12, 34, 70, 63, 33], ⟨47, true, (225703/1000000)⟩⟩, ⟨.polynomial 57, [74, 56, 71, 67, 30, 14, 49], ⟨257, true, (27437/200000)⟩⟩, ⟨.polynomial 16, [38, 39, 63, 68, 67, 65, 42], ⟨236, true, (138131/500000)⟩⟩, ⟨.polynomial 17, [64, 58, 55, 66, 38, 40, 43], ⟨367, true, (185041/1000000)⟩⟩, ⟨.polynomial 18, [23, 29, 14, 61, 13, 41, 42], ⟨346, true, (69001/500000)⟩⟩, ⟨.polynomial 19, [24, 59, 58, 0, 64, 62, 46], ⟨146, true, (71371/500000)⟩⟩, ⟨.polynomial 20, [59, 38, 65, 18, 20, 61, 39], ⟨479, true, (6783/40000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (6783/40000)⟩, ⟨146, true, (71371/500000)⟩, ⟨346, true, (69001/500000)⟩, ⟨367, true, (185041/1000000)⟩, ⟨236, true, (138131/500000)⟩, ⟨257, true, (27437/200000)⟩, ⟨47, true, (225703/1000000)⟩, ⟨246, true, (39747/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 24, [11, 31, 26, 61, 70, 12, 47], ⟨369, true, (117847/500000)⟩⟩, ⟨.polynomial 67, [31, 15, 69], ⟨35, true, (568287/1000000)⟩⟩, ⟨.polynomial 68, [8, 39, 64], ⟨14, true, (449517/1000000)⟩⟩, ⟨.polynomial 26, [80, 40, 12], ⟨15, true, (386181/1000000)⟩⟩, ⟨.polynomial 27, [8, 76, 72], ⟨235, true, (231131/500000)⟩⟩, ⟨.polynomial 29, [12, 77, 69], ⟨245, true, (76947/200000)⟩⟩, ⟨.polynomial 58, [11, 16, 15], ⟨125, true, (416741/1000000)⟩⟩, ⟨.polynomial 59, [12, 78, 41], ⟨259, true, (404231/1000000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (404231/1000000)⟩, ⟨125, true, (416741/1000000)⟩, ⟨245, true, (76947/200000)⟩, ⟨235, true, (231131/500000)⟩, ⟨15, true, (386181/1000000)⟩, ⟨14, true, (449517/1000000)⟩, ⟨35, true, (568287/1000000)⟩, ⟨369, true, (117847/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 31, [76, 11, 67], ⟨357, true, (371041/1000000)⟩⟩, ⟨.polynomial 32, [77, 8, 21], ⟨359, true, (108827/250000)⟩⟩, ⟨.polynomial 34, [74, 11, 23], ⟨145, true, (189219/500000)⟩⟩, ⟨.polynomial 60, [75, 72, 23], ⟨459, true, (146307/500000)⟩⟩, ⟨.polynomial 61, [7, 47], ⟨237, true, (201707/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (386181/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (310781/500000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (426941/500000)⟩⟩]
def state56 : List Endpoint := [⟨135, false, (426941/500000)⟩, ⟨134, false, (310781/500000)⟩, ⟨13, true, (386181/1000000)⟩, ⟨237, true, (201707/1000000)⟩, ⟨459, true, (146307/500000)⟩, ⟨145, true, (189219/500000)⟩, ⟨359, true, (108827/250000)⟩, ⟨357, true, (371041/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 39, [42], ⟨345, false, (73281/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [72, 79, 54, 23, 41, 78, 48], ⟨679, true, (66297/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 27, 55, 95, 99, 12, 91], ⟨247, true, (128943/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 53, 94, 96, 48, 91, 41], ⟨267, true, (36307/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [53, 47, 58, 57, 98, 90, 22], ⟨347, true, (227793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [73, 89, 93, 25, 101, 19], ⟨56, true, (19017/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [74, 90, 94, 26, 15, 48], ⟨156, true, (142709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [75, 91, 95, 27, 15, 13], ⟨569, true, (106629/1000000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (106629/1000000)⟩, ⟨156, true, (142709/1000000)⟩, ⟨56, true, (19017/200000)⟩, ⟨347, true, (227793/1000000)⟩, ⟨267, true, (36307/250000)⟩, ⟨247, true, (128943/500000)⟩, ⟨679, true, (66297/500000)⟩, ⟨345, false, (73281/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨569, true, (106629/1000000)⟩, ⟨156, true, (142709/1000000)⟩, ⟨56, true, (19017/200000)⟩, ⟨347, true, (227793/1000000)⟩, ⟨267, true, (36307/250000)⟩, ⟨247, true, (128943/500000)⟩, ⟨679, true, (66297/500000)⟩, ⟨345, false, (73281/250000)⟩, ⟨135, false, (426941/500000)⟩, ⟨134, false, (310781/500000)⟩, ⟨13, true, (386181/1000000)⟩, ⟨237, true, (201707/1000000)⟩, ⟨459, true, (146307/500000)⟩, ⟨145, true, (189219/500000)⟩, ⟨359, true, (108827/250000)⟩, ⟨357, true, (371041/1000000)⟩, ⟨235, true, (231131/500000)⟩, ⟨14, true, (449517/1000000)⟩, ⟨35, true, (568287/1000000)⟩, ⟨369, true, (117847/500000)⟩, ⟨479, true, (6783/40000)⟩, ⟨146, true, (71371/500000)⟩, ⟨346, true, (69001/500000)⟩, ⟨367, true, (185041/1000000)⟩, ⟨257, true, (27437/200000)⟩, ⟨47, true, (225703/1000000)⟩, ⟨246, true, (39747/200000)⟩, ⟨46, true, (25473/125000)⟩, ⟨345, true, (73059/500000)⟩, ⟨148, true, (260911/1000000)⟩, ⟨358, true, (69791/500000)⟩, ⟨123, true, (142433/500000)⟩, ⟨135, true, (176719/250000)⟩, ⟨136, true, (100943/250000)⟩, ⟨27, true, (103637/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 39, 40, 42, 50, 52, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [41, 55, 61, 11, 26, 22, 51], ⟨467, true, (7009/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 55, 63, 27, 35, 26, 68], ⟨67, true, (3511/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 22, 63, 7, 71, 19, 68], ⟨17, true, (130877/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [12, 55, 60, 6, 75, 74, 72], ⟨27, true, (51819/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 56, 61, 7, 35, 67], ⟨127, true, (293/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [14, 57, 62, 8, 33, 13], ⟨357, false, (576499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 58, 63, 9, 13, 43], ⟨457, false, (216741/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 59, 64, 10, 39, 20], ⟨157, true, (162387/1000000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (162387/1000000)⟩, ⟨457, false, (216741/500000)⟩, ⟨357, false, (576499/1000000)⟩, ⟨127, true, (293/2500)⟩, ⟨27, true, (51819/500000)⟩, ⟨17, true, (130877/1000000)⟩, ⟨67, true, (3511/31250)⟩, ⟨467, true, (7009/62500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 60, 65, 11, 22, 20, 58], ⟨579, true, (43521/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [17, 10, 42, 67, 55, 53], ⟨16, false, (569651/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 11, 43, 68, 69, 63, 39], ⟨468, true, (111287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 60, 34, 69, 67, 61, 59], ⟨169, true, (24601/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [49, 13, 33, 66, 80, 30, 22], ⟨36, true, (76069/200000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 62, 12, 67, 84, 83, 9], ⟨26, true, (136459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 14, 65, 68, 74, 46, 70], ⟨136, true, (403787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [51, 15, 66, 69, 67, 7, 63], ⟨167, true, (13379/125000)⟩⟩]
def state59 : List Endpoint := [⟨167, true, (13379/125000)⟩, ⟨136, true, (403787/1000000)⟩, ⟨26, true, (136459/1000000)⟩, ⟨36, true, (76069/200000)⟩, ⟨169, true, (24601/200000)⟩, ⟨468, true, (111287/1000000)⟩, ⟨16, false, (569651/1000000)⟩, ⟨579, true, (43521/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 40, [65, 0], ⟨135, true, (353441/500000)⟩⟩, ⟨.polynomial 66, [4, 19, 75], ⟨35, true, (56843/100000)⟩⟩, ⟨.polynomial 69, [45, 20, 72], ⟨45, true, (391869/1000000)⟩⟩, ⟨.polynomial 41, [44, 16, 71], ⟨14, true, (22479/50000)⟩⟩, ⟨.polynomial 42, [17, 18, 4], ⟨16, true, (350261/1000000)⟩⟩, ⟨.polynomial 62, [19, 86, 27], ⟨69, true, (168973/500000)⟩⟩, ⟨.polynomial 44, [27, 83, 42], ⟨249, true, (520461/1000000)⟩⟩, ⟨.polynomial 63, [47, 18, 15], ⟨125, true, (104193/250000)⟩⟩]
def state60 : List Endpoint := [⟨125, true, (104193/250000)⟩, ⟨249, true, (520461/1000000)⟩, ⟨69, true, (168973/500000)⟩, ⟨16, true, (350261/1000000)⟩, ⟨14, true, (22479/50000)⟩, ⟨45, true, (391869/1000000)⟩, ⟨35, true, (56843/100000)⟩, ⟨135, true, (353441/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 45, [48, 85, 15], ⟨259, true, (404269/1000000)⟩⟩, ⟨.polynomial 46, [29, 86, 31], ⟨269, true, (185411/500000)⟩⟩, ⟨.polynomial 48, [84, 45, 26], ⟨359, true, (435323/1000000)⟩⟩, ⟨.polynomial 64, [81, 48, 28], ⟨145, true, (378451/1000000)⟩⟩, ⟨.polynomial 49, [82, 27, 77], ⟨457, true, (9317/31250)⟩⟩, ⟨.polynomial 2, [101, 12, 39, 45, 76], ⟨123, true, (285051/1000000)⟩⟩, ⟨.polynomial 3, [0, 60, 94, 13, 72], ⟨138, true, (72059/500000)⟩⟩, ⟨.polynomial 4, [59, 0, 90, 14, 40], ⟨358, true, (27929/200000)⟩⟩]
def state61 : List Endpoint := [⟨358, true, (27929/200000)⟩, ⟨138, true, (72059/500000)⟩, ⟨123, true, (285051/1000000)⟩, ⟨457, true, (9317/31250)⟩, ⟨145, true, (378451/1000000)⟩, ⟨359, true, (435323/1000000)⟩, ⟨269, true, (185411/500000)⟩, ⟨259, true, (404269/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 5, [92, 85, 91, 4, 39], ⟨148, true, (130469/500000)⟩⟩, ⟨.polynomial 6, [103, 91, 15, 95, 75], ⟨56, true, (1486/15625)⟩⟩, ⟨.polynomial 7, [10, 92, 96, 17, 76], ⟨156, true, (71357/500000)⟩⟩, ⟨.polynomial 50, [97, 8, 10, 93, 77], ⟨569, true, (21327/200000)⟩⟩, ⟨.polynomial 65, [19, 89, 4, 8, 71], ⟨345, true, (29231/200000)⟩⟩, ⟨.polynomial 52, [7, 89, 100, 94, 46], ⟨127, true, (29307/250000)⟩⟩, ⟨.polynomial 53, [21, 90, 95, 10, 47], ⟨157, true, (16239/100000)⟩⟩, ⟨.polynomial 54, [19, 97, 60, 21, 18, 2, 47], ⟨46, true, (203941/1000000)⟩⟩]
def state62 : List Endpoint := [⟨46, true, (203941/1000000)⟩, ⟨157, true, (16239/100000)⟩, ⟨127, true, (29307/250000)⟩, ⟨345, true, (29231/200000)⟩, ⟨569, true, (21327/200000)⟩, ⟨156, true, (71357/500000)⟩, ⟨56, true, (1486/15625)⟩, ⟨148, true, (130469/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨46, true, (203941/1000000)⟩, ⟨157, true, (16239/100000)⟩, ⟨127, true, (29307/250000)⟩, ⟨345, true, (29231/200000)⟩, ⟨569, true, (21327/200000)⟩, ⟨156, true, (71357/500000)⟩, ⟨56, true, (1486/15625)⟩, ⟨148, true, (130469/500000)⟩, ⟨358, true, (27929/200000)⟩, ⟨138, true, (72059/500000)⟩, ⟨123, true, (285051/1000000)⟩, ⟨457, true, (9317/31250)⟩, ⟨145, true, (378451/1000000)⟩, ⟨359, true, (435323/1000000)⟩, ⟨269, true, (185411/500000)⟩, ⟨249, true, (520461/1000000)⟩, ⟨69, true, (168973/500000)⟩, ⟨45, true, (391869/1000000)⟩, ⟨135, true, (353441/500000)⟩, ⟨167, true, (13379/125000)⟩, ⟨136, true, (403787/1000000)⟩, ⟨26, true, (136459/1000000)⟩, ⟨36, true, (76069/200000)⟩, ⟨169, true, (24601/200000)⟩, ⟨468, true, (111287/1000000)⟩, ⟨16, false, (569651/1000000)⟩, ⟨579, true, (43521/250000)⟩, ⟨357, false, (576499/1000000)⟩, ⟨27, true, (51819/500000)⟩, ⟨17, true, (130877/1000000)⟩, ⟨67, true, (3511/31250)⟩, ⟨347, true, (227793/1000000)⟩, ⟨135, false, (426941/500000)⟩, ⟨13, true, (386181/1000000)⟩, ⟨357, true, (371041/1000000)⟩, ⟨235, true, (231131/500000)⟩, ⟨146, true, (71371/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 43, 48, 50, 55, 56, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 55, [53, 35, 14, 3, 15, 60, 40], ⟨246, true, (198831/1000000)⟩⟩, ⟨.polynomial 56, [18, 60, 12, 34, 70, 63, 33], ⟨47, true, (225877/1000000)⟩⟩, ⟨.polynomial 57, [74, 56, 71, 67, 30, 14, 49], ⟨257, true, (137191/1000000)⟩⟩, ⟨.polynomial 16, [38, 39, 63, 68, 67, 65, 42], ⟨236, true, (276311/1000000)⟩⟩, ⟨.polynomial 17, [64, 58, 55, 66, 38, 40, 43], ⟨367, true, (46269/250000)⟩⟩, ⟨.polynomial 18, [23, 29, 14, 61, 13, 41, 42], ⟨346, true, (69019/500000)⟩⟩, ⟨.polynomial 19, [24, 59, 58, 0, 64, 62, 46], ⟨146, true, (35687/250000)⟩⟩, ⟨.polynomial 20, [59, 38, 65, 18, 20, 61, 39], ⟨479, true, (169639/1000000)⟩⟩]
def state63 : List Endpoint := [⟨479, true, (169639/1000000)⟩, ⟨146, true, (35687/250000)⟩, ⟨346, true, (69019/500000)⟩, ⟨367, true, (46269/250000)⟩, ⟨236, true, (276311/1000000)⟩, ⟨257, true, (137191/1000000)⟩, ⟨47, true, (225877/1000000)⟩, ⟨246, true, (198831/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 24, [11, 31, 26, 61, 70, 12, 47], ⟨369, true, (117861/500000)⟩⟩, ⟨.polynomial 67, [31, 15, 69], ⟨35, true, (568449/1000000)⟩⟩, ⟨.polynomial 68, [8, 39, 64], ⟨14, true, (224877/500000)⟩⟩, ⟨.polynomial 26, [80, 40, 12], ⟨15, true, (386267/1000000)⟩⟩, ⟨.polynomial 27, [8, 76, 72], ⟨235, true, (462311/1000000)⟩⟩, ⟨.polynomial 29, [12, 77, 69], ⟨245, true, (384831/1000000)⟩⟩, ⟨.polynomial 58, [11, 16, 15], ⟨125, true, (416809/1000000)⟩⟩, ⟨.polynomial 59, [12, 78, 41], ⟨259, true, (16171/40000)⟩⟩]
def state64 : List Endpoint := [⟨259, true, (16171/40000)⟩, ⟨125, true, (416809/1000000)⟩, ⟨245, true, (384831/1000000)⟩, ⟨235, true, (462311/1000000)⟩, ⟨15, true, (386267/1000000)⟩, ⟨14, true, (224877/500000)⟩, ⟨35, true, (568449/1000000)⟩, ⟨369, true, (117861/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 31, [76, 11, 67], ⟨357, true, (92769/250000)⟩⟩, ⟨.polynomial 32, [77, 8, 21], ⟨359, true, (435357/1000000)⟩⟩, ⟨.polynomial 34, [74, 11, 23], ⟨145, true, (189231/500000)⟩⟩, ⟨.polynomial 60, [75, 72, 23], ⟨459, true, (58527/200000)⟩⟩, ⟨.polynomial 61, [7, 47], ⟨237, true, (201781/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (386267/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (310769/500000)⟩⟩, ⟨.polynomial 39, [26], ⟨135, false, (170769/200000)⟩⟩]
def state65 : List Endpoint := [⟨135, false, (170769/200000)⟩, ⟨134, false, (310769/500000)⟩, ⟨13, true, (386267/1000000)⟩, ⟨237, true, (201781/1000000)⟩, ⟨459, true, (58527/200000)⟩, ⟨145, true, (189231/500000)⟩, ⟨359, true, (435357/1000000)⟩, ⟨357, true, (92769/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 39, [42], ⟨345, false, (146559/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [72, 79, 54, 23, 41, 78, 48], ⟨679, true, (66309/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 27, 55, 95, 99, 12, 91], ⟨247, true, (32241/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 53, 94, 96, 48, 91, 41], ⟨267, true, (145251/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [53, 47, 58, 57, 98, 90, 22], ⟨347, true, (227851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [73, 89, 93, 25, 101, 19], ⟨56, true, (47553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [74, 90, 94, 26, 15, 48], ⟨156, true, (142719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [75, 91, 95, 27, 15, 13], ⟨569, true, (106641/1000000)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (106641/1000000)⟩, ⟨156, true, (142719/1000000)⟩, ⟨56, true, (47553/500000)⟩, ⟨347, true, (227851/1000000)⟩, ⟨267, true, (145251/1000000)⟩, ⟨247, true, (32241/125000)⟩, ⟨679, true, (66309/500000)⟩, ⟨345, false, (146559/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨569, true, (106641/1000000)⟩, ⟨156, true, (142719/1000000)⟩, ⟨56, true, (47553/500000)⟩, ⟨347, true, (227851/1000000)⟩, ⟨267, true, (145251/1000000)⟩, ⟨247, true, (32241/125000)⟩, ⟨679, true, (66309/500000)⟩, ⟨345, false, (146559/500000)⟩, ⟨135, false, (170769/200000)⟩, ⟨134, false, (310769/500000)⟩, ⟨13, true, (386267/1000000)⟩, ⟨237, true, (201781/1000000)⟩, ⟨459, true, (58527/200000)⟩, ⟨145, true, (189231/500000)⟩, ⟨359, true, (435357/1000000)⟩, ⟨357, true, (92769/250000)⟩, ⟨235, true, (462311/1000000)⟩, ⟨14, true, (224877/500000)⟩, ⟨35, true, (568449/1000000)⟩, ⟨369, true, (117861/500000)⟩, ⟨479, true, (169639/1000000)⟩, ⟨146, true, (35687/250000)⟩, ⟨346, true, (69019/500000)⟩, ⟨367, true, (46269/250000)⟩, ⟨257, true, (137191/1000000)⟩, ⟨47, true, (225877/1000000)⟩, ⟨246, true, (198831/1000000)⟩, ⟨46, true, (203941/1000000)⟩, ⟨345, true, (29231/200000)⟩, ⟨148, true, (130469/500000)⟩, ⟨358, true, (27929/200000)⟩, ⟨123, true, (285051/1000000)⟩, ⟨135, true, (353441/500000)⟩, ⟨136, true, (403787/1000000)⟩, ⟨27, true, (51819/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 39, 40, 42, 50, 52, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [41, 55, 61, 11, 26, 22, 51], ⟨467, true, (112161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 55, 63, 27, 35, 26, 68], ⟨67, true, (899/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 22, 63, 7, 71, 19, 68], ⟨17, true, (65451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [12, 55, 60, 6, 34, 66], ⟨127, true, (117233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [13, 56, 61, 7, 32, 12], ⟨357, false, (576457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [14, 57, 62, 8, 12, 42], ⟨457, false, (108369/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 58, 63, 9, 38, 19], ⟨157, true, (81199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 59, 64, 10, 21, 19, 57], ⟨579, true, (174097/1000000)⟩⟩]
def state67 : List Endpoint := [⟨579, true, (174097/1000000)⟩, ⟨157, true, (81199/500000)⟩, ⟨457, false, (108369/250000)⟩, ⟨357, false, (576457/1000000)⟩, ⟨127, true, (117233/1000000)⟩, ⟨17, true, (65451/500000)⟩, ⟨67, true, (899/8000)⟩, ⟨467, true, (112161/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [16, 9, 41, 66, 54, 52], ⟨16, false, (35603/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 10, 42, 67, 68, 62, 38], ⟨468, true, (111291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 59, 33, 68, 66, 60, 58], ⟨169, true, (123007/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [48, 12, 32, 65, 79, 29, 21], ⟨36, true, (95101/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 61, 11, 66, 83, 82, 46], ⟨26, true, (68231/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [49, 13, 64, 67, 73, 45, 69], ⟨136, true, (403793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [50, 14, 65, 68, 66, 7, 62], ⟨167, true, (53517/500000)⟩⟩, ⟨.polynomial 40, [64, 0], ⟨135, true, (176721/250000)⟩⟩]
def state68 : List Endpoint := [⟨135, true, (176721/250000)⟩, ⟨167, true, (53517/500000)⟩, ⟨136, true, (403793/1000000)⟩, ⟨26, true, (68231/500000)⟩, ⟨36, true, (95101/250000)⟩, ⟨169, true, (123007/1000000)⟩, ⟨468, true, (111291/1000000)⟩, ⟨16, false, (35603/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 66, [4, 18, 74], ⟨35, true, (56851/100000)⟩⟩, ⟨.polynomial 69, [44, 19, 71], ⟨45, true, (392047/1000000)⟩⟩, ⟨.polynomial 41, [43, 15, 70], ⟨14, true, (449779/1000000)⟩⟩, ⟨.polynomial 42, [16, 17, 4], ⟨16, true, (350311/1000000)⟩⟩, ⟨.polynomial 62, [18, 85, 26], ⟨69, true, (337993/1000000)⟩⟩, ⟨.polynomial 44, [26, 82, 41], ⟨249, true, (520567/1000000)⟩⟩, ⟨.polynomial 63, [46, 18, 15], ⟨125, true, (208411/500000)⟩⟩, ⟨.polynomial 45, [47, 84, 15], ⟨259, true, (6317/15625)⟩⟩]
def state69 : List Endpoint := [⟨259, true, (6317/15625)⟩, ⟨125, true, (208411/500000)⟩, ⟨249, true, (520567/1000000)⟩, ⟨69, true, (337993/1000000)⟩, ⟨16, true, (350311/1000000)⟩, ⟨14, true, (449779/1000000)⟩, ⟨45, true, (392047/1000000)⟩, ⟨35, true, (56851/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 46, [28, 85, 30], ⟨269, true, (370869/1000000)⟩⟩, ⟨.polynomial 48, [83, 44, 25], ⟨359, true, (435363/1000000)⟩⟩, ⟨.polynomial 64, [80, 47, 27], ⟨145, true, (378467/1000000)⟩⟩, ⟨.polynomial 49, [81, 26, 76], ⟨457, true, (298161/1000000)⟩⟩, ⟨.polynomial 2, [100, 12, 38, 44, 75], ⟨123, true, (891/3125)⟩⟩, ⟨.polynomial 3, [0, 59, 93, 13, 71], ⟨138, true, (36039/250000)⟩⟩, ⟨.polynomial 4, [58, 0, 89, 14, 39], ⟨358, true, (34917/250000)⟩⟩, ⟨.polynomial 5, [91, 84, 90, 4, 38], ⟨148, true, (260949/1000000)⟩⟩]
def state70 : List Endpoint := [⟨148, true, (260949/1000000)⟩, ⟨358, true, (34917/250000)⟩, ⟨138, true, (36039/250000)⟩, ⟨123, true, (891/3125)⟩, ⟨457, true, (298161/1000000)⟩, ⟨145, true, (378467/1000000)⟩, ⟨359, true, (435363/1000000)⟩, ⟨269, true, (370869/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 6, [102, 90, 15, 94, 74], ⟨56, true, (47557/500000)⟩⟩, ⟨.polynomial 7, [10, 91, 95, 17, 75], ⟨156, true, (142721/1000000)⟩⟩, ⟨.polynomial 50, [96, 8, 10, 92, 76], ⟨569, true, (106643/1000000)⟩⟩, ⟨.polynomial 65, [19, 88, 4, 8, 70], ⟨345, true, (18271/125000)⟩⟩, ⟨.polynomial 52, [7, 88, 99, 93, 45], ⟨127, true, (117243/1000000)⟩⟩, ⟨.polynomial 53, [21, 89, 94, 10, 46], ⟨157, true, (162399/1000000)⟩⟩, ⟨.polynomial 9, [98, 88, 94, 11, 46], ⟨149, true, (86013/500000)⟩⟩, ⟨.polynomial 54, [20, 97, 60, 22, 19, 3, 47], ⟨46, true, (204003/1000000)⟩⟩]
def state71 : List Endpoint := [⟨46, true, (204003/1000000)⟩, ⟨149, true, (86013/500000)⟩, ⟨157, true, (162399/1000000)⟩, ⟨127, true, (117243/1000000)⟩, ⟨345, true, (18271/125000)⟩, ⟨569, true, (106643/1000000)⟩, ⟨156, true, (142721/1000000)⟩, ⟨56, true, (47557/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨46, true, (204003/1000000)⟩, ⟨149, true, (86013/500000)⟩, ⟨157, true, (162399/1000000)⟩, ⟨127, true, (117243/1000000)⟩, ⟨345, true, (18271/125000)⟩, ⟨569, true, (106643/1000000)⟩, ⟨156, true, (142721/1000000)⟩, ⟨56, true, (47557/500000)⟩, ⟨148, true, (260949/1000000)⟩, ⟨358, true, (34917/250000)⟩, ⟨138, true, (36039/250000)⟩, ⟨123, true, (891/3125)⟩, ⟨457, true, (298161/1000000)⟩, ⟨145, true, (378467/1000000)⟩, ⟨359, true, (435363/1000000)⟩, ⟨269, true, (370869/1000000)⟩, ⟨249, true, (520567/1000000)⟩, ⟨69, true, (337993/1000000)⟩, ⟨45, true, (392047/1000000)⟩, ⟨135, true, (176721/250000)⟩, ⟨167, true, (53517/500000)⟩, ⟨136, true, (403793/1000000)⟩, ⟨26, true, (68231/500000)⟩, ⟨36, true, (95101/250000)⟩, ⟨169, true, (123007/1000000)⟩, ⟨468, true, (111291/1000000)⟩, ⟨16, false, (35603/62500)⟩, ⟨579, true, (174097/1000000)⟩, ⟨357, false, (576457/1000000)⟩, ⟨17, true, (65451/500000)⟩, ⟨67, true, (899/8000)⟩, ⟨347, true, (227851/1000000)⟩, ⟨135, false, (170769/200000)⟩, ⟨13, true, (386267/1000000)⟩, ⟨357, true, (92769/250000)⟩, ⟨235, true, (462311/1000000)⟩, ⟨146, true, (35687/250000)⟩, ⟨27, true, (51819/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 43, 48, 50, 55, 56, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 55, [54, 35, 15, 4, 16, 61, 41], ⟨246, true, (198867/1000000)⟩⟩, ⟨.polynomial 56, [19, 61, 13, 34, 71, 64, 33], ⟨47, true, (28243/125000)⟩⟩, ⟨.polynomial 57, [75, 57, 72, 68, 39, 15, 50], ⟨257, true, (137193/1000000)⟩⟩, ⟨.polynomial 16, [38, 39, 64, 69, 68, 66, 43], ⟨236, true, (34541/125000)⟩⟩, ⟨.polynomial 17, [65, 59, 56, 67, 38, 40, 44], ⟨367, true, (185089/1000000)⟩⟩, ⟨.polynomial 18, [24, 30, 15, 62, 14, 41, 43], ⟨346, true, (138051/1000000)⟩⟩, ⟨.polynomial 19, [25, 60, 59, 0, 65, 63, 47], ⟨146, true, (571/4000)⟩⟩, ⟨.polynomial 20, [60, 38, 66, 19, 21, 62, 39], ⟨479, true, (84831/500000)⟩⟩]
def state72 : List Endpoint := [⟨479, true, (84831/500000)⟩, ⟨146, true, (571/4000)⟩, ⟨346, true, (138051/1000000)⟩, ⟨367, true, (185089/1000000)⟩, ⟨236, true, (34541/125000)⟩, ⟨257, true, (137193/1000000)⟩, ⟨47, true, (28243/125000)⟩, ⟨246, true, (198867/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 24, [12, 32, 27, 62, 71, 13, 48], ⟨369, true, (58933/250000)⟩⟩, ⟨.polynomial 67, [32, 16, 70], ⟨35, true, (284259/500000)⟩⟩, ⟨.polynomial 68, [8, 39, 65], ⟨14, true, (224923/500000)⟩⟩, ⟨.polynomial 26, [81, 40, 13], ⟨15, true, (386301/1000000)⟩⟩, ⟨.polynomial 27, [8, 77, 73], ⟨235, true, (57791/125000)⟩⟩, ⟨.polynomial 29, [12, 78, 70], ⟨245, true, (384867/1000000)⟩⟩, ⟨.polynomial 58, [11, 17, 16], ⟨125, true, (83367/200000)⟩⟩, ⟨.polynomial 59, [12, 79, 42], ⟨259, true, (40429/100000)⟩⟩]
def state73 : List Endpoint := [⟨259, true, (40429/100000)⟩, ⟨125, true, (83367/200000)⟩, ⟨245, true, (384867/1000000)⟩, ⟨235, true, (57791/125000)⟩, ⟨15, true, (386301/1000000)⟩, ⟨14, true, (224923/500000)⟩, ⟨35, true, (284259/500000)⟩, ⟨369, true, (58933/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 31, [77, 11, 68], ⟨357, true, (371089/1000000)⟩⟩, ⟨.polynomial 32, [78, 8, 22], ⟨359, true, (3483/8000)⟩⟩, ⟨.polynomial 34, [75, 11, 24], ⟨145, true, (378471/1000000)⟩⟩, ⟨.polynomial 60, [76, 73, 24], ⟨459, true, (292643/1000000)⟩⟩, ⟨.polynomial 61, [7, 48], ⟨237, true, (201807/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (386301/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (621529/1000000)⟩⟩, ⟨.polynomial 39, [27], ⟨135, false, (106729/125000)⟩⟩]
def state74 : List Endpoint := [⟨135, false, (106729/125000)⟩, ⟨134, false, (621529/1000000)⟩, ⟨13, true, (386301/1000000)⟩, ⟨237, true, (201807/1000000)⟩, ⟨459, true, (292643/1000000)⟩, ⟨145, true, (378471/1000000)⟩, ⟨359, true, (3483/8000)⟩, ⟨357, true, (371089/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 39, [43], ⟨345, false, (73279/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [73, 80, 54, 23, 42, 79, 49], ⟨679, true, (132627/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 28, 55, 96, 100, 12, 92], ⟨247, true, (32243/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 54, 95, 97, 49, 92, 42], ⟨267, true, (145259/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [54, 48, 58, 57, 99, 91, 22], ⟨347, true, (7121/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [74, 90, 94, 25, 102, 19], ⟨56, true, (19023/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [75, 91, 95, 26, 15, 49], ⟨156, true, (71361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [76, 92, 96, 27, 15, 13], ⟨569, true, (21329/200000)⟩⟩]
def state75 : List Endpoint := [⟨569, true, (21329/200000)⟩, ⟨156, true, (71361/500000)⟩, ⟨56, true, (19023/200000)⟩, ⟨347, true, (7121/31250)⟩, ⟨267, true, (145259/1000000)⟩, ⟨247, true, (32243/125000)⟩, ⟨679, true, (132627/1000000)⟩, ⟨345, false, (73279/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨569, true, (21329/200000)⟩, ⟨156, true, (71361/500000)⟩, ⟨56, true, (19023/200000)⟩, ⟨347, true, (7121/31250)⟩, ⟨267, true, (145259/1000000)⟩, ⟨247, true, (32243/125000)⟩, ⟨679, true, (132627/1000000)⟩, ⟨345, false, (73279/250000)⟩, ⟨135, false, (106729/125000)⟩, ⟨134, false, (621529/1000000)⟩, ⟨13, true, (386301/1000000)⟩, ⟨237, true, (201807/1000000)⟩, ⟨459, true, (292643/1000000)⟩, ⟨145, true, (378471/1000000)⟩, ⟨359, true, (3483/8000)⟩, ⟨357, true, (371089/1000000)⟩, ⟨235, true, (57791/125000)⟩, ⟨14, true, (224923/500000)⟩, ⟨369, true, (58933/250000)⟩, ⟨479, true, (84831/500000)⟩, ⟨146, true, (571/4000)⟩, ⟨346, true, (138051/1000000)⟩, ⟨367, true, (185089/1000000)⟩, ⟨257, true, (137193/1000000)⟩, ⟨47, true, (28243/125000)⟩, ⟨246, true, (198867/1000000)⟩, ⟨46, true, (204003/1000000)⟩, ⟨149, true, (86013/500000)⟩, ⟨345, true, (18271/125000)⟩, ⟨148, true, (260949/1000000)⟩, ⟨358, true, (34917/250000)⟩, ⟨123, true, (891/3125)⟩, ⟨135, true, (176721/250000)⟩, ⟨136, true, (403793/1000000)⟩, ⟨27, true, (51819/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨249, false, (875343/1000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨13, false, (319638559401/500000000000)⟩, ⟨35, false, (856887/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 40, 41, 43, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [41, 54, 60, 11, 25, 21, 50], ⟨467, true, (112167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 54, 62, 26, 35, 25, 67], ⟨67, true, (1756/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 21, 62, 7, 70, 19, 67], ⟨17, true, (4091/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [12, 54, 59, 6, 34, 65], ⟨127, true, (23449/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [13, 55, 60, 7, 32, 12], ⟨357, false, (288221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 56, 61, 8, 37, 18], ⟨157, true, (81201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 57, 62, 9, 20, 18, 55], ⟨579, true, (87051/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [15, 8, 40, 64, 52, 50], ⟨16, false, (569647/1000000)⟩⟩]
def state76 : List Endpoint := [⟨16, false, (569647/1000000)⟩, ⟨579, true, (87051/500000)⟩, ⟨157, true, (81201/500000)⟩, ⟨357, false, (288221/500000)⟩, ⟨127, true, (23449/200000)⟩, ⟨17, true, (4091/31250)⟩, ⟨67, true, (1756/15625)⟩, ⟨467, true, (112167/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 9, 41, 65, 66, 60, 37], ⟨468, true, (111293/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 57, 31, 66, 64, 58, 56], ⟨169, true, (1922/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [46, 10, 60, 63, 61, 4, 57], ⟨167, true, (21407/200000)⟩⟩, ⟨.polynomial 40, [59, 0], ⟨135, true, (141377/200000)⟩⟩, ⟨.polynomial 69, [38, 14, 65], ⟨45, true, (196059/500000)⟩⟩, ⟨.polynomial 70, [79, 77, 6], ⟨59, true, (180051/500000)⟩⟩, ⟨.polynomial 42, [11, 12, 3], ⟨16, true, (350331/1000000)⟩⟩, ⟨.polynomial 44, [20, 75, 34], ⟨249, true, (260303/500000)⟩⟩]
def state77 : List Endpoint := [⟨249, true, (260303/500000)⟩, ⟨16, true, (350331/1000000)⟩, ⟨59, true, (180051/500000)⟩, ⟨45, true, (196059/500000)⟩, ⟨135, true, (141377/200000)⟩, ⟨167, true, (21407/200000)⟩, ⟨169, true, (1922/15625)⟩, ⟨468, true, (111293/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 63, [39, 12, 10], ⟨125, true, (10421/25000)⟩⟩, ⟨.polynomial 45, [40, 77, 10], ⟨259, true, (80859/200000)⟩⟩, ⟨.polynomial 46, [22, 78, 24], ⟨269, true, (185443/500000)⟩⟩, ⟨.polynomial 48, [76, 37, 19], ⟨359, true, (435377/1000000)⟩⟩, ⟨.polynomial 64, [73, 40, 21], ⟨145, true, (47309/125000)⟩⟩, ⟨.polynomial 49, [74, 20, 69], ⟨457, true, (298167/1000000)⟩⟩, ⟨.polynomial 71, [75, 72, 22], ⟨459, true, (58529/200000)⟩⟩, ⟨.polynomial 2, [93, 11, 33, 39, 69], ⟨123, true, (142573/500000)⟩⟩]
def state78 : List Endpoint := [⟨123, true, (142573/500000)⟩, ⟨459, true, (58529/200000)⟩, ⟨457, true, (298167/1000000)⟩, ⟨145, true, (47309/125000)⟩, ⟨359, true, (435377/1000000)⟩, ⟨269, true, (185443/500000)⟩, ⟨259, true, (80859/200000)⟩, ⟨125, true, (10421/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨123, true, (142573/500000)⟩, ⟨459, true, (58529/200000)⟩, ⟨457, true, (298167/1000000)⟩, ⟨145, true, (47309/125000)⟩, ⟨359, true, (435377/1000000)⟩, ⟨269, true, (185443/500000)⟩, ⟨259, true, (80859/200000)⟩, ⟨125, true, (10421/25000)⟩, ⟨249, true, (260303/500000)⟩, ⟨16, true, (350331/1000000)⟩, ⟨59, true, (180051/500000)⟩, ⟨45, true, (196059/500000)⟩, ⟨135, true, (141377/200000)⟩, ⟨167, true, (21407/200000)⟩, ⟨169, true, (1922/15625)⟩, ⟨468, true, (111293/1000000)⟩, ⟨16, false, (569647/1000000)⟩, ⟨357, false, (288221/500000)⟩, ⟨17, true, (4091/31250)⟩, ⟨67, true, (1756/15625)⟩, ⟨345, false, (73279/250000)⟩, ⟨134, false, (621529/1000000)⟩, ⟨357, true, (371089/1000000)⟩, ⟨235, true, (57791/125000)⟩, ⟨146, true, (571/4000)⟩, ⟨149, true, (86013/500000)⟩, ⟨345, true, (18271/125000)⟩, ⟨358, true, (34917/250000)⟩, ⟨27, true, (51819/500000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨145, false, (556006142769/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨14, false, (373023/500000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 31, 33, 39, 40, 44, 51, 52, 54, 58, 59, 61, 62, 65, 66, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 3, [0, 27, 50, 12, 33], ⟨138, true, (14417/100000)⟩⟩, ⟨.polynomial 4, [27, 0, 46, 13, 22], ⟨358, true, (139677/1000000)⟩⟩, ⟨.polynomial 72, [55, 41, 13, 47, 22], ⟨48, true, (54493/250000)⟩⟩, ⟨.polynomial 5, [49, 42, 48, 6, 23], ⟨148, true, (32619/125000)⟩⟩, ⟨.polynomial 73, [30, 29, 50, 5, 34], ⟨349, true, (4358/15625)⟩⟩, ⟨.polynomial 74, [50, 6, 0, 44, 25], ⟨489, true, (181343/1000000)⟩⟩, ⟨.polynomial 7, [13, 50, 54, 18, 39], ⟨156, true, (142723/1000000)⟩⟩, ⟨.polynomial 50, [55, 11, 13, 51, 40], ⟨569, true, (53323/500000)⟩⟩]
def state79 : List Endpoint := [⟨569, true, (53323/500000)⟩, ⟨156, true, (142723/1000000)⟩, ⟨489, true, (181343/1000000)⟩, ⟨349, true, (4358/15625)⟩, ⟨148, true, (32619/125000)⟩, ⟨48, true, (54493/250000)⟩, ⟨358, true, (139677/1000000)⟩, ⟨138, true, (14417/100000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 65, [20, 47, 6, 11, 37], ⟨345, true, (73087/500000)⟩⟩, ⟨.polynomial 52, [9, 47, 58, 52, 30], ⟨127, true, (117249/1000000)⟩⟩, ⟨.polynomial 53, [22, 48, 53, 13, 31], ⟨157, true, (162403/1000000)⟩⟩, ⟨.polynomial 55, [48, 34, 16, 2, 19, 55, 42], ⟨246, true, (198881/1000000)⟩⟩, ⟨.polynomial 57, [67, 50, 64, 61, 40, 15, 46], ⟨257, true, (68597/500000)⟩⟩, ⟨.polynomial 16, [36, 37, 57, 62, 61, 59, 43], ⟨236, true, (138167/500000)⟩⟩, ⟨.polynomial 17, [58, 52, 49, 60, 36, 38, 44], ⟨367, true, (185093/1000000)⟩⟩, ⟨.polynomial 18, [27, 30, 14, 55, 13, 39, 44], ⟨346, true, (138057/1000000)⟩⟩]
def state80 : List Endpoint := [⟨346, true, (138057/1000000)⟩, ⟨367, true, (185093/1000000)⟩, ⟨236, true, (138167/500000)⟩, ⟨257, true, (68597/500000)⟩, ⟨246, true, (198881/1000000)⟩, ⟨157, true, (162403/1000000)⟩, ⟨127, true, (117249/1000000)⟩, ⟨345, true, (73087/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 19, [28, 53, 52, 0, 58, 56, 47], ⟨146, true, (142751/1000000)⟩⟩, ⟨.polynomial 24, [8, 31, 29, 54, 63, 9, 47], ⟨369, true, (29467/125000)⟩⟩, ⟨.polynomial 26, [70, 36, 7], ⟨15, true, (77263/200000)⟩⟩, ⟨.polynomial 27, [5, 67, 63], ⟨235, true, (231167/500000)⟩⟩, ⟨.polynomial 58, [7, 10, 9], ⟨125, true, (208423/500000)⟩⟩, ⟨.polynomial 31, [65, 6, 56], ⟨357, true, (371093/1000000)⟩⟩, ⟨.polynomial 32, [66, 4, 14], ⟨359, true, (217691/500000)⟩⟩, ⟨.polynomial 34, [63, 6, 16], ⟨145, true, (189237/500000)⟩⟩]
def state81 : List Endpoint := [⟨145, true, (189237/500000)⟩, ⟨359, true, (217691/500000)⟩, ⟨357, true, (371093/1000000)⟩, ⟨125, true, (208423/500000)⟩, ⟨235, true, (231167/500000)⟩, ⟨15, true, (77263/200000)⟩, ⟨369, true, (29467/125000)⟩, ⟨146, true, (142751/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨145, true, (189237/500000)⟩, ⟨359, true, (217691/500000)⟩, ⟨357, true, (371093/1000000)⟩, ⟨125, true, (208423/500000)⟩, ⟨235, true, (231167/500000)⟩, ⟨15, true, (77263/200000)⟩, ⟨146, true, (142751/1000000)⟩, ⟨346, true, (138057/1000000)⟩, ⟨236, true, (138167/500000)⟩, ⟨246, true, (198881/1000000)⟩, ⟨569, true, (53323/500000)⟩, ⟨489, true, (181343/1000000)⟩, ⟨148, true, (32619/125000)⟩, ⟨48, true, (54493/250000)⟩, ⟨457, true, (298167/1000000)⟩, ⟨16, true, (350331/1000000)⟩, ⟨59, true, (180051/500000)⟩, ⟨135, true, (141377/200000)⟩, ⟨167, true, (21407/200000)⟩, ⟨16, false, (569647/1000000)⟩, ⟨357, false, (288221/500000)⟩, ⟨17, true, (4091/31250)⟩, ⟨67, true, (1756/15625)⟩, ⟨239, false, (73223/100000)⟩, ⟨235, false, (73223/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 16, 18, 20, 21, 26, 33, 34, 36, 37, 40, 41, 42, 43, 56, 57, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 60, [28, 26, 10], ⟨459, true, (146323/500000)⟩⟩, ⟨.polynomial 61, [5, 21], ⟨237, true, (201817/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨13, true, (77263/200000)⟩⟩, ⟨.polynomial 38, [3], ⟨134, false, (310763/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 3,4, false⟩, [23, 22, 26, 25, 43, 37, 11], ⟨347, true, (227881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [29, 36, 40, 13, 8, 22], ⟨156, true, (35681/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [29, 35, 40, 4, 15, 13, 32], ⟨467, true, (11217/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [3, 34, 37, 2, 24, 7], ⟨157, true, (40601/250000)⟩⟩]
def state82 : List Endpoint := [⟨157, true, (40601/250000)⟩, ⟨467, true, (11217/100000)⟩, ⟨156, true, (35681/250000)⟩, ⟨347, true, (227881/1000000)⟩, ⟨134, false, (310763/500000)⟩, ⟨13, true, (77263/200000)⟩, ⟨237, true, (201817/1000000)⟩, ⟨459, true, (146323/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-77263/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-54493/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-180051/500000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-231167/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((310763/500000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-217691/500000),[])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-141377/200000),[])]
def factor12 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-181343/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-32619/125000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((353677/500000),[]), (1,[3, 12])]
def factor15 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((310763/500000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-53323/500000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-350331/1000000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((701833/1000000),[]), (1,[3, 8])]
def factor20 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-40601/250000),[])]
def factor21 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-11217/100000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-21407/200000),[])]
def factor23 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-142751/1000000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor36 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-371093/1000000),[])]
def factor37 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-35681/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (77263/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((77263/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (54493/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((54493/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (180051/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((180051/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (231167/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((231167/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (310763/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((310763/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (217691/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((217691/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (141377/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((141377/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (181343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((181343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (32619/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((32619/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (146323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((146323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (189237/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((189237/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (53323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((53323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (350331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((350331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (298167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((298167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (40601/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((40601/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (11217/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((11217/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (21407/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((21407/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (142751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((142751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨357, true, (371093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((371093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨156, true, (35681/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((35681/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((67869/500000),(76783/200000)), ((31929/250000),(350953/1000000)), ((639383/1000000),(405481/500000)), ((213233/500000),(6277/10000)), ((639383/1000000),(405481/500000)), ((123207/200000),(107989/125000)), ((548727/1000000),(11253/15625)), ((129651/200000),(830691/1000000)), ((220581/1000000),(107609/250000)), ((484377/1000000),(707427/1000000)), ((429147/500000),1), ((67869/500000),(369809/1000000)), ((31929/250000),(75129/200000)), ((786019/1000000),1)]

def box0 : Box := [((127009/1000000),(422159/1000000)), ((124667/1000000),(27947/62500)), ((563493/1000000),(856887/1000000)), ((26561/62500),(194193/250000)), ((563493/1000000),(856887/1000000)), ((144461/250000),(436497/500000)), ((116163/250000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((752921/1000000),1), ((127011/1000000),(1397/2500)), ((124667/1000000),(88879/200000)), ((91097/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127009/1000000)⟩, ⟨1,1,true,(124667/1000000)⟩, ⟨2,0,false,(422159/1000000)⟩, ⟨2,5,true,(144461/250000)⟩, ⟨3,11,false,(1397/2500)⟩, ⟨4,12,false,(88879/200000)⟩, ⟨5,12,true,(124667/1000000)⟩, ⟨6,11,true,(127011/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127009/1000000),(422159/1000000)), ((124667/1000000),(394553/1000000)), ((587001/1000000),(856871/1000000)), ((26561/62500),(32613/50000)), ((597309/1000000),(856887/1000000)), ((144461/250000),(436497/500000)), ((116163/250000),(38213/50000)), ((553233/1000000),(220/251)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((774257/1000000),1), ((127011/1000000),(55159/100000)), ((124667/1000000),(84301/200000)), ((91097/125000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(394553/1000000)⟩, ⟨7,2,true,(587001/1000000)⟩, ⟨8,2,false,(856871/1000000)⟩, ⟨8,10,true,(774257/1000000)⟩, ⟨8,11,false,(55159/100000)⟩, ⟨9,3,false,(32613/50000)⟩, ⟨10,12,false,(84301/200000)⟩, ⟨11,4,true,(597309/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127009/1000000),(207301/500000)), ((124667/1000000),(394553/1000000)), ((587001/1000000),(856871/1000000)), ((26561/62500),(20343/31250)), ((597309/1000000),(856887/1000000)), ((585401/1000000),(436497/500000)), ((116163/250000),(38213/50000)), ((553233/1000000),(863449/1000000)), ((217641/1000000),(507023/1000000)), ((457071/1000000),(94229/125000)), ((774257/1000000),1), ((127011/1000000),(220569/500000)), ((124667/1000000),(207731/500000)), ((149559/200000),1)]
def cutGroup2 : List Cut := [⟨12,11,false,(53477/100000)⟩, ⟨13,11,false,(220569/500000)⟩, ⟨14,12,false,(207731/500000)⟩, ⟨15,3,false,(20343/31250)⟩, ⟨16,13,true,(149559/200000)⟩, ⟨17,7,false,(863449/1000000)⟩, ⟨18,0,false,(207301/500000)⟩, ⟨18,5,true,(585401/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127009/1000000),(207301/500000)), ((124667/1000000),(394553/1000000)), ((587001/1000000),(856871/1000000)), ((26561/62500),(20343/31250)), ((597309/1000000),(856887/1000000)), ((585401/1000000),(436497/500000)), ((7873/15625),(38213/50000)), ((121109/200000),(863449/1000000)), ((217667/1000000),(473483/1000000)), ((457071/1000000),(365113/500000)), ((774257/1000000),1), ((127011/1000000),(220569/500000)), ((124667/1000000),(207731/500000)), ((149559/200000),1)]
def cutGroup3 : List Cut := [⟨18,6,true,(234811/500000)⟩, ⟨19,8,false,(473483/1000000)⟩, ⟨20,9,false,(150729/200000)⟩, ⟨21,7,true,(28901/50000)⟩, ⟨22,9,false,(365113/500000)⟩, ⟨23,7,true,(121109/200000)⟩, ⟨24,6,true,(7873/15625)⟩, ⟨25,8,true,(217667/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127009/1000000),(207301/500000)), ((124667/1000000),(394553/1000000)), ((597309/1000000),(205627/250000)), ((26561/62500),(20343/31250)), ((597309/1000000),(205627/250000)), ((585401/1000000),(436497/500000)), ((7873/15625),(152777/200000)), ((618299/1000000),(863449/1000000)), ((217667/1000000),(473483/1000000)), ((457299/1000000),(365113/500000)), ((774257/1000000),1), ((127011/1000000),(42003/100000)), ((124667/1000000),(207731/500000)), ((149559/200000),1)]
def cutGroup4 : List Cut := [⟨26,6,false,(152777/200000)⟩, ⟨27,7,true,(618299/1000000)⟩, ⟨28,9,true,(457299/1000000)⟩, ⟨29,2,true,(597309/1000000)⟩, ⟨29,4,false,(856871/1000000)⟩, ⟨30,2,false,(205627/250000)⟩, ⟨30,11,false,(42003/100000)⟩, ⟨31,4,false,(205627/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((133469/1000000),(397053/1000000)), ((12683/100000),(394553/1000000)), ((597309/1000000),(205627/250000)), ((425493/1000000),(20343/31250)), ((597309/1000000),(205627/250000)), ((150787/250000),(216683/250000)), ((7873/15625),(152777/200000)), ((618299/1000000),(863449/1000000)), ((217667/1000000),(473483/1000000)), ((457299/1000000),(365113/500000)), ((774257/1000000),1), ((127011/1000000),(42003/100000)), ((62861/500000),(207731/500000)), ((149559/200000),1)]
def cutGroup5 : List Cut := [⟨32,5,false,(216683/250000)⟩, ⟨33,12,true,(62861/500000)⟩, ⟨34,1,true,(62861/500000)⟩, ⟨35,3,true,(425493/1000000)⟩, ⟨0,0,true,(133469/1000000)⟩, ⟨1,1,true,(12683/100000)⟩, ⟨2,0,false,(397053/1000000)⟩, ⟨2,5,true,(150787/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((133469/1000000),(397053/1000000)), ((12683/100000),(180087/500000)), ((597309/1000000),(820219/1000000)), ((425493/1000000),(158479/250000)), ((597309/1000000),(205627/250000)), ((150787/250000),(216683/250000)), ((7873/15625),(152777/200000)), ((618299/1000000),(863449/1000000)), ((217667/1000000),(473483/1000000)), ((457299/1000000),(365113/500000)), ((411433/500000),1), ((66841/500000),(42003/100000)), ((12683/100000),(193563/500000)), ((149559/200000),1)]
def cutGroup6 : List Cut := [⟨4,12,false,(406941/1000000)⟩, ⟨5,12,true,(12683/100000)⟩, ⟨6,11,true,(66841/500000)⟩, ⟨7,1,false,(180087/500000)⟩, ⟨8,2,false,(820219/1000000)⟩, ⟨8,10,true,(411433/500000)⟩, ⟨9,3,false,(158479/250000)⟩, ⟨10,12,false,(193563/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((133469/1000000),(397053/1000000)), ((12683/100000),(180087/500000)), ((597309/1000000),(820219/1000000)), ((425493/1000000),(632213/1000000)), ((316157/500000),(205627/250000)), ((150787/250000),(433159/500000)), ((7873/15625),(152777/200000)), ((618299/1000000),(10587/12500)), ((217667/1000000),(235589/500000)), ((457299/1000000),(720683/1000000)), ((411433/500000),1), ((66841/500000),(103551/250000)), ((12683/100000),(193563/500000)), ((777411/1000000),1)]
def cutGroup7 : List Cut := [⟨11,4,true,(316157/500000)⟩, ⟨13,11,false,(103551/250000)⟩, ⟨15,3,false,(632213/1000000)⟩, ⟨16,5,false,(433159/500000)⟩, ⟨16,13,true,(777411/1000000)⟩, ⟨17,7,false,(10587/12500)⟩, ⟨19,8,false,(235589/500000)⟩, ⟨22,9,false,(720683/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((133469/1000000),(397053/1000000)), ((12683/100000),(180087/500000)), ((316157/500000),(820219/1000000)), ((425493/1000000),(632213/1000000)), ((316157/500000),(205627/250000)), ((150787/250000),(433159/500000)), ((53237/100000),(364579/500000)), ((16029/25000),(10587/12500)), ((21983/100000),(450057/1000000)), ((478133/1000000),(720683/1000000)), ((411433/500000),1), ((66841/500000),(103551/250000)), ((12683/100000),(193563/500000)), ((777411/1000000),1)]
def cutGroup8 : List Cut := [⟨24,6,true,(53237/100000)⟩, ⟨25,8,true,(21983/100000)⟩, ⟨26,6,false,(364579/500000)⟩, ⟨27,7,true,(16029/25000)⟩, ⟨36,8,false,(56347/125000)⟩, ⟨28,8,false,(450057/1000000)⟩, ⟨28,9,true,(478133/1000000)⟩, ⟨29,2,true,(316157/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134123/1000000),(397053/1000000)), ((12683/100000),(180087/500000)), ((316157/500000),(813287/1000000)), ((425493/1000000),(632213/1000000)), ((316157/500000),(813287/1000000)), ((150787/250000),(432261/500000)), ((53237/100000),(364579/500000)), ((16029/25000),(10587/12500)), ((21983/100000),(450057/1000000)), ((478133/1000000),(720683/1000000)), ((411433/500000),1), ((134123/1000000),(4741/12500)), ((127327/1000000),(193563/500000)), ((777411/1000000),1)]
def cutGroup9 : List Cut := [⟨29,4,false,(820219/1000000)⟩, ⟨37,0,true,(134123/1000000)⟩, ⟨38,11,true,(134123/1000000)⟩, ⟨30,2,false,(813287/1000000)⟩, ⟨30,11,false,(4741/12500)⟩, ⟨31,4,false,(813287/1000000)⟩, ⟨32,5,false,(432261/500000)⟩, ⟨33,12,true,(127327/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16947/125000),(194759/500000)), ((127581/1000000),(180087/500000)), ((316157/500000),(813287/1000000)), ((106569/250000),(632213/1000000)), ((316157/500000),(813287/1000000)), ((30529/50000),(432261/500000)), ((53237/100000),(364579/500000)), ((16029/25000),(10587/12500)), ((21983/100000),(450057/1000000)), ((478133/1000000),(720683/1000000)), ((411433/500000),1), ((67813/500000),(4741/12500)), ((127581/1000000),(193563/500000)), ((777411/1000000),1)]
def cutGroup10 : List Cut := [⟨34,1,true,(127327/1000000)⟩, ⟨35,3,true,(106569/250000)⟩, ⟨0,0,true,(16947/125000)⟩, ⟨1,1,true,(127581/1000000)⟩, ⟨2,0,false,(194759/500000)⟩, ⟨2,5,true,(30529/50000)⟩, ⟨5,12,true,(127581/1000000)⟩, ⟨6,11,true,(67813/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((16947/125000),(194759/500000)), ((127581/1000000),(350953/1000000)), ((316157/500000),(406361/500000)), ((106569/250000),(6277/10000)), ((639383/1000000),(813287/1000000)), ((30529/50000),(432261/500000)), ((53237/100000),(364579/500000)), ((16029/25000),(10587/12500)), ((21983/100000),(450057/1000000)), ((478133/1000000),(720683/1000000)), ((429147/500000),1), ((67813/500000),(4741/12500)), ((127581/1000000),(75129/200000)), ((777411/1000000),1)]
def cutGroup11 : List Cut := [⟨7,1,false,(350953/1000000)⟩, ⟨8,2,false,(406361/500000)⟩, ⟨8,10,true,(429147/500000)⟩, ⟨9,3,false,(156973/250000)⟩, ⟨10,12,false,(75581/200000)⟩, ⟨11,4,true,(639383/1000000)⟩, ⟨14,12,false,(75129/200000)⟩, ⟨15,3,false,(6277/10000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((16947/125000),(76783/200000)), ((127581/1000000),(350953/1000000)), ((316157/500000),(406361/500000)), ((106569/250000),(6277/10000)), ((639383/1000000),(813287/1000000)), ((123207/200000),(432187/500000)), ((548727/1000000),(364579/500000)), ((16029/25000),(830691/1000000)), ((21983/100000),(450057/1000000)), ((478133/1000000),(707427/1000000)), ((429147/500000),1), ((67813/500000),(4741/12500)), ((127581/1000000),(75129/200000)), ((786019/1000000),1)]
def cutGroup12 : List Cut := [⟨16,5,false,(432187/500000)⟩, ⟨16,13,true,(786019/1000000)⟩, ⟨17,7,false,(844473/1000000)⟩, ⟨18,0,false,(76783/200000)⟩, ⟨18,5,true,(123207/200000)⟩, ⟨39,7,false,(830691/1000000)⟩, ⟨22,9,false,(707427/1000000)⟩, ⟨24,6,true,(548727/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((16947/125000),(76783/200000)), ((127581/1000000),(350953/1000000)), ((639383/1000000),(406361/500000)), ((106569/250000),(6277/10000)), ((639383/1000000),(406361/500000)), ((123207/200000),(432187/500000)), ((548727/1000000),(11253/15625)), ((129651/200000),(830691/1000000)), ((220581/1000000),(107609/250000)), ((484377/1000000),(707427/1000000)), ((429147/500000),1), ((67813/500000),(4741/12500)), ((127581/1000000),(75129/200000)), ((786019/1000000),1)]
def cutGroup13 : List Cut := [⟨25,8,true,(220581/1000000)⟩, ⟨26,6,false,(11253/15625)⟩, ⟨27,7,true,(129651/200000)⟩, ⟨36,8,false,(442029/1000000)⟩, ⟨28,8,false,(107609/250000)⟩, ⟨28,9,true,(484377/1000000)⟩, ⟨29,2,true,(639383/1000000)⟩, ⟨29,4,false,(406361/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((67869/500000),(76783/200000)), ((31929/250000),(350953/1000000)), ((639383/1000000),(405481/500000)), ((106569/250000),(6277/10000)), ((639383/1000000),(405481/500000)), ((123207/200000),(107989/125000)), ((548727/1000000),(11253/15625)), ((129651/200000),(830691/1000000)), ((220581/1000000),(107609/250000)), ((484377/1000000),(707427/1000000)), ((429147/500000),1), ((67869/500000),(369809/1000000)), ((31929/250000),(75129/200000)), ((786019/1000000),1)]
def cutGroup14 : List Cut := [⟨37,0,true,(67869/500000)⟩, ⟨38,11,true,(67869/500000)⟩, ⟨30,2,false,(405481/500000)⟩, ⟨30,11,false,(369809/1000000)⟩, ⟨31,4,false,(405481/500000)⟩, ⟨32,5,false,(107989/125000)⟩, ⟨33,12,true,(31929/250000)⟩, ⟨34,1,true,(31929/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨35,3,true,(213233/500000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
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
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  exact coordinate_bounds p hbox hs hstate82


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,8,9) false, Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (4,6,9) true] ++ base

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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (4,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) true hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-15187161137/40000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-148918049561/1000000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((11167072539/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-117310889511/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3301009443/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-44668723707/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-37795328537/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-58124240767/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((54880273541/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-68430009393/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-57363626017/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-48084608651/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-12497025627/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-21635078281/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-208947/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((314760469/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((32776545459/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1223274793/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((-55470656881/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,8,9) false
    exact h
  let tb21 := (Bracket.fact (6,8,9) false) :: tb20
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

def seeds : List Endpoint := [⟨158, false, (386733807857/500000000000)⟩, ⟨156, false, (27289912093/100000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨134, false, (178220515701/250000000000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨259, false, (341623/500000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨124, false, (52108996763/62500000000)⟩, ⟨245, false, (327037710589/500000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨234, false, (2144367571/5000000000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨45, false, (84796932397/125000000000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (83558839861/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (16125514751/100000000000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨126, true, (68430009393/200000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (88584156069/200000000000)⟩, ⟨249, true, (494664105493/1000000000000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (13970885811/100000000000)⟩, ⟨123, true, (3553659501/20000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (41838462883/100000000000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨29, true, (25096800651/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (69969863349/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (386733807857/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((386733807857/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (27289912093/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((27289912093/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (216157675821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((216157675821/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (268849127689/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((268849127689/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (341623/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((341623/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (405481/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((405481/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (178220515701/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((178220515701/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (154484914467/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((154484914467/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (341623/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((341623/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (93545036901/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((93545036901/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (52108996763/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((52108996763/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (327037710589/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((327037710589/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (341623/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((341623/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (341623/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((341623/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2144367571/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2144367571/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (147630360847/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((147630360847/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (364087/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((364087/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (84796932397/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((84796932397/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (405481/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((405481/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (83558839861/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-83558839861/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (16125514751/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-16125514751/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (231150872311/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-231150872311/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (94519/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-94519/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (68430009393/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-68430009393/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (88584156069/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-88584156069/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (494664105493/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-494664105493/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (549505190743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-549505190743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (13970885811/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-13970885811/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (3553659501/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-3553659501/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (41838462883/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-41838462883/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (29125777743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-29125777743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (639383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-639383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (40203067603/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-40203067603/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (25096800651/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-25096800651/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (69969863349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-69969863349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (98584327623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-98584327623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5402144289/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5402144289/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(1,[246, 359]), (-1,[469, 235]), (-1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(1,[146, 359]), (-1,[169, 345]), (-1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(-1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 1 3 4 6 9
def clause : Clause := [[(-1,[346, 159]), (-1,[469, 135]), (1,[369, 145]), (-1,[349, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (-1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (3,2,0,7,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,2,3,6,9⟩
def clause : Clause := [[(1,[235, 569]), (-1,[256, 359]), (-1,[259, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (1,[145, 369]), (-1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 3 5 1 8
def clause : Clause := [[(-1,[135, 468]), (1,[158, 346]), (-1,[138, 456]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (1,[125, 79]), (-1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(-1,[12, 679]), (1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,7,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 39, 29], ⟨239, true, (81427/250000)⟩⟩, ⟨.polynomial 1, [61, 33, 55, 43, 14], ⟨56, true, (113867/1000000)⟩⟩, ⟨.polynomial 2, [56, 29, 53, 40, 19], ⟨357, true, (144439/500000)⟩⟩, ⟨.polynomial 3, [46, 35, 45, 36, 4], ⟨235, true, (77489/200000)⟩⟩, ⟨.polynomial 3, [47, 36, 46, 37, 17], ⟨156, true, (154751/1000000)⟩⟩, ⟨.polynomial 4, [43, 27, 38, 30, 9], ⟨145, true, (154561/500000)⟩⟩, ⟨.polynomial 5, [34, 28, 31, 1, 9], ⟨569, true, (48191/500000)⟩⟩, ⟨.polynomial 6, [40, 31, 38, 1, 13], ⟨157, true, (130863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (130863/1000000)⟩, ⟨569, true, (48191/500000)⟩, ⟨145, true, (154561/500000)⟩, ⟨156, true, (154751/1000000)⟩, ⟨235, true, (77489/200000)⟩, ⟨357, true, (144439/500000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨239, true, (81427/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [42, 30, 38, 33, 12], ⟨149, true, (79711/500000)⟩⟩, ⟨.polynomial 8, [63, 48, 6, 65, 60, 8, 17], ⟨37, true, (173807/1000000)⟩⟩, ⟨.polynomial 9, [62, 49, 37, 66, 61, 54, 18], ⟨47, true, (20659/125000)⟩⟩, ⟨.polynomial 10, [34, 7, 51, 49, 55, 43, 15], ⟨246, true, (9863/50000)⟩⟩, ⟨.polynomial 11, [32, 50, 35, 45, 3, 44, 16], ⟨146, true, (70947/500000)⟩⟩, ⟨.polynomial 12, [9, 0, 45, 58, 55, 50, 16], ⟨236, true, (55449/200000)⟩⟩, ⟨.polynomial 13, [46, 38, 35, 51, 11, 1, 17], ⟨367, true, (172277/1000000)⟩⟩, ⟨.polynomial 14, [48, 38, 37, 51, 45, 43, 19], ⟨146, true, (154389/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (154389/1000000)⟩, ⟨367, true, (172277/1000000)⟩, ⟨236, true, (55449/200000)⟩, ⟨146, true, (70947/500000)⟩, ⟨246, true, (9863/50000)⟩, ⟨47, true, (20659/125000)⟩, ⟨37, true, (173807/1000000)⟩, ⟨149, true, (79711/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [52, 38, 39, 49, 50, 11, 19], ⟨369, true, (122059/500000)⟩⟩, ⟨.polynomial 16, [78, 9, 62, 68, 76, 44, 33], ⟨257, true, (1711/12500)⟩⟩, ⟨.polynomial 17, [69, 68, 10], ⟨15, true, (316863/1000000)⟩⟩, ⟨.polynomial 18, [5, 61, 51], ⟨235, true, (92649/200000)⟩⟩, ⟨.polynomial 19, [25, 51, 12], ⟨357, false, (587099/1000000)⟩⟩, ⟨.polynomial 20, [53, 6, 42], ⟨357, true, (358277/1000000)⟩⟩, ⟨.polynomial 21, [54, 5, 15], ⟨359, true, (867/2000)⟩⟩, ⟨.polynomial 22, [51, 7, 18], ⟨145, true, (20107/50000)⟩⟩]
def state2 : List Endpoint := [⟨145, true, (20107/50000)⟩, ⟨359, true, (867/2000)⟩, ⟨357, true, (358277/1000000)⟩, ⟨357, false, (587099/1000000)⟩, ⟨235, true, (92649/200000)⟩, ⟨15, true, (316863/1000000)⟩, ⟨257, true, (1711/12500)⟩, ⟨369, true, (122059/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [52, 47, 17], ⟨459, true, (141191/500000)⟩⟩, ⟨.polynomial 24, [5, 4], ⟨237, true, (197389/1000000)⟩⟩, ⟨.polynomial 25, [7], ⟨13, true, (316863/1000000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (29893/50000)⟩⟩, ⟨.polynomial 27, [61], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 21, 79, 80, 87, 71, 70], ⟨267, true, (1783/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 22, 80, 81, 85, 68, 67], ⟨347, true, (52291/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 63, 73, 17, 88, 21, 82], ⟨67, true, (103999/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (103999/1000000)⟩, ⟨347, true, (52291/200000)⟩, ⟨267, true, (1783/12500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (29893/50000)⟩, ⟨13, true, (316863/1000000)⟩, ⟨237, true, (197389/1000000)⟩, ⟨459, true, (141191/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [44, 61, 71, 6, 91, 5, 81], ⟨17, true, (123471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [45, 62, 72, 7, 21, 69, 56], ⟨467, true, (116481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [6, 58, 65, 3, 96, 95, 93], ⟨27, true, (105423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [7, 59, 66, 4, 83, 80], ⟨127, true, (113117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [8, 60, 67, 5, 74, 41], ⟨357, false, (529259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 61, 68, 6, 8, 40], ⟨457, false, (83603/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 62, 69, 7, 71, 14], ⟨157, true, (170509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [11, 63, 70, 8, 16, 14, 61], ⟨579, true, (7017/40000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (7017/40000)⟩, ⟨157, true, (170509/1000000)⟩, ⟨457, false, (83603/200000)⟩, ⟨357, false, (529259/1000000)⟩, ⟨127, true, (113117/1000000)⟩, ⟨27, true, (105423/1000000)⟩, ⟨467, true, (116481/1000000)⟩, ⟨17, true, (123471/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (7017/40000)⟩, ⟨157, true, (170509/1000000)⟩, ⟨457, false, (83603/200000)⟩, ⟨357, false, (529259/1000000)⟩, ⟨127, true, (113117/1000000)⟩, ⟨27, true, (105423/1000000)⟩, ⟨467, true, (116481/1000000)⟩, ⟨17, true, (123471/1000000)⟩, ⟨67, true, (103999/1000000)⟩, ⟨347, true, (52291/200000)⟩, ⟨267, true, (1783/12500)⟩, ⟨134, false, (29893/50000)⟩, ⟨13, true, (316863/1000000)⟩, ⟨145, true, (20107/50000)⟩, ⟨359, true, (867/2000)⟩, ⟨357, true, (358277/1000000)⟩, ⟨235, true, (92649/200000)⟩, ⟨257, true, (1711/12500)⟩, ⟨369, true, (122059/500000)⟩, ⟨146, true, (154389/1000000)⟩, ⟨367, true, (172277/1000000)⟩, ⟨47, true, (20659/125000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨124, false, (52108996763/62500000000)⟩, ⟨245, false, (327037710589/500000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨234, false, (2144367571/5000000000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (16125514751/100000000000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (88584156069/200000000000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (41838462883/100000000000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 20, 22, 23, 24, 25, 29, 38, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 82, 83, 85, 86, 89, 91, 92, 93, 94, 95, 99, 100, 101, 102] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [3, 39, 20, 48, 14, 0], ⟨569, true, (53499/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 40, 21, 49, 47, 41, 39], ⟨169, true, (125683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [4, 41, 8, 46, 68, 67, 7], ⟨26, true, (145993/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [27, 2, 44, 47, 12, 18, 48], ⟨367, true, (191759/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [28, 3, 45, 48, 46, 5, 42], ⟨167, true, (109673/1000000)⟩⟩, ⟨.polynomial 28, [44, 0], ⟨135, true, (709523/1000000)⟩⟩, ⟨.polynomial 29, [27, 13, 48], ⟨14, true, (381743/1000000)⟩⟩, ⟨.polynomial 30, [14, 15, 2], ⟨16, true, (337143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (337143/1000000)⟩, ⟨14, true, (381743/1000000)⟩, ⟨135, true, (709523/1000000)⟩, ⟨167, true, (109673/1000000)⟩, ⟨367, true, (191759/1000000)⟩, ⟨26, true, (145993/1000000)⟩, ⟨169, true, (125683/1000000)⟩, ⟨569, true, (53499/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [25, 61, 8], ⟨259, true, (81061/200000)⟩⟩, ⟨.polynomial 32, [13, 19, 4], ⟨126, true, (36543/100000)⟩⟩, ⟨.polynomial 33, [58, 6, 49], ⟨357, true, (377759/1000000)⟩⟩, ⟨.polynomial 34, [59, 29, 10], ⟨359, true, (111029/250000)⟩⟩, ⟨.polynomial 35, [56, 18, 51], ⟨457, true, (302481/1000000)⟩⟩, ⟨.polynomial 36, [80, 7, 25, 29, 50], ⟨123, true, (8199/31250)⟩⟩, ⟨.polynomial 37, [0, 63, 71, 65, 48], ⟨138, true, (78571/500000)⟩⟩, ⟨.polynomial 38, [67, 0, 64, 9, 26], ⟨358, true, (20007/125000)⟩⟩]
def state6 : List Endpoint := [⟨358, true, (20007/125000)⟩, ⟨138, true, (78571/500000)⟩, ⟨123, true, (8199/31250)⟩, ⟨457, true, (302481/1000000)⟩, ⟨359, true, (111029/250000)⟩, ⟨357, true, (377759/1000000)⟩, ⟨126, true, (36543/100000)⟩, ⟨259, true, (81061/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 3, [71, 64, 70, 10, 49], ⟨156, true, (2451/15625)⟩⟩, ⟨.polynomial 39, [71, 5, 8, 65, 50], ⟨569, true, (57809/500000)⟩⟩, ⟨.polynomial 40, [4, 60, 74, 65, 29], ⟨127, true, (12629/100000)⟩⟩, ⟨.polynomial 6, [13, 61, 66, 32, 30], ⟨157, true, (43231/250000)⟩⟩, ⟨.polynomial 41, [71, 60, 66, 33, 47], ⟨149, true, (95683/500000)⟩⟩, ⟨.polynomial 42, [14, 69, 40, 83, 13, 73, 48], ⟨46, true, (244091/1000000)⟩⟩, ⟨.polynomial 43, [78, 70, 41, 38, 12, 74, 49], ⟨246, true, (23639/100000)⟩⟩, ⟨.polynomial 11, [21, 75, 64, 17, 2, 71, 49], ⟨146, true, (157397/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (157397/1000000)⟩, ⟨246, true, (23639/100000)⟩, ⟨46, true, (244091/1000000)⟩, ⟨149, true, (95683/500000)⟩, ⟨157, true, (43231/250000)⟩, ⟨127, true, (12629/100000)⟩, ⟨569, true, (57809/500000)⟩, ⟨156, true, (2451/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [84, 71, 11, 36, 83, 75, 51], ⟨47, true, (109591/500000)⟩⟩, ⟨.polynomial 45, [90, 67, 84, 81, 30, 38, 61], ⟨257, true, (153583/1000000)⟩⟩, ⟨.polynomial 12, [42, 2, 74, 82, 80, 77, 51], ⟨236, true, (77651/250000)⟩⟩, ⟨.polynomial 13, [75, 69, 66, 78, 16, 3, 52], ⟨367, true, (206623/1000000)⟩⟩, ⟨.polynomial 46, [80, 26, 22, 69, 79, 10, 53], ⟨369, true, (26631/100000)⟩⟩, ⟨.polynomial 47, [7, 51, 73], ⟨45, true, (225479/500000)⟩⟩, ⟨.polynomial 17, [89, 37, 10], ⟨15, true, (77879/200000)⟩⟩, ⟨.polynomial 18, [4, 85, 79], ⟨235, true, (124151/250000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (124151/250000)⟩, ⟨15, true, (77879/200000)⟩, ⟨45, true, (225479/500000)⟩, ⟨369, true, (26631/100000)⟩, ⟨367, true, (206623/1000000)⟩, ⟨236, true, (77651/250000)⟩, ⟨257, true, (153583/1000000)⟩, ⟨47, true, (109591/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [6, 13, 12], ⟨125, true, (452797/1000000)⟩⟩, ⟨.polynomial 49, [7, 86, 33], ⟨259, true, (52751/125000)⟩⟩, ⟨.polynomial 50, [15, 44, 29], ⟨126, true, (378603/1000000)⟩⟩, ⟨.polynomial 20, [83, 7, 74], ⟨357, true, (392623/1000000)⟩⟩, ⟨.polynomial 21, [84, 7, 18], ⟨359, true, (29683/62500)⟩⟩, ⟨.polynomial 22, [81, 13, 20], ⟨145, true, (407261/1000000)⟩⟩, ⟨.polynomial 23, [82, 79, 20], ⟨459, true, (150809/500000)⟩⟩, ⟨.polynomial 24, [7, 42], ⟨237, true, (239681/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (239681/1000000)⟩, ⟨459, true, (150809/500000)⟩, ⟨145, true, (407261/1000000)⟩, ⟨359, true, (29683/62500)⟩, ⟨357, true, (392623/1000000)⟩, ⟨126, true, (378603/1000000)⟩, ⟨259, true, (52751/125000)⟩, ⟨125, true, (452797/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (239681/1000000)⟩, ⟨459, true, (150809/500000)⟩, ⟨145, true, (407261/1000000)⟩, ⟨359, true, (29683/62500)⟩, ⟨357, true, (392623/1000000)⟩, ⟨126, true, (378603/1000000)⟩, ⟨259, true, (52751/125000)⟩, ⟨125, true, (452797/1000000)⟩, ⟨235, true, (124151/250000)⟩, ⟨15, true, (77879/200000)⟩, ⟨45, true, (225479/500000)⟩, ⟨369, true, (26631/100000)⟩, ⟨367, true, (206623/1000000)⟩, ⟨236, true, (77651/250000)⟩, ⟨257, true, (153583/1000000)⟩, ⟨47, true, (109591/500000)⟩, ⟨146, true, (157397/1000000)⟩, ⟨246, true, (23639/100000)⟩, ⟨157, true, (43231/250000)⟩, ⟨358, true, (20007/125000)⟩, ⟨123, true, (8199/31250)⟩, ⟨16, true, (337143/1000000)⟩, ⟨135, true, (709523/1000000)⟩, ⟨167, true, (109673/1000000)⟩, ⟨26, true, (145993/1000000)⟩, ⟨169, true, (125683/1000000)⟩, ⟨27, true, (105423/1000000)⟩, ⟨17, true, (123471/1000000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨124, false, (52108996763/62500000000)⟩, ⟨245, false, (327037710589/500000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (16125514751/100000000000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 24, 26, 32, 34, 35, 37, 38, 45, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [9], ⟨13, true, (77879/200000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (592739/1000000)⟩⟩, ⟨.polynomial 27, [24], ⟨345, false, (290477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 21, 30, 66, 27, 62, 8], ⟨267, true, (153497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 22, 31, 67, 70, 61, 60], ⟨347, true, (270899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [44, 58, 64, 18, 25, 38], ⟨136, false, (277241/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [45, 59, 65, 19, 13, 28], ⟨156, true, (158209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [46, 60, 66, 20, 13, 10], ⟨569, true, (61043/500000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (61043/500000)⟩, ⟨156, true, (158209/1000000)⟩, ⟨136, false, (277241/500000)⟩, ⟨347, true, (270899/1000000)⟩, ⟨267, true, (153497/1000000)⟩, ⟨345, false, (290477/1000000)⟩, ⟨134, false, (592739/1000000)⟩, ⟨13, true, (77879/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [46, 58, 66, 8, 25, 63, 54], ⟨467, true, (7613/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [46, 58, 68, 26, 35, 24, 72], ⟨67, true, (112707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 57, 62, 5, 80, 79, 77], ⟨27, true, (105531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [9, 58, 63, 6, 31, 71], ⟨127, true, (127381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [10, 59, 64, 7, 69, 45], ⟨357, false, (21073/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 60, 65, 8, 10, 44], ⟨457, false, (207273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 61, 66, 9, 36, 16], ⟨157, true, (175221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 62, 67, 10, 18, 16, 60], ⟨579, true, (37131/200000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (37131/200000)⟩, ⟨157, true, (175221/1000000)⟩, ⟨457, false, (207273/500000)⟩, ⟨357, false, (21073/40000)⟩, ⟨127, true, (127381/1000000)⟩, ⟨27, true, (105531/1000000)⟩, ⟨67, true, (112707/1000000)⟩, ⟨467, true, (7613/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 6,9, false⟩, [14, 63, 68, 11, 27, 62, 41], ⟨679, true, (135129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 61, 29, 70, 68, 62, 60], ⟨169, true, (62917/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 41, 30, 70, 17, 39], ⟨17, true, (66783/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [5, 63, 10, 68, 88, 87, 8], ⟨26, true, (147563/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [50, 12, 66, 69, 76, 42, 71], ⟨136, true, (211689/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [51, 13, 67, 70, 16, 25, 71], ⟨367, true, (207693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [52, 14, 68, 71, 69, 7, 65], ⟨167, true, (110687/1000000)⟩⟩, ⟨.polynomial 28, [67, 0], ⟨135, true, (710537/1000000)⟩⟩]
def state12 : List Endpoint := [⟨135, true, (710537/1000000)⟩, ⟨167, true, (110687/1000000)⟩, ⟨367, true, (207693/1000000)⟩, ⟨136, true, (211689/500000)⟩, ⟨26, true, (147563/1000000)⟩, ⟨17, true, (66783/500000)⟩, ⟨169, true, (62917/500000)⟩, ⟨679, true, (135129/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [39, 5, 71], ⟨14, true, (111437/250000)⟩⟩, ⟨.polynomial 30, [6, 15, 2], ⟨16, true, (2231/6250)⟩⟩, ⟨.polynomial 51, [40, 14, 11], ⟨125, true, (91237/200000)⟩⟩, ⟨.polynomial 31, [41, 85, 11], ⟨259, true, (216119/500000)⟩⟩, ⟨.polynomial 32, [16, 24, 5], ⟨126, true, (78313/200000)⟩⟩, ⟨.polynomial 52, [25, 87, 12], ⟨269, true, (190813/500000)⟩⟩, ⟨.polynomial 33, [83, 8, 74], ⟨357, true, (393693/1000000)⟩⟩, ⟨.polynomial 34, [84, 42, 23], ⟨359, true, (120349/250000)⟩⟩]
def state13 : List Endpoint := [⟨359, true, (120349/250000)⟩, ⟨357, true, (393693/1000000)⟩, ⟨269, true, (190813/500000)⟩, ⟨126, true, (78313/200000)⟩, ⟨259, true, (216119/500000)⟩, ⟨125, true, (91237/200000)⟩, ⟨16, true, (2231/6250)⟩, ⟨14, true, (111437/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨359, true, (120349/250000)⟩, ⟨357, true, (393693/1000000)⟩, ⟨269, true, (190813/500000)⟩, ⟨126, true, (78313/200000)⟩, ⟨259, true, (216119/500000)⟩, ⟨125, true, (91237/200000)⟩, ⟨16, true, (2231/6250)⟩, ⟨14, true, (111437/250000)⟩, ⟨135, true, (710537/1000000)⟩, ⟨167, true, (110687/1000000)⟩, ⟨136, true, (211689/500000)⟩, ⟨26, true, (147563/1000000)⟩, ⟨169, true, (62917/500000)⟩, ⟨579, true, (37131/200000)⟩, ⟨357, false, (21073/40000)⟩, ⟨27, true, (105531/1000000)⟩, ⟨67, true, (112707/1000000)⟩, ⟨467, true, (7613/62500)⟩, ⟨156, true, (158209/1000000)⟩, ⟨136, false, (277241/500000)⟩, ⟨267, true, (153497/1000000)⟩, ⟨345, false, (290477/1000000)⟩, ⟨134, false, (592739/1000000)⟩, ⟨13, true, (77879/200000)⟩, ⟨235, true, (124151/250000)⟩, ⟨45, true, (225479/500000)⟩, ⟨146, true, (157397/1000000)⟩, ⟨358, true, (20007/125000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨124, false, (52108996763/62500000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (16125514751/100000000000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 40, 42, 48, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 53, [48, 26, 18], ⟨145, true, (204303/500000)⟩⟩, ⟨.polynomial 35, [49, 18, 44], ⟨457, true, (9619/31250)⟩⟩, ⟨.polynomial 36, [71, 10, 25, 26, 43], ⟨123, true, (159967/500000)⟩⟩, ⟨.polynomial 54, [67, 54, 26, 4, 36], ⟨37, true, (6559/25000)⟩⟩, ⟨.polynomial 55, [27, 31, 67, 12, 45], ⟨138, true, (178929/1000000)⟩⟩, ⟨.polynomial 38, [61, 0, 58, 13, 27], ⟨358, true, (84273/500000)⟩⟩, ⟨.polynomial 56, [61, 53, 59, 5, 27], ⟨148, true, (17427/62500)⟩⟩, ⟨.polynomial 3, [12, 59, 65, 15, 45], ⟨156, true, (19851/125000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (19851/125000)⟩, ⟨148, true, (17427/62500)⟩, ⟨358, true, (84273/500000)⟩, ⟨138, true, (178929/1000000)⟩, ⟨37, true, (6559/25000)⟩, ⟨123, true, (159967/500000)⟩, ⟨457, true, (9619/31250)⟩, ⟨145, true, (204303/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [66, 8, 12, 60, 46], ⟨569, true, (124359/1000000)⟩⟩, ⟨.polynomial 57, [32, 18, 15, 60, 28], ⟨17, true, (68801/500000)⟩⟩, ⟨.polynomial 40, [7, 56, 69, 61, 32], ⟨127, true, (136413/1000000)⟩⟩, ⟨.polynomial 6, [19, 57, 62, 10, 33], ⟨157, true, (21949/125000)⟩⟩, ⟨.polynomial 41, [67, 56, 62, 11, 45], ⟨149, true, (193591/1000000)⟩⟩, ⟨.polynomial 42, [20, 65, 39, 77, 19, 69, 46], ⟨46, true, (129211/500000)⟩⟩, ⟨.polynomial 43, [73, 66, 40, 38, 17, 70, 47], ⟨246, true, (10027/40000)⟩⟩, ⟨.polynomial 11, [27, 71, 60, 23, 2, 67, 47], ⟨146, true, (3947/25000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (3947/25000)⟩, ⟨246, true, (10027/40000)⟩, ⟨46, true, (129211/500000)⟩, ⟨149, true, (193591/1000000)⟩, ⟨157, true, (21949/125000)⟩, ⟨127, true, (136413/1000000)⟩, ⟨17, true, (68801/500000)⟩, ⟨569, true, (124359/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [41, 67, 14, 39, 78, 71, 49], ⟨47, true, (252529/1000000)⟩⟩, ⟨.polynomial 45, [84, 63, 79, 76, 32, 16, 57], ⟨257, true, (7729/50000)⟩⟩, ⟨.polynomial 12, [42, 2, 70, 77, 76, 73, 49], ⟨236, true, (64163/200000)⟩⟩, ⟨.polynomial 13, [71, 65, 62, 74, 20, 3, 50], ⟨367, true, (211641/1000000)⟩⟩, ⟨.polynomial 46, [76, 32, 28, 65, 75, 11, 51], ⟨369, true, (137027/500000)⟩⟩, ⟨.polynomial 47, [7, 49, 69], ⟨45, true, (465289/1000000)⟩⟩, ⟨.polynomial 17, [84, 12, 10], ⟨15, true, (203097/500000)⟩⟩, ⟨.polynomial 58, [13, 39, 32], ⟨16, true, (90249/250000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (90249/250000)⟩, ⟨15, true, (203097/500000)⟩, ⟨45, true, (465289/1000000)⟩, ⟨369, true, (137027/500000)⟩, ⟨367, true, (211641/1000000)⟩, ⟨236, true, (64163/200000)⟩, ⟨257, true, (7729/50000)⟩, ⟨47, true, (252529/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [5, 82, 76], ⟨235, true, (101363/200000)⟩⟩, ⟨.polynomial 59, [10, 83, 73], ⟨245, true, (17467/40000)⟩⟩, ⟨.polynomial 48, [8, 15, 14], ⟨125, true, (93317/200000)⟩⟩, ⟨.polynomial 49, [9, 84, 40], ⟨259, true, (86647/200000)⟩⟩, ⟨.polynomial 50, [17, 48, 37], ⟨126, true, (400597/1000000)⟩⟩, ⟨.polynomial 20, [81, 9, 72], ⟨357, true, (397641/1000000)⟩⟩, ⟨.polynomial 21, [82, 9, 21], ⟨359, true, (491413/1000000)⟩⟩, ⟨.polynomial 22, [79, 15, 23], ⟨145, true, (51211/125000)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (51211/125000)⟩, ⟨359, true, (491413/1000000)⟩, ⟨357, true, (397641/1000000)⟩, ⟨126, true, (400597/1000000)⟩, ⟨259, true, (86647/200000)⟩, ⟨125, true, (93317/200000)⟩, ⟨245, true, (17467/40000)⟩, ⟨235, true, (101363/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [80, 77, 23], ⟨459, true, (310359/1000000)⟩⟩, ⟨.polynomial 24, [8, 47], ⟨237, true, (49163/200000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (203097/500000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (73789/125000)⟩⟩, ⟨.polynomial 27, [44], ⟨345, false, (289463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 25, 27, 99, 105, 11, 96], ⟨247, true, (58731/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 26, 28, 100, 49, 96, 9], ⟨267, true, (157667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 27, 29, 101, 104, 95, 94], ⟨347, true, (135749/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (135749/500000)⟩, ⟨267, true, (157667/1000000)⟩, ⟨247, true, (58731/200000)⟩, ⟨345, false, (289463/1000000)⟩, ⟨134, false, (73789/125000)⟩, ⟨13, true, (203097/500000)⟩, ⟨237, true, (49163/200000)⟩, ⟨459, true, (310359/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, true, (135749/500000)⟩, ⟨267, true, (157667/1000000)⟩, ⟨247, true, (58731/200000)⟩, ⟨345, false, (289463/1000000)⟩, ⟨134, false, (73789/125000)⟩, ⟨13, true, (203097/500000)⟩, ⟨237, true, (49163/200000)⟩, ⟨459, true, (310359/1000000)⟩, ⟨145, true, (51211/125000)⟩, ⟨359, true, (491413/1000000)⟩, ⟨357, true, (397641/1000000)⟩, ⟨259, true, (86647/200000)⟩, ⟨125, true, (93317/200000)⟩, ⟨235, true, (101363/200000)⟩, ⟨16, true, (90249/250000)⟩, ⟨45, true, (465289/1000000)⟩, ⟨369, true, (137027/500000)⟩, ⟨367, true, (211641/1000000)⟩, ⟨236, true, (64163/200000)⟩, ⟨257, true, (7729/50000)⟩, ⟨47, true, (252529/1000000)⟩, ⟨146, true, (3947/25000)⟩, ⟨246, true, (10027/40000)⟩, ⟨127, true, (136413/1000000)⟩, ⟨148, true, (17427/62500)⟩, ⟨358, true, (84273/500000)⟩, ⟨37, true, (6559/25000)⟩, ⟨123, true, (159967/500000)⟩, ⟨269, true, (190813/500000)⟩, ⟨135, true, (710537/1000000)⟩, ⟨167, true, (110687/1000000)⟩, ⟨136, true, (211689/500000)⟩, ⟨169, true, (62917/500000)⟩, ⟨27, true, (105531/1000000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨124, false, (52108996763/62500000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (16125514751/100000000000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 34, 36, 37, 42, 48, 49, 50, 52, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 58, 64, 18, 33, 26, 68], ⟨67, true, (58879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [45, 59, 65, 19, 28, 40], ⟨136, false, (546647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [46, 60, 66, 20, 14, 31], ⟨156, true, (160223/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [47, 61, 67, 21, 14, 12], ⟨569, true, (62929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [47, 59, 67, 10, 26, 64, 55], ⟨467, true, (15469/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 6,9, false⟩, [47, 57, 28, 7, 33, 56, 37], ⟨679, true, (136759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 58, 63, 6, 81, 80, 78], ⟨27, true, (52791/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [11, 59, 64, 7, 34, 72], ⟨127, true, (68487/500000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (68487/500000)⟩, ⟨27, true, (52791/500000)⟩, ⟨679, true, (136759/1000000)⟩, ⟨467, true, (15469/125000)⟩, ⟨569, true, (62929/500000)⟩, ⟨156, true, (160223/1000000)⟩, ⟨136, false, (546647/1000000)⟩, ⟨67, true, (58879/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [12, 60, 65, 8, 70, 47], ⟨357, false, (525657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 61, 66, 9, 12, 46], ⟨457, false, (10347/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 62, 67, 10, 39, 18], ⟨157, true, (44121/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 63, 68, 11, 20, 18, 61], ⟨579, true, (190011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [51, 9, 43, 70, 71, 65, 36], ⟨468, true, (11431/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [52, 2, 70, 23, 83, 18], ⟨37, true, (272493/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 63, 31, 72, 70, 64, 62], ⟨169, true, (125907/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 45, 32, 72, 20, 29], ⟨17, true, (143663/1000000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (143663/1000000)⟩, ⟨169, true, (125907/1000000)⟩, ⟨37, true, (272493/1000000)⟩, ⟨468, true, (11431/100000)⟩, ⟨579, true, (190011/1000000)⟩, ⟨157, true, (44121/250000)⟩, ⟨457, false, (10347/25000)⟩, ⟨357, false, (525657/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 65, 11, 70, 90, 89, 9], ⟨26, true, (74043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [53, 13, 68, 71, 78, 46, 73], ⟨136, true, (106299/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [54, 14, 69, 72, 70, 7, 66], ⟨167, true, (110959/1000000)⟩⟩, ⟨.polynomial 28, [68, 0], ⟨135, true, (710809/1000000)⟩⟩, ⟨.polynomial 29, [40, 4, 72], ⟨14, true, (61149/125000)⟩⟩, ⟨.polynomial 60, [89, 5, 10], ⟨15, true, (413147/1000000)⟩⟩, ⟨.polynomial 30, [6, 21, 3], ⟨16, true, (18619/50000)⟩⟩, ⟨.polynomial 51, [42, 15, 12], ⟨125, true, (234019/500000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (234019/500000)⟩, ⟨16, true, (18619/50000)⟩, ⟨15, true, (413147/1000000)⟩, ⟨14, true, (61149/125000)⟩, ⟨135, true, (710809/1000000)⟩, ⟨167, true, (110959/1000000)⟩, ⟨136, true, (106299/250000)⟩, ⟨26, true, (74043/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [43, 87, 12], ⟨259, true, (437591/1000000)⟩⟩, ⟨.polynomial 32, [17, 26, 6], ⟨126, true, (507/1250)⟩⟩, ⟨.polynomial 34, [84, 42, 22], ⟨359, true, (30807/62500)⟩⟩, ⟨.polynomial 53, [81, 48, 24], ⟨145, true, (411103/1000000)⟩⟩, ⟨.polynomial 35, [82, 23, 77], ⟨457, true, (38719/125000)⟩⟩, ⟨.polynomial 36, [104, 9, 34, 42, 76], ⟨123, true, (335367/1000000)⟩⟩, ⟨.polynomial 55, [35, 55, 99, 10, 77], ⟨138, true, (23317/125000)⟩⟩, ⟨.polynomial 38, [93, 0, 90, 11, 35], ⟨358, true, (85859/500000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (85859/500000)⟩, ⟨138, true, (23317/125000)⟩, ⟨123, true, (335367/1000000)⟩, ⟨457, true, (38719/125000)⟩, ⟨145, true, (411103/1000000)⟩, ⟨359, true, (30807/62500)⟩, ⟨126, true, (507/1250)⟩, ⟨259, true, (437591/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨358, true, (85859/500000)⟩, ⟨138, true, (23317/125000)⟩, ⟨123, true, (335367/1000000)⟩, ⟨457, true, (38719/125000)⟩, ⟨145, true, (411103/1000000)⟩, ⟨359, true, (30807/62500)⟩, ⟨126, true, (507/1250)⟩, ⟨259, true, (437591/1000000)⟩, ⟨125, true, (234019/500000)⟩, ⟨16, true, (18619/50000)⟩, ⟨15, true, (413147/1000000)⟩, ⟨14, true, (61149/125000)⟩, ⟨135, true, (710809/1000000)⟩, ⟨167, true, (110959/1000000)⟩, ⟨136, true, (106299/250000)⟩, ⟨26, true, (74043/500000)⟩, ⟨169, true, (125907/1000000)⟩, ⟨37, true, (272493/1000000)⟩, ⟨468, true, (11431/100000)⟩, ⟨579, true, (190011/1000000)⟩, ⟨357, false, (525657/1000000)⟩, ⟨27, true, (52791/500000)⟩, ⟨679, true, (136759/1000000)⟩, ⟨136, false, (546647/1000000)⟩, ⟨67, true, (58879/500000)⟩, ⟨267, true, (157667/1000000)⟩, ⟨345, false, (289463/1000000)⟩, ⟨134, false, (73789/125000)⟩, ⟨13, true, (203097/500000)⟩, ⟨357, true, (397641/1000000)⟩, ⟨235, true, (101363/200000)⟩, ⟨45, true, (465289/1000000)⟩, ⟨146, true, (3947/25000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 26, 30, 31, 33, 35, 36, 37, 42, 45, 47, 53, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [58, 51, 57, 4, 26], ⟨148, true, (280611/1000000)⟩⟩, ⟨.polynomial 3, [9, 57, 62, 13, 43], ⟨156, true, (80229/500000)⟩⟩, ⟨.polynomial 39, [63, 7, 9, 58, 44], ⟨569, true, (25331/200000)⟩⟩, ⟨.polynomial 57, [31, 16, 12, 58, 26], ⟨17, true, (145801/1000000)⟩⟩, ⟨.polynomial 40, [6, 54, 66, 59, 31], ⟨127, true, (69703/500000)⟩⟩, ⟨.polynomial 6, [17, 55, 60, 9, 32], ⟨157, true, (707/4000)⟩⟩, ⟨.polynomial 41, [64, 54, 60, 10, 44], ⟨149, true, (3889/20000)⟩⟩, ⟨.polynomial 42, [18, 63, 39, 74, 16, 66, 45], ⟨46, true, (267379/1000000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (267379/1000000)⟩, ⟨149, true, (3889/20000)⟩, ⟨157, true, (707/4000)⟩, ⟨127, true, (69703/500000)⟩, ⟨17, true, (145801/1000000)⟩, ⟨569, true, (25331/200000)⟩, ⟨156, true, (80229/500000)⟩, ⟨148, true, (280611/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [70, 64, 40, 38, 14, 67, 46], ⟨246, true, (256231/1000000)⟩⟩, ⟨.polynomial 11, [25, 68, 58, 21, 2, 65, 46], ⟨146, true, (79027/500000)⟩⟩, ⟨.polynomial 44, [41, 65, 13, 38, 75, 68, 48], ⟨47, true, (261523/1000000)⟩⟩, ⟨.polynomial 45, [81, 61, 76, 73, 32, 15, 55], ⟨257, true, (15497/100000)⟩⟩, ⟨.polynomial 12, [42, 2, 68, 74, 73, 70, 48], ⟨236, true, (323977/1000000)⟩⟩, ⟨.polynomial 13, [69, 63, 60, 71, 42, 3, 49], ⟨367, true, (212929/1000000)⟩⟩, ⟨.polynomial 61, [26, 32, 15, 66, 14, 4, 48], ⟨346, true, (20321/125000)⟩⟩, ⟨.polynomial 46, [74, 31, 27, 64, 73, 12, 51], ⟨369, true, (276101/1000000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (276101/1000000)⟩, ⟨346, true, (20321/125000)⟩, ⟨367, true, (212929/1000000)⟩, ⟨236, true, (323977/1000000)⟩, ⟨257, true, (15497/100000)⟩, ⟨47, true, (261523/1000000)⟩, ⟨146, true, (79027/500000)⟩, ⟨246, true, (256231/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [86, 62, 26, 76, 85, 35, 56], ⟨79, true, (99457/1000000)⟩⟩, ⟨.polynomial 47, [9, 50, 69], ⟨45, true, (237123/500000)⟩⟩, ⟨.polynomial 17, [83, 14, 12], ⟨15, true, (415551/1000000)⟩⟩, ⟨.polynomial 58, [15, 43, 32], ⟨16, true, (187259/500000)⟩⟩, ⟨.polynomial 63, [44, 3, 42], ⟨69, true, (176987/500000)⟩⟩, ⟨.polynomial 18, [8, 82, 77], ⟨235, true, (509977/1000000)⟩⟩, ⟨.polynomial 48, [10, 17, 16], ⟨125, true, (235563/500000)⟩⟩, ⟨.polynomial 49, [11, 83, 42], ⟨259, true, (437981/1000000)⟩⟩]
def state25 : List Endpoint := [⟨259, true, (437981/1000000)⟩, ⟨125, true, (235563/500000)⟩, ⟨235, true, (509977/1000000)⟩, ⟨69, true, (176987/500000)⟩, ⟨16, true, (187259/500000)⟩, ⟨15, true, (415551/1000000)⟩, ⟨45, true, (237123/500000)⟩, ⟨79, true, (99457/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 50, [19, 49, 37], ⟨126, true, (12751/31250)⟩⟩, ⟨.polynomial 20, [81, 11, 72], ⟨357, true, (398929/1000000)⟩⟩, ⟨.polynomial 21, [82, 10, 23], ⟨359, true, (123939/250000)⟩⟩, ⟨.polynomial 22, [79, 17, 25], ⟨145, true, (51439/125000)⟩⟩, ⟨.polynomial 23, [80, 77, 25], ⟨459, true, (62531/200000)⟩⟩, ⟨.polynomial 24, [7, 49], ⟨237, true, (247931/1000000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (415551/1000000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (73561/125000)⟩⟩]
def state26 : List Endpoint := [⟨134, false, (73561/125000)⟩, ⟨13, true, (415551/1000000)⟩, ⟨237, true, (247931/1000000)⟩, ⟨459, true, (62531/200000)⟩, ⟨145, true, (51439/125000)⟩, ⟨359, true, (123939/250000)⟩, ⟨357, true, (398929/1000000)⟩, ⟨126, true, (12751/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [44], ⟨345, false, (289191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [77, 83, 29, 22, 12, 82, 49], ⟨679, true, (138149/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 28, 30, 99, 49, 95, 9], ⟨267, true, (159101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 29, 31, 100, 103, 94, 93], ⟨347, true, (135879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [78, 92, 97, 23, 57, 53, 101], ⟨67, true, (14893/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [79, 93, 98, 24, 39, 75], ⟨136, false, (272273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [80, 94, 99, 25, 15, 50], ⟨156, true, (160879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [81, 95, 100, 26, 15, 12], ⟨569, true, (25419/200000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (25419/200000)⟩, ⟨156, true, (160879/1000000)⟩, ⟨136, false, (272273/500000)⟩, ⟨67, true, (14893/125000)⟩, ⟨347, true, (135879/500000)⟩, ⟨267, true, (159101/1000000)⟩, ⟨679, true, (138149/1000000)⟩, ⟨345, false, (289191/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨569, true, (25419/200000)⟩, ⟨156, true, (160879/1000000)⟩, ⟨136, false, (272273/500000)⟩, ⟨67, true, (14893/125000)⟩, ⟨347, true, (135879/500000)⟩, ⟨267, true, (159101/1000000)⟩, ⟨679, true, (138149/1000000)⟩, ⟨345, false, (289191/1000000)⟩, ⟨134, false, (73561/125000)⟩, ⟨13, true, (415551/1000000)⟩, ⟨237, true, (247931/1000000)⟩, ⟨459, true, (62531/200000)⟩, ⟨145, true, (51439/125000)⟩, ⟨359, true, (123939/250000)⟩, ⟨357, true, (398929/1000000)⟩, ⟨235, true, (509977/1000000)⟩, ⟨16, true, (187259/500000)⟩, ⟨45, true, (237123/500000)⟩, ⟨369, true, (276101/1000000)⟩, ⟨346, true, (20321/125000)⟩, ⟨367, true, (212929/1000000)⟩, ⟨257, true, (15497/100000)⟩, ⟨47, true, (261523/1000000)⟩, ⟨146, true, (79027/500000)⟩, ⟨246, true, (256231/1000000)⟩, ⟨148, true, (280611/1000000)⟩, ⟨358, true, (85859/500000)⟩, ⟨123, true, (335367/1000000)⟩, ⟨135, true, (710809/1000000)⟩, ⟨167, true, (110959/1000000)⟩, ⟨136, true, (106299/250000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 39, 40, 42, 52, 53, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [39, 51, 58, 10, 24, 19, 47], ⟨467, true, (124687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 49, 54, 5, 71, 70, 68], ⟨27, true, (105621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [10, 50, 55, 6, 29, 62], ⟨127, true, (69919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 51, 56, 7, 60, 39], ⟨357, false, (131193/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 52, 57, 8, 11, 38], ⟨457, false, (413453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 53, 58, 9, 33, 17], ⟨157, true, (88681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 54, 59, 10, 19, 17, 52], ⟨579, true, (598/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [43, 8, 37, 61, 62, 56, 32], ⟨468, true, (57257/500000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (57257/500000)⟩, ⟨579, true, (598/3125)⟩, ⟨157, true, (88681/500000)⟩, ⟨457, false, (413453/1000000)⟩, ⟨357, false, (131193/250000)⟩, ⟨127, true, (69919/500000)⟩, ⟨27, true, (105621/1000000)⟩, ⟨467, true, (124687/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [44, 2, 61, 22, 73, 17], ⟨37, true, (277741/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 54, 29, 63, 61, 55, 53], ⟨169, true, (62981/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 39, 30, 63, 19, 26], ⟨17, true, (37159/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 56, 10, 61, 80, 79, 9], ⟨26, true, (29671/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [45, 12, 59, 62, 68, 40, 64], ⟨136, true, (425779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [46, 13, 60, 63, 61, 7, 57], ⟨167, true, (27787/250000)⟩⟩, ⟨.polynomial 28, [59, 0], ⟨135, true, (355499/500000)⟩⟩, ⟨.polynomial 29, [37, 4, 63], ⟨14, true, (503159/1000000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (503159/1000000)⟩, ⟨135, true, (355499/500000)⟩, ⟨167, true, (27787/250000)⟩, ⟨136, true, (425779/1000000)⟩, ⟨26, true, (29671/200000)⟩, ⟨17, true, (37159/250000)⟩, ⟨169, true, (62981/500000)⟩, ⟨37, true, (277741/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [79, 5, 10], ⟨15, true, (209499/500000)⟩⟩, ⟨.polynomial 30, [6, 20, 3], ⟨16, true, (23683/62500)⟩⟩, ⟨.polynomial 51, [39, 15, 12], ⟨125, true, (47217/100000)⟩⟩, ⟨.polynomial 31, [40, 77, 12], ⟨259, true, (43933/100000)⟩⟩, ⟨.polynomial 32, [17, 25, 6], ⟨126, true, (410087/1000000)⟩⟩, ⟨.polynomial 34, [75, 39, 21], ⟨359, true, (124049/250000)⟩⟩, ⟨.polynomial 53, [72, 45, 23], ⟨145, true, (411933/1000000)⟩⟩, ⟨.polynomial 35, [73, 22, 68], ⟨457, true, (310687/1000000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (310687/1000000)⟩, ⟨145, true, (411933/1000000)⟩, ⟨359, true, (124049/250000)⟩, ⟨126, true, (410087/1000000)⟩, ⟨259, true, (43933/100000)⟩, ⟨125, true, (47217/100000)⟩, ⟨16, true, (23683/62500)⟩, ⟨15, true, (209499/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [94, 9, 33, 39, 67], ⟨123, true, (342857/1000000)⟩⟩, ⟨.polynomial 55, [34, 51, 89, 10, 68], ⟨138, true, (190133/1000000)⟩⟩, ⟨.polynomial 38, [83, 0, 81, 11, 34], ⟨358, true, (43359/250000)⟩⟩, ⟨.polynomial 56, [83, 76, 82, 4, 34], ⟨148, true, (140571/500000)⟩⟩, ⟨.polynomial 64, [96, 42, 91, 43, 71], ⟨257, true, (77737/500000)⟩⟩, ⟨.polynomial 3, [10, 83, 88, 14, 69], ⟨156, true, (80523/500000)⟩⟩, ⟨.polynomial 39, [89, 8, 10, 84, 70], ⟨569, true, (127339/1000000)⟩⟩, ⟨.polynomial 57, [40, 17, 13, 84, 33], ⟨17, true, (149533/1000000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (149533/1000000)⟩, ⟨569, true, (127339/1000000)⟩, ⟨156, true, (80523/500000)⟩, ⟨257, true, (77737/500000)⟩, ⟨148, true, (140571/500000)⟩, ⟨358, true, (43359/250000)⟩, ⟨138, true, (190133/1000000)⟩, ⟨123, true, (342857/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [7, 80, 92, 85, 40], ⟨127, true, (141021/1000000)⟩⟩, ⟨.polynomial 6, [18, 81, 86, 10, 41], ⟨157, true, (177459/1000000)⟩⟩, ⟨.polynomial 41, [90, 80, 86, 11, 70], ⟨149, true, (38947/200000)⟩⟩, ⟨.polynomial 42, [19, 89, 58, 100, 17, 92, 71], ⟨46, true, (67661/250000)⟩⟩, ⟨.polynomial 43, [96, 90, 59, 51, 15, 93, 72], ⟨246, true, (129001/500000)⟩⟩, ⟨.polynomial 11, [27, 94, 84, 22, 2, 91, 72], ⟨146, true, (79067/500000)⟩⟩, ⟨.polynomial 44, [55, 91, 14, 47, 101, 94, 74], ⟨47, true, (266603/1000000)⟩⟩, ⟨.polynomial 12, [54, 1, 93, 99, 98, 95, 73], ⟨236, true, (162491/500000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (162491/500000)⟩, ⟨47, true, (266603/1000000)⟩, ⟨146, true, (79067/500000)⟩, ⟨246, true, (129001/500000)⟩, ⟨46, true, (67661/250000)⟩, ⟨149, true, (38947/200000)⟩, ⟨157, true, (177459/1000000)⟩, ⟨127, true, (141021/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (162491/500000)⟩, ⟨47, true, (266603/1000000)⟩, ⟨146, true, (79067/500000)⟩, ⟨246, true, (129001/500000)⟩, ⟨46, true, (67661/250000)⟩, ⟨157, true, (177459/1000000)⟩, ⟨127, true, (141021/1000000)⟩, ⟨17, true, (149533/1000000)⟩, ⟨569, true, (127339/1000000)⟩, ⟨156, true, (80523/500000)⟩, ⟨257, true, (77737/500000)⟩, ⟨148, true, (140571/500000)⟩, ⟨358, true, (43359/250000)⟩, ⟨138, true, (190133/1000000)⟩, ⟨123, true, (342857/1000000)⟩, ⟨15, true, (209499/500000)⟩, ⟨135, true, (355499/500000)⟩, ⟨167, true, (27787/250000)⟩, ⟨136, true, (425779/1000000)⟩, ⟨26, true, (29671/200000)⟩, ⟨169, true, (62981/500000)⟩, ⟨37, true, (277741/1000000)⟩, ⟨468, true, (57257/500000)⟩, ⟨579, true, (598/3125)⟩, ⟨357, false, (131193/250000)⟩, ⟨27, true, (105621/1000000)⟩, ⟨67, true, (14893/125000)⟩, ⟨267, true, (159101/1000000)⟩, ⟨679, true, (138149/1000000)⟩, ⟨357, true, (398929/1000000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨125, false, (93545036901/125000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 25, 26, 27, 28, 30, 31, 32, 33, 36, 38, 43, 45, 46, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [53, 47, 44, 55, 29, 2, 33], ⟨367, true, (213367/1000000)⟩⟩, ⟨.polynomial 61, [17, 23, 14, 50, 13, 3, 32], ⟨346, true, (32717/200000)⟩⟩, ⟨.polynomial 46, [58, 22, 18, 48, 57, 10, 35], ⟨369, true, (276741/1000000)⟩⟩, ⟨.polynomial 62, [70, 46, 18, 60, 69, 26, 40], ⟨79, true, (1568/15625)⟩⟩, ⟨.polynomial 47, [8, 34, 53], ⟨45, true, (477511/1000000)⟩⟩, ⟨.polynomial 17, [67, 12, 10], ⟨15, true, (52499/125000)⟩⟩, ⟨.polynomial 58, [13, 32, 23], ⟨16, true, (15193/40000)⟩⟩, ⟨.polynomial 63, [33, 3, 35], ⟨69, true, (71529/200000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (71529/200000)⟩, ⟨16, true, (15193/40000)⟩, ⟨15, true, (52499/125000)⟩, ⟨45, true, (477511/1000000)⟩, ⟨79, true, (1568/15625)⟩, ⟨369, true, (276741/1000000)⟩, ⟨346, true, (32717/200000)⟩, ⟨367, true, (213367/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [8, 66, 61], ⟨235, true, (255491/500000)⟩⟩, ⟨.polynomial 48, [19, 15, 14], ⟨125, true, (236977/500000)⟩⟩, ⟨.polynomial 49, [20, 67, 33], ⟨259, true, (219917/500000)⟩⟩, ⟨.polynomial 50, [17, 38, 28], ⟨126, true, (41127/100000)⟩⟩, ⟨.polynomial 20, [65, 11, 56], ⟨357, true, (399367/1000000)⟩⟩, ⟨.polynomial 21, [66, 10, 21], ⟨359, true, (12427/25000)⟩⟩, ⟨.polynomial 22, [63, 16, 23], ⟨145, true, (20609/50000)⟩⟩, ⟨.polynomial 23, [64, 61, 23], ⟨459, true, (313339/1000000)⟩⟩]
def state34 : List Endpoint := [⟨459, true, (313339/1000000)⟩, ⟨145, true, (20609/50000)⟩, ⟨359, true, (12427/25000)⟩, ⟨357, true, (399367/1000000)⟩, ⟨126, true, (41127/100000)⟩, ⟨259, true, (219917/500000)⟩, ⟨125, true, (236977/500000)⟩, ⟨235, true, (255491/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [7, 40], ⟨237, true, (248861/1000000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (52499/125000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (29391/50000)⟩⟩, ⟨.polynomial 27, [35], ⟨345, false, (144501/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [61, 67, 27, 21, 12, 66, 40], ⟨679, true, (138867/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 26, 28, 83, 40, 79, 9], ⟨267, true, (79879/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [62, 27, 29, 84, 87, 78, 77], ⟨347, true, (271917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [62, 76, 81, 23, 48, 44, 85], ⟨67, true, (119863/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (119863/1000000)⟩, ⟨347, true, (271917/1000000)⟩, ⟨267, true, (79879/500000)⟩, ⟨679, true, (138867/1000000)⟩, ⟨345, false, (144501/500000)⟩, ⟨134, false, (29391/50000)⟩, ⟨13, true, (52499/125000)⟩, ⟨237, true, (248861/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [63, 77, 82, 24, 38, 59], ⟨136, false, (271763/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [64, 78, 83, 25, 15, 41], ⟨156, true, (161289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [65, 79, 84, 26, 15, 12], ⟨569, true, (15941/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [65, 77, 84, 10, 30, 25, 73], ⟨467, true, (62533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 75, 80, 5, 97, 96, 94], ⟨27, true, (26409/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [10, 76, 81, 6, 43, 88], ⟨127, true, (70591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 77, 82, 7, 86, 65], ⟨357, false, (524447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 78, 83, 8, 11, 64], ⟨457, false, (206641/500000)⟩⟩]
def state36 : List Endpoint := [⟨457, false, (206641/500000)⟩, ⟨357, false, (524447/1000000)⟩, ⟨127, true, (70591/500000)⟩, ⟨27, true, (26409/250000)⟩, ⟨467, true, (62533/500000)⟩, ⟨569, true, (15941/125000)⟩, ⟨156, true, (161289/1000000)⟩, ⟨136, false, (271763/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 79, 84, 9, 48, 17], ⟨157, true, (177699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 80, 85, 10, 19, 17, 78], ⟨579, true, (19179/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [69, 8, 52, 87, 88, 82, 45], ⟨468, true, (4583/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [70, 2, 87, 22, 99, 17], ⟨37, true, (280153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 80, 35, 89, 87, 81, 79], ⟨169, true, (125983/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 54, 36, 89, 19, 30], ⟨17, true, (1207/8000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 82, 10, 87, 106, 105, 9], ⟨26, true, (9279/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [71, 12, 85, 88, 94, 55, 90], ⟨136, true, (426003/1000000)⟩⟩]
def state37 : List Endpoint := [⟨136, true, (426003/1000000)⟩, ⟨26, true, (9279/62500)⟩, ⟨17, true, (1207/8000)⟩, ⟨169, true, (125983/1000000)⟩, ⟨37, true, (280153/1000000)⟩, ⟨468, true, (4583/40000)⟩, ⟨579, true, (19179/100000)⟩, ⟨157, true, (177699/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨136, true, (426003/1000000)⟩, ⟨26, true, (9279/62500)⟩, ⟨17, true, (1207/8000)⟩, ⟨169, true, (125983/1000000)⟩, ⟨37, true, (280153/1000000)⟩, ⟨468, true, (4583/40000)⟩, ⟨579, true, (19179/100000)⟩, ⟨157, true, (177699/1000000)⟩, ⟨357, false, (524447/1000000)⟩, ⟨127, true, (70591/500000)⟩, ⟨27, true, (26409/250000)⟩, ⟨467, true, (62533/500000)⟩, ⟨569, true, (15941/125000)⟩, ⟨156, true, (161289/1000000)⟩, ⟨136, false, (271763/500000)⟩, ⟨67, true, (119863/1000000)⟩, ⟨267, true, (79879/500000)⟩, ⟨679, true, (138867/1000000)⟩, ⟨345, false, (144501/500000)⟩, ⟨134, false, (29391/50000)⟩, ⟨13, true, (52499/125000)⟩, ⟨357, true, (399367/1000000)⟩, ⟨235, true, (255491/500000)⟩, ⟨45, true, (477511/1000000)⟩, ⟨369, true, (276741/1000000)⟩, ⟨47, true, (266603/1000000)⟩, ⟨146, true, (79067/500000)⟩, ⟨257, true, (77737/500000)⟩, ⟨358, true, (43359/250000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 31, 35, 37, 41, 42, 50, 52, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [31, 12, 44, 47, 45, 7, 41], ⟨167, true, (5561/50000)⟩⟩, ⟨.polynomial 28, [43, 0], ⟨135, true, (71107/100000)⟩⟩, ⟨.polynomial 29, [27, 4, 47], ⟨14, true, (255239/500000)⟩⟩, ⟨.polynomial 30, [5, 18, 2], ⟨16, true, (190979/500000)⟩⟩, ⟨.polynomial 51, [31, 13, 11], ⟨125, true, (94871/200000)⟩⟩, ⟨.polynomial 31, [32, 60, 11], ⟨259, true, (55033/125000)⟩⟩, ⟨.polynomial 32, [15, 22, 5], ⟨126, true, (1288/3125)⟩⟩, ⟨.polynomial 34, [58, 31, 19], ⟨359, true, (497269/1000000)⟩⟩]
def state38 : List Endpoint := [⟨359, true, (497269/1000000)⟩, ⟨126, true, (1288/3125)⟩, ⟨259, true, (55033/125000)⟩, ⟨125, true, (94871/200000)⟩, ⟨16, true, (190979/500000)⟩, ⟨14, true, (255239/500000)⟩, ⟨135, true, (71107/100000)⟩, ⟨167, true, (5561/50000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [55, 34, 21], ⟨145, true, (412423/1000000)⟩⟩, ⟨.polynomial 35, [56, 20, 51], ⟨457, true, (155533/500000)⟩⟩, ⟨.polynomial 36, [77, 8, 30, 32, 50], ⟨123, true, (173089/500000)⟩⟩, ⟨.polynomial 55, [31, 39, 72, 9, 51], ⟨138, true, (191973/1000000)⟩⟩, ⟨.polynomial 38, [66, 0, 64, 10, 31], ⟨358, true, (43559/250000)⟩⟩, ⟨.polynomial 56, [66, 59, 65, 4, 31], ⟨148, true, (281483/1000000)⟩⟩, ⟨.polynomial 64, [79, 35, 74, 36, 54], ⟨257, true, (9731/62500)⟩⟩, ⟨.polynomial 3, [10, 66, 71, 13, 52], ⟨156, true, (80677/500000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (80677/500000)⟩, ⟨257, true, (9731/62500)⟩, ⟨148, true, (281483/1000000)⟩, ⟨358, true, (43559/250000)⟩, ⟨138, true, (191973/1000000)⟩, ⟨123, true, (173089/500000)⟩, ⟨457, true, (155533/500000)⟩, ⟨145, true, (412423/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 39, [72, 8, 10, 67, 53], ⟨569, true, (31903/250000)⟩⟩, ⟨.polynomial 57, [37, 16, 13, 67, 31], ⟨17, true, (2364/15625)⟩⟩, ⟨.polynomial 40, [7, 63, 75, 68, 37], ⟨127, true, (141707/1000000)⟩⟩, ⟨.polynomial 6, [17, 64, 69, 10, 38], ⟨157, true, (177749/1000000)⟩⟩, ⟨.polynomial 41, [73, 63, 69, 11, 54], ⟨149, true, (24363/125000)⟩⟩, ⟨.polynomial 42, [18, 72, 47, 83, 17, 75, 55], ⟨46, true, (272253/1000000)⟩⟩, ⟨.polynomial 43, [79, 73, 48, 44, 15, 76, 56], ⟨246, true, (258731/1000000)⟩⟩, ⟨.polynomial 11, [26, 77, 67, 21, 2, 74, 56], ⟨146, true, (158173/1000000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (158173/1000000)⟩, ⟨246, true, (258731/1000000)⟩, ⟨46, true, (272253/1000000)⟩, ⟨149, true, (24363/125000)⟩, ⟨157, true, (177749/1000000)⟩, ⟨127, true, (141707/1000000)⟩, ⟨17, true, (2364/15625)⟩, ⟨569, true, (31903/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 44, [47, 74, 14, 44, 84, 77, 58], ⟨47, true, (2151/8000)⟩⟩, ⟨.polynomial 12, [47, 1, 76, 82, 81, 78, 57], ⟨236, true, (65063/200000)⟩⟩, ⟨.polynomial 13, [77, 71, 68, 79, 47, 2, 58], ⟨367, true, (8541/40000)⟩⟩, ⟨.polynomial 61, [25, 32, 15, 74, 14, 3, 57], ⟨346, true, (32809/200000)⟩⟩, ⟨.polynomial 46, [82, 31, 26, 72, 81, 11, 60], ⟨369, true, (69249/250000)⟩⟩, ⟨.polynomial 65, [93, 46, 25, 84, 30, 70, 64], ⟨79, true, (12591/125000)⟩⟩, ⟨.polynomial 47, [8, 59, 77], ⟨45, true, (5989/12500)⟩⟩, ⟨.polynomial 17, [91, 13, 11], ⟨15, true, (84409/200000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (84409/200000)⟩, ⟨45, true, (5989/12500)⟩, ⟨79, true, (12591/125000)⟩, ⟨369, true, (69249/250000)⟩, ⟨346, true, (32809/200000)⟩, ⟨367, true, (8541/40000)⟩, ⟨236, true, (65063/200000)⟩, ⟨47, true, (2151/8000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 58, [14, 47, 31], ⟨16, true, (382379/1000000)⟩⟩, ⟨.polynomial 63, [48, 3, 50], ⟨69, true, (179729/500000)⟩⟩, ⟨.polynomial 18, [8, 90, 85], ⟨235, true, (102263/200000)⟩⟩, ⟨.polynomial 48, [20, 16, 15], ⟨125, true, (29697/62500)⟩⟩, ⟨.polynomial 49, [21, 91, 42], ⟨259, true, (220243/500000)⟩⟩, ⟨.polynomial 50, [18, 53, 36], ⟨126, true, (82537/200000)⟩⟩, ⟨.polynomial 20, [89, 11, 80], ⟨357, true, (15981/40000)⟩⟩, ⟨.polynomial 21, [90, 10, 22], ⟨359, true, (62201/125000)⟩⟩]
def state42 : List Endpoint := [⟨359, true, (62201/125000)⟩, ⟨357, true, (15981/40000)⟩, ⟨126, true, (82537/200000)⟩, ⟨259, true, (220243/500000)⟩, ⟨125, true, (29697/62500)⟩, ⟨235, true, (102263/200000)⟩, ⟨69, true, (179729/500000)⟩, ⟨16, true, (382379/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨359, true, (62201/125000)⟩, ⟨357, true, (15981/40000)⟩, ⟨126, true, (82537/200000)⟩, ⟨259, true, (220243/500000)⟩, ⟨125, true, (29697/62500)⟩, ⟨235, true, (102263/200000)⟩, ⟨69, true, (179729/500000)⟩, ⟨16, true, (382379/1000000)⟩, ⟨15, true, (84409/200000)⟩, ⟨45, true, (5989/12500)⟩, ⟨369, true, (69249/250000)⟩, ⟨346, true, (32809/200000)⟩, ⟨367, true, (8541/40000)⟩, ⟨236, true, (65063/200000)⟩, ⟨47, true, (2151/8000)⟩, ⟨146, true, (158173/1000000)⟩, ⟨246, true, (258731/1000000)⟩, ⟨157, true, (177749/1000000)⟩, ⟨17, true, (2364/15625)⟩, ⟨569, true, (31903/250000)⟩, ⟨156, true, (80677/500000)⟩, ⟨257, true, (9731/62500)⟩, ⟨148, true, (281483/1000000)⟩, ⟨358, true, (43559/250000)⟩, ⟨123, true, (173089/500000)⟩, ⟨135, true, (71107/100000)⟩, ⟨167, true, (5561/50000)⟩, ⟨136, true, (426003/1000000)⟩, ⟨26, true, (9279/62500)⟩, ⟨169, true, (125983/1000000)⟩, ⟨37, true, (280153/1000000)⟩, ⟨357, false, (524447/1000000)⟩, ⟨27, true, (26409/250000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 29, 38, 39, 40, 41, 43, 44, 48, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [51, 15, 20], ⟨145, true, (412527/1000000)⟩⟩, ⟨.polynomial 23, [52, 49, 20], ⟨459, true, (78403/250000)⟩⟩, ⟨.polynomial 24, [7, 33], ⟨237, true, (124593/500000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (84409/200000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (587473/1000000)⟩⟩, ⟨.polynomial 27, [30], ⟨345, false, (28893/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [49, 55, 24, 20, 12, 54, 35], ⟨679, true, (139209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 24, 25, 71, 35, 67, 9], ⟨267, true, (160041/1000000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (160041/1000000)⟩, ⟨679, true, (139209/1000000)⟩, ⟨345, false, (28893/100000)⟩, ⟨134, false, (587473/1000000)⟩, ⟨13, true, (84409/200000)⟩, ⟨237, true, (124593/500000)⟩, ⟨459, true, (78403/250000)⟩, ⟨145, true, (412527/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 25, 26, 72, 75, 66, 65], ⟨347, true, (135991/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 64, 69, 22, 41, 39, 73], ⟨67, true, (60097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [51, 65, 70, 23, 34, 48], ⟨136, false, (271537/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [52, 66, 71, 24, 15, 36], ⟨156, true, (80731/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [53, 67, 72, 25, 15, 12], ⟨569, true, (15961/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [53, 65, 72, 10, 29, 24, 61], ⟨467, true, (31307/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 63, 68, 5, 85, 84, 82], ⟨27, true, (105643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [10, 64, 69, 6, 39, 76], ⟨127, true, (141791/1000000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (141791/1000000)⟩, ⟨27, true, (105643/1000000)⟩, ⟨467, true, (31307/250000)⟩, ⟨569, true, (15961/125000)⟩, ⟨156, true, (80731/500000)⟩, ⟨136, false, (271537/500000)⟩, ⟨67, true, (60097/500000)⟩, ⟨347, true, (135991/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 65, 70, 7, 74, 54], ⟨357, false, (262139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 66, 71, 8, 11, 53], ⟨457, false, (413197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 67, 72, 9, 43, 17], ⟨157, true, (177871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 68, 73, 10, 19, 17, 66], ⟨579, true, (7679/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [58, 8, 47, 75, 76, 70, 42], ⟨468, true, (57307/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [59, 2, 75, 22, 87, 17], ⟨37, true, (140623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [5, 68, 34, 77, 75, 69, 67], ⟨169, true, (125993/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 49, 35, 77, 19, 30], ⟨17, true, (30383/200000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (30383/200000)⟩, ⟨169, true, (125993/1000000)⟩, ⟨37, true, (140623/500000)⟩, ⟨468, true, (57307/500000)⟩, ⟨579, true, (7679/40000)⟩, ⟨157, true, (177871/1000000)⟩, ⟨457, false, (413197/1000000)⟩, ⟨357, false, (262139/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 70, 10, 75, 94, 93, 9], ⟨26, true, (4641/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [60, 12, 73, 76, 82, 50, 78], ⟨136, true, (213043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [61, 13, 74, 77, 75, 7, 71], ⟨167, true, (111257/1000000)⟩⟩, ⟨.polynomial 28, [73, 0], ⟨135, true, (711107/1000000)⟩⟩, ⟨.polynomial 29, [42, 4, 77], ⟨14, true, (51379/100000)⟩⟩, ⟨.polynomial 30, [5, 19, 2], ⟨16, true, (191683/500000)⟩⟩, ⟨.polynomial 51, [51, 14, 11], ⟨125, true, (237679/500000)⟩⟩, ⟨.polynomial 31, [52, 90, 11], ⟨259, true, (440671/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (440671/1000000)⟩, ⟨125, true, (237679/500000)⟩, ⟨16, true, (191683/500000)⟩, ⟨14, true, (51379/100000)⟩, ⟨135, true, (711107/1000000)⟩, ⟨167, true, (111257/1000000)⟩, ⟨136, true, (213043/500000)⟩, ⟨26, true, (4641/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨259, true, (440671/1000000)⟩, ⟨125, true, (237679/500000)⟩, ⟨16, true, (191683/500000)⟩, ⟨14, true, (51379/100000)⟩, ⟨135, true, (711107/1000000)⟩, ⟨167, true, (111257/1000000)⟩, ⟨136, true, (213043/500000)⟩, ⟨26, true, (4641/31250)⟩, ⟨169, true, (125993/1000000)⟩, ⟨37, true, (140623/500000)⟩, ⟨468, true, (57307/500000)⟩, ⟨579, true, (7679/40000)⟩, ⟨357, false, (262139/500000)⟩, ⟨127, true, (141791/1000000)⟩, ⟨27, true, (105643/1000000)⟩, ⟨467, true, (31307/250000)⟩, ⟨569, true, (15961/125000)⟩, ⟨156, true, (80731/500000)⟩, ⟨136, false, (271537/500000)⟩, ⟨67, true, (60097/500000)⟩, ⟨267, true, (160041/1000000)⟩, ⟨679, true, (139209/1000000)⟩, ⟨345, false, (28893/100000)⟩, ⟨134, false, (587473/1000000)⟩, ⟨13, true, (84409/200000)⟩, ⟨357, true, (15981/40000)⟩, ⟨235, true, (102263/200000)⟩, ⟨45, true, (5989/12500)⟩, ⟨369, true, (69249/250000)⟩, ⟨146, true, (158173/1000000)⟩, ⟨358, true, (43559/250000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 33, 37, 41, 42, 47, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 32, [13, 20, 5], ⟨126, true, (413089/1000000)⟩⟩, ⟨.polynomial 34, [54, 29, 17], ⟨359, true, (124421/250000)⟩⟩, ⟨.polynomial 53, [51, 31, 19], ⟨145, true, (82527/200000)⟩⟩, ⟨.polynomial 35, [52, 18, 47], ⟨457, true, (77807/250000)⟩⟩, ⟨.polynomial 36, [73, 8, 28, 30, 46], ⟨123, true, (347649/1000000)⟩⟩, ⟨.polynomial 55, [29, 35, 68, 9, 47], ⟨138, true, (96417/500000)⟩⟩, ⟨.polynomial 38, [62, 0, 60, 10, 29], ⟨358, true, (87311/500000)⟩⟩, ⟨.polynomial 56, [62, 55, 61, 4, 29], ⟨148, true, (140811/500000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (140811/500000)⟩, ⟨358, true, (87311/500000)⟩, ⟨138, true, (96417/500000)⟩, ⟨123, true, (347649/1000000)⟩, ⟨457, true, (77807/250000)⟩, ⟨145, true, (82527/200000)⟩, ⟨359, true, (124421/250000)⟩, ⟨126, true, (413089/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [75, 33, 70, 34, 50], ⟨257, true, (155773/1000000)⟩⟩, ⟨.polynomial 3, [10, 62, 67, 13, 48], ⟨156, true, (32299/200000)⟩⟩, ⟨.polynomial 39, [68, 8, 10, 63, 49], ⟨569, true, (31931/250000)⟩⟩, ⟨.polynomial 57, [35, 16, 13, 63, 29], ⟨17, true, (9507/62500)⟩⟩, ⟨.polynomial 40, [7, 59, 71, 64, 35], ⟨127, true, (17753/125000)⟩⟩, ⟨.polynomial 6, [17, 60, 65, 10, 36], ⟨157, true, (88947/500000)⟩⟩, ⟨.polynomial 41, [69, 59, 65, 11, 50], ⟨149, true, (194977/1000000)⟩⟩, ⟨.polynomial 42, [18, 68, 44, 79, 17, 71, 51], ⟨46, true, (8531/31250)⟩⟩]
def state48 : List Endpoint := [⟨46, true, (8531/31250)⟩, ⟨149, true, (194977/1000000)⟩, ⟨157, true, (88947/500000)⟩, ⟨127, true, (17753/125000)⟩, ⟨17, true, (9507/62500)⟩, ⟨569, true, (31931/250000)⟩, ⟨156, true, (32299/200000)⟩, ⟨257, true, (155773/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 43, [75, 69, 45, 42, 15, 72, 52], ⟨246, true, (259037/1000000)⟩⟩, ⟨.polynomial 11, [25, 73, 63, 21, 2, 70, 52], ⟨146, true, (15819/100000)⟩⟩, ⟨.polynomial 44, [45, 70, 14, 42, 80, 73, 54], ⟨47, true, (269931/1000000)⟩⟩, ⟨.polynomial 12, [45, 1, 72, 78, 77, 74, 53], ⟨236, true, (325429/1000000)⟩⟩, ⟨.polynomial 13, [73, 67, 64, 75, 45, 2, 54], ⟨367, true, (13349/62500)⟩⟩, ⟨.polynomial 61, [25, 31, 15, 70, 14, 3, 53], ⟨346, true, (10267/62500)⟩⟩, ⟨.polynomial 46, [78, 30, 26, 68, 77, 11, 56], ⟨369, true, (138551/500000)⟩⟩, ⟨.polynomial 65, [89, 44, 25, 80, 30, 66, 60], ⟨79, true, (50499/500000)⟩⟩]
def state49 : List Endpoint := [⟨79, true, (50499/500000)⟩, ⟨369, true, (138551/500000)⟩, ⟨346, true, (10267/62500)⟩, ⟨367, true, (13349/62500)⟩, ⟨236, true, (325429/1000000)⟩, ⟨47, true, (269931/1000000)⟩, ⟨146, true, (15819/100000)⟩, ⟨246, true, (259037/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [8, 55, 73], ⟨45, true, (479859/1000000)⟩⟩, ⟨.polynomial 17, [87, 13, 11], ⟨15, true, (211503/500000)⟩⟩, ⟨.polynomial 58, [14, 45, 31], ⟨16, true, (383563/1000000)⟩⟩, ⟨.polynomial 63, [46, 3, 48], ⟨69, true, (360401/1000000)⟩⟩, ⟨.polynomial 18, [8, 86, 81], ⟨235, true, (511429/1000000)⟩⟩, ⟨.polynomial 48, [20, 16, 15], ⟨125, true, (475691/1000000)⟩⟩, ⟨.polynomial 49, [21, 87, 41], ⟨259, true, (110187/250000)⟩⟩, ⟨.polynomial 50, [18, 51, 36], ⟨126, true, (206661/500000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (206661/500000)⟩, ⟨259, true, (110187/250000)⟩, ⟨125, true, (475691/1000000)⟩, ⟨235, true, (511429/1000000)⟩, ⟨69, true, (360401/1000000)⟩, ⟨16, true, (383563/1000000)⟩, ⟨15, true, (211503/500000)⟩, ⟨45, true, (479859/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨126, true, (206661/500000)⟩, ⟨259, true, (110187/250000)⟩, ⟨125, true, (475691/1000000)⟩, ⟨235, true, (511429/1000000)⟩, ⟨69, true, (360401/1000000)⟩, ⟨16, true, (383563/1000000)⟩, ⟨15, true, (211503/500000)⟩, ⟨45, true, (479859/1000000)⟩, ⟨369, true, (138551/500000)⟩, ⟨346, true, (10267/62500)⟩, ⟨367, true, (13349/62500)⟩, ⟨236, true, (325429/1000000)⟩, ⟨47, true, (269931/1000000)⟩, ⟨146, true, (15819/100000)⟩, ⟨246, true, (259037/1000000)⟩, ⟨157, true, (88947/500000)⟩, ⟨17, true, (9507/62500)⟩, ⟨569, true, (31931/250000)⟩, ⟨156, true, (32299/200000)⟩, ⟨257, true, (155773/1000000)⟩, ⟨148, true, (140811/500000)⟩, ⟨358, true, (87311/500000)⟩, ⟨123, true, (347649/1000000)⟩, ⟨135, true, (711107/1000000)⟩, ⟨167, true, (111257/1000000)⟩, ⟨136, true, (213043/500000)⟩, ⟨26, true, (4641/31250)⟩, ⟨169, true, (125993/1000000)⟩, ⟨37, true, (140623/500000)⟩, ⟨357, false, (262139/500000)⟩, ⟨27, true, (105643/1000000)⟩, ⟨56, true, (113867/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨35, true, (639383/1000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25, 27, 36, 37, 38, 39, 40, 41, 44, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 20, [53, 10, 44], ⟨357, true, (12487/31250)⟩⟩, ⟨.polynomial 21, [54, 9, 18], ⟨359, true, (248913/500000)⟩⟩, ⟨.polynomial 22, [51, 15, 20], ⟨145, true, (82537/200000)⟩⟩, ⟨.polynomial 23, [52, 49, 20], ⟨459, true, (78431/250000)⟩⟩, ⟨.polynomial 24, [7, 33], ⟨237, true, (124663/500000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (211503/500000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (117463/200000)⟩⟩, ⟨.polynomial 27, [30], ⟨345, false, (288893/1000000)⟩⟩]
def state51 : List Endpoint := [⟨345, false, (288893/1000000)⟩, ⟨134, false, (117463/200000)⟩, ⟨13, true, (211503/500000)⟩, ⟨237, true, (124663/500000)⟩, ⟨459, true, (78431/250000)⟩, ⟨145, true, (82537/200000)⟩, ⟨359, true, (248913/500000)⟩, ⟨357, true, (12487/31250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [49, 55, 24, 20, 12, 54, 35], ⟨679, true, (139381/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 24, 25, 71, 35, 67, 9], ⟨267, true, (160169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 25, 26, 72, 75, 66, 65], ⟨347, true, (54403/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 64, 69, 22, 41, 39, 73], ⟨67, true, (120343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [51, 65, 70, 23, 34, 48], ⟨136, false, (271437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [52, 66, 71, 24, 15, 36], ⟨156, true, (8077/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [53, 67, 72, 25, 15, 12], ⟨569, true, (127753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [53, 65, 72, 10, 29, 24, 61], ⟨467, true, (125301/1000000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (125301/1000000)⟩, ⟨569, true, (127753/1000000)⟩, ⟨156, true, (8077/50000)⟩, ⟨136, false, (271437/500000)⟩, ⟨67, true, (120343/1000000)⟩, ⟨347, true, (54403/200000)⟩, ⟨267, true, (160169/1000000)⟩, ⟨679, true, (139381/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 63, 68, 5, 85, 84, 82], ⟨27, true, (105647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [10, 64, 69, 6, 39, 76], ⟨127, true, (71031/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 65, 70, 7, 74, 54], ⟨357, false, (524201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 66, 71, 8, 11, 53], ⟨457, false, (206579/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 67, 72, 9, 43, 17], ⟨157, true, (177949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 68, 73, 10, 19, 17, 66], ⟨579, true, (96027/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [58, 8, 47, 75, 76, 70, 42], ⟨468, true, (11463/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 67, 33, 76, 74, 68, 66], ⟨169, true, (62999/500000)⟩⟩]
def state53 : List Endpoint := [⟨169, true, (62999/500000)⟩, ⟨468, true, (11463/100000)⟩, ⟨579, true, (96027/500000)⟩, ⟨157, true, (177949/1000000)⟩, ⟨457, false, (206579/500000)⟩, ⟨357, false, (524201/1000000)⟩, ⟨127, true, (71031/500000)⟩, ⟨27, true, (105647/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 48, 34, 76, 18, 29], ⟨17, true, (152399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [59, 11, 38, 74, 90, 89, 19], ⟨36, true, (432643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [6, 70, 10, 75, 94, 93, 9], ⟨26, true, (74267/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [60, 12, 73, 76, 82, 50, 78], ⟨136, true, (213061/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [61, 13, 74, 77, 75, 7, 71], ⟨167, true, (55637/500000)⟩⟩, ⟨.polynomial 28, [73, 0], ⟨135, true, (177781/250000)⟩⟩, ⟨.polynomial 66, [4, 61, 83], ⟨35, true, (63951/100000)⟩⟩, ⟨.polynomial 29, [43, 6, 78], ⟨14, true, (51533/100000)⟩⟩]
def state54 : List Endpoint := [⟨14, true, (51533/100000)⟩, ⟨35, true, (63951/100000)⟩, ⟨135, true, (177781/250000)⟩, ⟨167, true, (55637/500000)⟩, ⟨136, true, (213061/500000)⟩, ⟨26, true, (74267/500000)⟩, ⟨36, true, (432643/1000000)⟩, ⟨17, true, (152399/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨14, true, (51533/100000)⟩, ⟨35, true, (63951/100000)⟩, ⟨135, true, (177781/250000)⟩, ⟨167, true, (55637/500000)⟩, ⟨136, true, (213061/500000)⟩, ⟨26, true, (74267/500000)⟩, ⟨36, true, (432643/1000000)⟩, ⟨17, true, (152399/1000000)⟩, ⟨169, true, (62999/500000)⟩, ⟨468, true, (11463/100000)⟩, ⟨579, true, (96027/500000)⟩, ⟨157, true, (177949/1000000)⟩, ⟨357, false, (524201/1000000)⟩, ⟨127, true, (71031/500000)⟩, ⟨27, true, (105647/1000000)⟩, ⟨467, true, (125301/1000000)⟩, ⟨569, true, (127753/1000000)⟩, ⟨156, true, (8077/50000)⟩, ⟨136, false, (271437/500000)⟩, ⟨67, true, (120343/1000000)⟩, ⟨267, true, (160169/1000000)⟩, ⟨679, true, (139381/1000000)⟩, ⟨345, false, (288893/1000000)⟩, ⟨134, false, (117463/200000)⟩, ⟨13, true, (211503/500000)⟩, ⟨357, true, (12487/31250)⟩, ⟨235, true, (511429/1000000)⟩, ⟨45, true, (479859/1000000)⟩, ⟨369, true, (138551/500000)⟩, ⟨146, true, (15819/100000)⟩, ⟨257, true, (155773/1000000)⟩, ⟨358, true, (87311/500000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 31, 35, 39, 40, 45, 51, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 30, [7, 19, 3], ⟨16, true, (24001/62500)⟩⟩, ⟨.polynomial 51, [31, 14, 12], ⟨125, true, (59473/125000)⟩⟩, ⟨.polynomial 31, [32, 59, 12], ⟨259, true, (440827/1000000)⟩⟩, ⟨.polynomial 32, [16, 23, 6], ⟨126, true, (82701/200000)⟩⟩, ⟨.polynomial 34, [57, 32, 20], ⟨359, true, (99571/200000)⟩⟩, ⟨.polynomial 53, [54, 34, 22], ⟨145, true, (41273/100000)⟩⟩, ⟨.polynomial 35, [55, 21, 50], ⟨457, true, (311301/1000000)⟩⟩, ⟨.polynomial 36, [75, 9, 31, 33, 49], ⟨123, true, (348317/1000000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (348317/1000000)⟩, ⟨457, true, (311301/1000000)⟩, ⟨145, true, (41273/100000)⟩, ⟨359, true, (99571/200000)⟩, ⟨126, true, (82701/200000)⟩, ⟨259, true, (440827/1000000)⟩, ⟨125, true, (59473/125000)⟩, ⟨16, true, (24001/62500)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [9, 60, 32, 33, 44], ⟨37, true, (56353/200000)⟩⟩, ⟨.polynomial 55, [33, 40, 72, 11, 51], ⟨138, true, (48311/250000)⟩⟩, ⟨.polynomial 38, [66, 0, 64, 12, 33], ⟨358, true, (174803/1000000)⟩⟩, ⟨.polynomial 56, [66, 59, 65, 5, 33], ⟨148, true, (35211/125000)⟩⟩, ⟨.polynomial 1, [78, 65, 13, 70, 51], ⟨56, true, (28471/250000)⟩⟩, ⟨.polynomial 64, [79, 38, 75, 39, 55], ⟨257, true, (779/5000)⟩⟩, ⟨.polynomial 3, [12, 67, 72, 16, 53], ⟨156, true, (32311/200000)⟩⟩, ⟨.polynomial 39, [73, 10, 12, 68, 54], ⟨569, true, (15971/125000)⟩⟩]
def state56 : List Endpoint := [⟨569, true, (15971/125000)⟩, ⟨156, true, (32311/200000)⟩, ⟨257, true, (779/5000)⟩, ⟨56, true, (28471/250000)⟩, ⟨148, true, (35211/125000)⟩, ⟨358, true, (174803/1000000)⟩, ⟨138, true, (48311/250000)⟩, ⟨37, true, (56353/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [40, 19, 15, 68, 34], ⟨17, true, (15249/100000)⟩⟩, ⟨.polynomial 67, [9, 20, 13, 69, 35], ⟨127, true, (17779/125000)⟩⟩, ⟨.polynomial 6, [20, 65, 70, 12, 41], ⟨157, true, (177959/1000000)⟩⟩, ⟨.polynomial 41, [74, 64, 70, 13, 55], ⟨149, true, (19501/100000)⟩⟩, ⟨.polynomial 42, [20, 73, 49, 21, 19, 76, 56], ⟨46, true, (136679/500000)⟩⟩, ⟨.polynomial 43, [80, 74, 50, 47, 17, 77, 57], ⟨246, true, (259167/1000000)⟩⟩, ⟨.polynomial 11, [30, 78, 68, 24, 2, 75, 57], ⟨146, true, (158199/1000000)⟩⟩, ⟨.polynomial 44, [50, 75, 16, 47, 85, 78, 59], ⟨47, true, (270423/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (270423/1000000)⟩, ⟨146, true, (158199/1000000)⟩, ⟨246, true, (259167/1000000)⟩, ⟨46, true, (136679/500000)⟩, ⟨149, true, (19501/100000)⟩, ⟨157, true, (177959/1000000)⟩, ⟨127, true, (17779/125000)⟩, ⟨17, true, (15249/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 12, [50, 1, 77, 83, 82, 79, 58], ⟨236, true, (325471/1000000)⟩⟩, ⟨.polynomial 13, [78, 72, 69, 80, 50, 2, 59], ⟨367, true, (26701/125000)⟩⟩, ⟨.polynomial 61, [28, 35, 16, 75, 15, 3, 58], ⟨346, true, (82189/500000)⟩⟩, ⟨.polynomial 46, [83, 35, 29, 73, 82, 11, 61], ⟨369, true, (34643/125000)⟩⟩, ⟨.polynomial 65, [93, 49, 27, 85, 33, 71, 65], ⟨79, true, (809/8000)⟩⟩, ⟨.polynomial 68, [35, 16, 82], ⟨35, true, (639527/1000000)⟩⟩, ⟨.polynomial 17, [92, 13, 11], ⟨15, true, (423449/1000000)⟩⟩, ⟨.polynomial 58, [14, 50, 34], ⟨16, true, (384107/1000000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (384107/1000000)⟩, ⟨15, true, (423449/1000000)⟩, ⟨35, true, (639527/1000000)⟩, ⟨79, true, (809/8000)⟩, ⟨369, true, (34643/125000)⟩, ⟨346, true, (82189/500000)⟩, ⟨367, true, (26701/125000)⟩, ⟨236, true, (325471/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [51, 3, 53], ⟨69, true, (360849/1000000)⟩⟩, ⟨.polynomial 18, [8, 91, 86], ⟨235, true, (511471/1000000)⟩⟩, ⟨.polynomial 48, [20, 16, 15], ⟨125, true, (475991/1000000)⟩⟩, ⟨.polynomial 49, [21, 92, 45], ⟨259, true, (220427/500000)⟩⟩, ⟨.polynomial 50, [18, 56, 39], ⟨126, true, (16547/40000)⟩⟩, ⟨.polynomial 20, [90, 11, 81], ⟨357, true, (49951/125000)⟩⟩, ⟨.polynomial 21, [91, 10, 22], ⟨359, true, (62239/125000)⟩⟩, ⟨.polynomial 22, [88, 16, 24], ⟨145, true, (206377/500000)⟩⟩]
def state59 : List Endpoint := [⟨145, true, (206377/500000)⟩, ⟨359, true, (62239/125000)⟩, ⟨357, true, (49951/125000)⟩, ⟨126, true, (16547/40000)⟩, ⟨259, true, (220427/500000)⟩, ⟨125, true, (475991/1000000)⟩, ⟨235, true, (511471/1000000)⟩, ⟨69, true, (360849/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨145, true, (206377/500000)⟩, ⟨359, true, (62239/125000)⟩, ⟨357, true, (49951/125000)⟩, ⟨126, true, (16547/40000)⟩, ⟨259, true, (220427/500000)⟩, ⟨125, true, (475991/1000000)⟩, ⟨235, true, (511471/1000000)⟩, ⟨69, true, (360849/1000000)⟩, ⟨16, true, (384107/1000000)⟩, ⟨15, true, (423449/1000000)⟩, ⟨35, true, (639527/1000000)⟩, ⟨369, true, (34643/125000)⟩, ⟨346, true, (82189/500000)⟩, ⟨367, true, (26701/125000)⟩, ⟨236, true, (325471/1000000)⟩, ⟨47, true, (270423/1000000)⟩, ⟨146, true, (158199/1000000)⟩, ⟨246, true, (259167/1000000)⟩, ⟨46, true, (136679/500000)⟩, ⟨157, true, (177959/1000000)⟩, ⟨17, true, (15249/100000)⟩, ⟨569, true, (15971/125000)⟩, ⟨257, true, (779/5000)⟩, ⟨148, true, (35211/125000)⟩, ⟨358, true, (174803/1000000)⟩, ⟨37, true, (56353/200000)⟩, ⟨123, true, (348317/1000000)⟩, ⟨135, true, (177781/250000)⟩, ⟨167, true, (55637/500000)⟩, ⟨136, true, (213061/500000)⟩, ⟨26, true, (74267/500000)⟩, ⟨169, true, (62999/500000)⟩, ⟨357, false, (524201/1000000)⟩, ⟨27, true, (105647/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 29, 31, 32, 42, 43, 44, 45, 48, 52, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 23, [51, 48, 21], ⟨459, true, (39221/125000)⟩⟩, ⟨.polynomial 24, [7, 33], ⟨237, true, (49877/200000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (423449/1000000)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (293623/500000)⟩⟩, ⟨.polynomial 27, [31], ⟨345, false, (72219/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [48, 54, 25, 20, 12, 53, 36], ⟨679, true, (139463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 25, 26, 70, 36, 66, 9], ⟨267, true, (80119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 26, 27, 71, 73, 65, 64], ⟨347, true, (272029/1000000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (272029/1000000)⟩, ⟨267, true, (80119/500000)⟩, ⟨679, true, (139463/1000000)⟩, ⟨345, false, (72219/250000)⟩, ⟨134, false, (293623/500000)⟩, ⟨13, true, (423449/1000000)⟩, ⟨237, true, (49877/200000)⟩, ⟨459, true, (39221/125000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [49, 63, 68, 22, 76, 18], ⟨56, true, (56943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 64, 69, 23, 42, 34, 73], ⟨67, true, (24083/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [51, 65, 70, 24, 36, 48], ⟨136, false, (542783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [52, 66, 71, 25, 16, 38], ⟨156, true, (10099/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [53, 67, 72, 26, 16, 13], ⟨569, true, (6389/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [53, 65, 72, 11, 30, 25, 61], ⟨467, true, (125333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 63, 68, 6, 84, 83, 81], ⟨27, true, (6603/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 64, 69, 7, 73, 53], ⟨357, false, (524167/1000000)⟩⟩]
def state61 : List Endpoint := [⟨357, false, (524167/1000000)⟩, ⟨27, true, (6603/62500)⟩, ⟨467, true, (125333/1000000)⟩, ⟨569, true, (6389/50000)⟩, ⟨156, true, (10099/62500)⟩, ⟨136, false, (542783/1000000)⟩, ⟨67, true, (24083/200000)⟩, ⟨56, true, (56943/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 65, 70, 8, 11, 52], ⟨457, false, (20657/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 66, 71, 9, 44, 17], ⟨157, true, (2781/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 67, 72, 10, 19, 17, 65], ⟨579, true, (96043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [57, 7, 48, 74, 75, 69, 42], ⟨468, true, (57319/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [4, 66, 33, 75, 73, 67, 65], ⟨169, true, (63/500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 49, 34, 75, 18, 29], ⟨17, true, (76311/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 50, 35, 76, 48, 25], ⟨127, true, (28457/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [59, 11, 39, 74, 89, 33, 20], ⟨36, true, (432767/1000000)⟩⟩]
def state62 : List Endpoint := [⟨36, true, (432767/1000000)⟩, ⟨127, true, (28457/200000)⟩, ⟨17, true, (76311/500000)⟩, ⟨169, true, (63/500)⟩, ⟨468, true, (57319/500000)⟩, ⟨579, true, (96043/500000)⟩, ⟨157, true, (2781/15625)⟩, ⟨457, false, (20657/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [7, 70, 10, 75, 93, 92, 9], ⟨26, true, (2321/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [60, 12, 73, 76, 74, 7, 70], ⟨167, true, (111281/1000000)⟩⟩, ⟨.polynomial 28, [72, 0], ⟨135, true, (711131/1000000)⟩⟩, ⟨.polynomial 66, [3, 18, 82], ⟨35, true, (639653/1000000)⟩⟩, ⟨.polynomial 69, [46, 19, 79], ⟨45, true, (120061/250000)⟩⟩, ⟨.polynomial 29, [44, 7, 78], ⟨14, true, (103209/200000)⟩⟩, ⟨.polynomial 30, [8, 20, 4], ⟨16, true, (192159/500000)⟩⟩, ⟨.polynomial 51, [53, 8, 13], ⟨125, true, (476069/1000000)⟩⟩]
def state63 : List Endpoint := [⟨125, true, (476069/1000000)⟩, ⟨16, true, (192159/500000)⟩, ⟨14, true, (103209/200000)⟩, ⟨45, true, (120061/250000)⟩, ⟨35, true, (639653/1000000)⟩, ⟨135, true, (711131/1000000)⟩, ⟨167, true, (111281/1000000)⟩, ⟨26, true, (2321/15625)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨125, true, (476069/1000000)⟩, ⟨16, true, (192159/500000)⟩, ⟨14, true, (103209/200000)⟩, ⟨45, true, (120061/250000)⟩, ⟨35, true, (639653/1000000)⟩, ⟨135, true, (711131/1000000)⟩, ⟨167, true, (111281/1000000)⟩, ⟨26, true, (2321/15625)⟩, ⟨36, true, (432767/1000000)⟩, ⟨127, true, (28457/200000)⟩, ⟨169, true, (63/500)⟩, ⟨468, true, (57319/500000)⟩, ⟨579, true, (96043/500000)⟩, ⟨357, false, (524167/1000000)⟩, ⟨27, true, (6603/62500)⟩, ⟨467, true, (125333/1000000)⟩, ⟨569, true, (6389/50000)⟩, ⟨156, true, (10099/62500)⟩, ⟨136, false, (542783/1000000)⟩, ⟨67, true, (24083/200000)⟩, ⟨267, true, (80119/500000)⟩, ⟨679, true, (139463/1000000)⟩, ⟨134, false, (293623/500000)⟩, ⟨13, true, (423449/1000000)⟩, ⟨357, true, (49951/125000)⟩, ⟨235, true, (511471/1000000)⟩, ⟨369, true, (34643/125000)⟩, ⟨146, true, (158199/1000000)⟩, ⟨257, true, (779/5000)⟩, ⟨358, true, (174803/1000000)⟩, ⟨158, false, (386733807857/500000000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (29125777743/250000000000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 34, 38, 43, 48, 54, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 31, [28, 55, 12], ⟨259, true, (220443/500000)⟩⟩, ⟨.polynomial 32, [10, 21, 7], ⟨126, true, (103451/250000)⟩⟩, ⟨.polynomial 34, [53, 28, 18], ⟨359, true, (124481/250000)⟩⟩, ⟨.polynomial 53, [50, 30, 20], ⟨145, true, (412783/1000000)⟩⟩, ⟨.polynomial 35, [51, 19, 46], ⟨457, true, (311333/1000000)⟩⟩, ⟨.polynomial 36, [71, 10, 28, 30, 45], ⟨123, true, (348619/1000000)⟩⟩, ⟨.polynomial 54, [10, 56, 29, 30, 40], ⟨37, true, (70503/250000)⟩⟩, ⟨.polynomial 55, [30, 36, 68, 12, 47], ⟨138, true, (38687/200000)⟩⟩]
def state64 : List Endpoint := [⟨138, true, (38687/200000)⟩, ⟨37, true, (70503/250000)⟩, ⟨123, true, (348619/1000000)⟩, ⟨457, true, (311333/1000000)⟩, ⟨145, true, (412783/1000000)⟩, ⟨359, true, (124481/250000)⟩, ⟨126, true, (103451/250000)⟩, ⟨259, true, (220443/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 38, [62, 0, 60, 13, 30], ⟨358, true, (174887/1000000)⟩⟩, ⟨.polynomial 1, [73, 60, 13, 65, 46], ⟨56, true, (113903/1000000)⟩⟩, ⟨.polynomial 64, [74, 34, 70, 35, 50], ⟨257, true, (155811/1000000)⟩⟩, ⟨.polynomial 3, [11, 62, 67, 16, 48], ⟨156, true, (32319/200000)⟩⟩, ⟨.polynomial 39, [68, 9, 11, 63, 49], ⟨569, true, (63893/500000)⟩⟩, ⟨.polynomial 57, [36, 19, 14, 63, 31], ⟨17, true, (152663/1000000)⟩⟩, ⟨.polynomial 67, [8, 20, 12, 64, 32], ⟨127, true, (71187/500000)⟩⟩, ⟨.polynomial 6, [20, 60, 65, 11, 37], ⟨157, true, (17799/100000)⟩⟩]
def state65 : List Endpoint := [⟨157, true, (17799/100000)⟩, ⟨127, true, (71187/500000)⟩, ⟨17, true, (152663/1000000)⟩, ⟨569, true, (63893/500000)⟩, ⟨156, true, (32319/200000)⟩, ⟨257, true, (155811/1000000)⟩, ⟨56, true, (113903/1000000)⟩, ⟨358, true, (174887/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 41, [69, 59, 65, 12, 50], ⟨149, true, (48757/250000)⟩⟩, ⟨.polynomial 42, [19, 68, 44, 21, 18, 71, 51], ⟨46, true, (54709/200000)⟩⟩, ⟨.polynomial 43, [75, 69, 45, 43, 16, 72, 52], ⟨246, true, (259251/1000000)⟩⟩, ⟨.polynomial 11, [29, 73, 63, 24, 2, 70, 52], ⟨146, true, (158203/1000000)⟩⟩, ⟨.polynomial 44, [23, 70, 15, 43, 80, 73, 54], ⟨47, true, (135327/500000)⟩⟩, ⟨.polynomial 12, [46, 1, 72, 78, 77, 74, 53], ⟨236, true, (325487/1000000)⟩⟩, ⟨.polynomial 13, [73, 67, 64, 75, 46, 2, 54], ⟨367, true, (106809/500000)⟩⟩, ⟨.polynomial 61, [28, 34, 15, 70, 14, 3, 53], ⟨346, true, (41107/250000)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (41107/250000)⟩, ⟨367, true, (106809/500000)⟩, ⟨236, true, (325487/1000000)⟩, ⟨47, true, (135327/500000)⟩, ⟨146, true, (158203/1000000)⟩, ⟨246, true, (259251/1000000)⟩, ⟨46, true, (54709/200000)⟩, ⟨149, true, (48757/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 46, [78, 34, 29, 68, 77, 11, 56], ⟨369, true, (138581/500000)⟩⟩, ⟨.polynomial 65, [88, 46, 26, 80, 32, 66, 60], ⟨79, true, (20237/200000)⟩⟩, ⟨.polynomial 68, [34, 16, 77], ⟨35, true, (63967/100000)⟩⟩, ⟨.polynomial 17, [87, 13, 11], ⟨15, true, (423653/1000000)⟩⟩, ⟨.polynomial 58, [14, 47, 34], ⟨16, true, (384359/1000000)⟩⟩, ⟨.polynomial 63, [48, 3, 50], ⟨69, true, (361063/1000000)⟩⟩, ⟨.polynomial 18, [8, 86, 81], ⟨235, true, (511487/1000000)⟩⟩, ⟨.polynomial 48, [20, 16, 15], ⟨125, true, (19047/40000)⟩⟩]
def state67 : List Endpoint := [⟨125, true, (19047/40000)⟩, ⟨235, true, (511487/1000000)⟩, ⟨69, true, (361063/1000000)⟩, ⟨16, true, (384359/1000000)⟩, ⟨15, true, (423653/1000000)⟩, ⟨35, true, (63967/100000)⟩, ⟨79, true, (20237/200000)⟩, ⟨369, true, (138581/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨125, true, (19047/40000)⟩, ⟨235, true, (511487/1000000)⟩, ⟨69, true, (361063/1000000)⟩, ⟨16, true, (384359/1000000)⟩, ⟨15, true, (423653/1000000)⟩, ⟨35, true, (63967/100000)⟩, ⟨369, true, (138581/500000)⟩, ⟨346, true, (41107/250000)⟩, ⟨367, true, (106809/500000)⟩, ⟨236, true, (325487/1000000)⟩, ⟨47, true, (135327/500000)⟩, ⟨146, true, (158203/1000000)⟩, ⟨246, true, (259251/1000000)⟩, ⟨46, true, (54709/200000)⟩, ⟨157, true, (17799/100000)⟩, ⟨127, true, (71187/500000)⟩, ⟨17, true, (152663/1000000)⟩, ⟨569, true, (63893/500000)⟩, ⟨156, true, (32319/200000)⟩, ⟨257, true, (155811/1000000)⟩, ⟨37, true, (70503/250000)⟩, ⟨123, true, (348619/1000000)⟩, ⟨135, true, (711131/1000000)⟩, ⟨167, true, (111281/1000000)⟩, ⟨26, true, (2321/15625)⟩, ⟨169, true, (63/500)⟩, ⟨579, true, (96043/500000)⟩, ⟨357, false, (524167/1000000)⟩, ⟨27, true, (6603/62500)⟩, ⟨267, true, (80119/500000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨239, false, (341623/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨14, false, (364087/500000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨24, true, (5402144289/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 25, 26, 37, 38, 39, 42, 44, 45, 46, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 49, [19, 54, 26], ⟨259, true, (440897/1000000)⟩⟩, ⟨.polynomial 50, [16, 30, 24], ⟨126, true, (413893/1000000)⟩⟩, ⟨.polynomial 20, [52, 10, 43], ⟨357, true, (199809/500000)⟩⟩, ⟨.polynomial 21, [53, 9, 20], ⟨359, true, (124487/250000)⟩⟩, ⟨.polynomial 22, [50, 15, 22], ⟨145, true, (206399/500000)⟩⟩, ⟨.polynomial 23, [51, 48, 22], ⟨459, true, (156893/500000)⟩⟩, ⟨.polynomial 24, [7, 33], ⟨237, true, (24941/100000)⟩⟩, ⟨.polynomial 25, [11], ⟨13, true, (423653/1000000)⟩⟩]
def state68 : List Endpoint := [⟨13, true, (423653/1000000)⟩, ⟨237, true, (24941/100000)⟩, ⟨459, true, (156893/500000)⟩, ⟨145, true, (206399/500000)⟩, ⟨359, true, (124487/250000)⟩, ⟨357, true, (199809/500000)⟩, ⟨126, true, (413893/1000000)⟩, ⟨259, true, (440897/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 26, [3], ⟨134, false, (293601/500000)⟩⟩, ⟨.polynomial 27, [31], ⟨345, false, (288869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,9, false⟩, [48, 54, 26, 20, 12, 53, 35], ⟨679, true, (139501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 25, 27, 70, 35, 66, 9], ⟨267, true, (80139/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 26, 28, 71, 72, 65, 64], ⟨347, true, (68009/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [49, 63, 68, 22, 75, 18], ⟨56, true, (56953/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 64, 69, 23, 42, 34, 73], ⟨67, true, (1882/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [51, 65, 70, 24, 36, 48], ⟨136, false, (271371/500000)⟩⟩]
def state69 : List Endpoint := [⟨136, false, (271371/500000)⟩, ⟨67, true, (1882/15625)⟩, ⟨56, true, (56953/500000)⟩, ⟨347, true, (68009/250000)⟩, ⟨267, true, (80139/500000)⟩, ⟨679, true, (139501/1000000)⟩, ⟨345, false, (288869/1000000)⟩, ⟨134, false, (293601/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [52, 66, 71, 25, 16, 38], ⟨156, true, (16161/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [53, 67, 72, 26, 16, 13], ⟨569, true, (12779/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [53, 65, 72, 11, 30, 25, 61], ⟨467, true, (125351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 63, 68, 6, 83, 82, 80], ⟨27, true, (105649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 64, 69, 7, 73, 53], ⟨357, false, (262073/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 65, 70, 8, 11, 52], ⟨457, false, (41313/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 66, 71, 9, 44, 17], ⟨157, true, (35601/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 67, 72, 10, 19, 17, 65], ⟨579, true, (96051/500000)⟩⟩]
def state70 : List Endpoint := [⟨579, true, (96051/500000)⟩, ⟨157, true, (35601/200000)⟩, ⟨457, false, (41313/100000)⟩, ⟨357, false, (262073/500000)⟩, ⟨27, true, (105649/1000000)⟩, ⟨467, true, (125351/1000000)⟩, ⟨569, true, (12779/100000)⟩, ⟨156, true, (16161/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 65, 32, 74, 72, 66, 64], ⟨169, true, (63001/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [9, 48, 33, 74, 17, 28], ⟨17, true, (38181/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 49, 34, 75, 47, 24], ⟨127, true, (89/625)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [5, 68, 8, 73, 90, 89, 7], ⟨26, true, (148549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [58, 10, 71, 74, 72, 5, 68], ⟨167, true, (55643/500000)⟩⟩, ⟨.polynomial 28, [70, 0], ⟨135, true, (22223/31250)⟩⟩, ⟨.polynomial 69, [43, 16, 76], ⟨45, true, (480451/1000000)⟩⟩, ⟨.polynomial 30, [5, 16, 2], ⟨16, true, (192229/500000)⟩⟩]
def state71 : List Endpoint := [⟨16, true, (192229/500000)⟩, ⟨45, true, (480451/1000000)⟩, ⟨135, true, (22223/31250)⟩, ⟨167, true, (55643/500000)⟩, ⟨26, true, (148549/1000000)⟩, ⟨127, true, (89/625)⟩, ⟨17, true, (38181/250000)⟩, ⟨169, true, (63001/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨16, true, (192229/500000)⟩, ⟨45, true, (480451/1000000)⟩, ⟨135, true, (22223/31250)⟩, ⟨167, true, (55643/500000)⟩, ⟨26, true, (148549/1000000)⟩, ⟨127, true, (89/625)⟩, ⟨169, true, (63001/500000)⟩, ⟨579, true, (96051/500000)⟩, ⟨157, true, (35601/200000)⟩, ⟨569, true, (12779/100000)⟩, ⟨156, true, (16161/100000)⟩, ⟨136, false, (271371/500000)⟩, ⟨67, true, (1882/15625)⟩, ⟨267, true, (80139/500000)⟩, ⟨679, true, (139501/1000000)⟩, ⟨345, false, (288869/1000000)⟩, ⟨134, false, (293601/500000)⟩, ⟨13, true, (423653/1000000)⟩, ⟨357, true, (199809/500000)⟩, ⟨235, true, (511487/1000000)⟩, ⟨369, true, (138581/500000)⟩, ⟨146, true, (158203/1000000)⟩, ⟨257, true, (155811/1000000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨145, false, (268849127689/500000000000)⟩, ⟨359, false, (341623/500000)⟩, ⟨135, false, (405481/500000)⟩, ⟨126, false, (154484914467/250000000000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨35, false, (405481/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (549505190743/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (98584327623/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 7, 8, 9, 14, 15, 16, 17, 20, 21, 22, 23, 24, 29, 33, 38, 43, 51, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 51, [22, 5, 8], ⟨125, true, (59527/125000)⟩⟩, ⟨.polynomial 31, [23, 45, 8], ⟨259, true, (440913/1000000)⟩⟩, ⟨.polynomial 32, [7, 15, 5], ⟨126, true, (103491/250000)⟩⟩, ⟨.polynomial 34, [43, 23, 12], ⟨359, true, (15561/31250)⟩⟩, ⟨.polynomial 53, [41, 25, 14], ⟨145, true, (412813/1000000)⟩⟩, ⟨.polynomial 36, [58, 7, 22, 24, 35], ⟨123, true, (87189/250000)⟩⟩, ⟨.polynomial 70, [56, 42, 7, 47, 21], ⟨48, true, (16139/62500)⟩⟩, ⟨.polynomial 56, [49, 43, 48, 2, 22], ⟨148, true, (281739/1000000)⟩⟩]
def state72 : List Endpoint := [⟨148, true, (281739/1000000)⟩, ⟨48, true, (16139/62500)⟩, ⟨123, true, (87189/250000)⟩, ⟨145, true, (412813/1000000)⟩, ⟨359, true, (15561/31250)⟩, ⟨126, true, (103491/250000)⟩, ⟨259, true, (440913/1000000)⟩, ⟨125, true, (59527/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 64, [60, 26, 57, 27, 38], ⟨257, true, (31163/200000)⟩⟩, ⟨.polynomial 3, [8, 49, 54, 11, 37], ⟨156, true, (10101/62500)⟩⟩, ⟨.polynomial 39, [55, 6, 8, 50, 38], ⟨569, true, (127793/1000000)⟩⟩, ⟨.polynomial 57, [28, 14, 11, 50, 22], ⟨17, true, (30549/200000)⟩⟩, ⟨.polynomial 67, [6, 15, 9, 51, 23], ⟨127, true, (142443/1000000)⟩⟩, ⟨.polynomial 6, [15, 48, 52, 8, 29], ⟨157, true, (178009/1000000)⟩⟩, ⟨.polynomial 41, [56, 47, 52, 9, 40], ⟨149, true, (97519/500000)⟩⟩, ⟨.polynomial 11, [21, 58, 49, 17, 0, 55, 40], ⟨146, true, (31641/200000)⟩⟩]
def state73 : List Endpoint := [⟨146, true, (31641/200000)⟩, ⟨149, true, (97519/500000)⟩, ⟨157, true, (178009/1000000)⟩, ⟨127, true, (142443/1000000)⟩, ⟨17, true, (30549/200000)⟩, ⟨569, true, (127793/1000000)⟩, ⟨156, true, (10101/62500)⟩, ⟨257, true, (31163/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 12, [35, 0, 56, 62, 61, 58, 40], ⟨236, true, (162747/500000)⟩⟩, ⟨.polynomial 13, [57, 52, 49, 59, 35, 1, 41], ⟨367, true, (106811/500000)⟩⟩, ⟨.polynomial 46, [61, 24, 20, 52, 60, 7, 42], ⟨369, true, (277169/1000000)⟩⟩, ⟨.polynomial 65, [70, 33, 19, 63, 23, 50, 46], ⟨79, true, (25303/250000)⟩⟩, ⟨.polynomial 17, [69, 8, 6], ⟨15, true, (211877/500000)⟩⟩, ⟨.polynomial 71, [70, 1, 28], ⟨59, true, (193157/500000)⟩⟩, ⟨.polynomial 58, [10, 34, 25], ⟨16, true, (384479/1000000)⟩⟩, ⟨.polynomial 18, [6, 68, 63], ⟨235, true, (255747/500000)⟩⟩]
def state74 : List Endpoint := [⟨235, true, (255747/500000)⟩, ⟨16, true, (384479/1000000)⟩, ⟨59, true, (193157/500000)⟩, ⟨15, true, (211877/500000)⟩, ⟨79, true, (25303/250000)⟩, ⟨369, true, (277169/1000000)⟩, ⟨367, true, (106811/500000)⟩, ⟨236, true, (162747/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨235, true, (255747/500000)⟩, ⟨16, true, (384479/1000000)⟩, ⟨59, true, (193157/500000)⟩, ⟨15, true, (211877/500000)⟩, ⟨369, true, (277169/1000000)⟩, ⟨367, true, (106811/500000)⟩, ⟨236, true, (162747/500000)⟩, ⟨146, true, (31641/200000)⟩, ⟨157, true, (178009/1000000)⟩, ⟨127, true, (142443/1000000)⟩, ⟨17, true, (30549/200000)⟩, ⟨569, true, (127793/1000000)⟩, ⟨156, true, (10101/62500)⟩, ⟨257, true, (31163/200000)⟩, ⟨148, true, (281739/1000000)⟩, ⟨48, true, (16139/62500)⟩, ⟨135, true, (22223/31250)⟩, ⟨579, true, (96051/500000)⟩, ⟨459, false, (216157675821/500000000000)⟩, ⟨135, false, (405481/500000)⟩, ⟨235, false, (341623/500000)⟩, ⟨15, false, (147630360847/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (231150872311/500000000000)⟩, ⟨345, true, (94519/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (40203067603/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 26, 31, 47, 50, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 48, [13, 9, 8], ⟨125, true, (476267/1000000)⟩⟩, ⟨.polynomial 49, [14, 35, 18], ⟨259, true, (440917/1000000)⟩⟩, ⟨.polynomial 20, [32, 7, 25], ⟨357, true, (199811/500000)⟩⟩, ⟨.polynomial 21, [33, 7, 14], ⟨359, true, (248981/500000)⟩⟩, ⟨.polynomial 22, [31, 11, 16], ⟨145, true, (412821/1000000)⟩⟩, ⟨.polynomial 25, [8], ⟨13, true, (211877/500000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (587179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [28, 15, 17, 45, 46, 40, 39], ⟨347, true, (272041/1000000)⟩⟩]
def state75 : List Endpoint := [⟨347, true, (272041/1000000)⟩, ⟨134, false, (587179/1000000)⟩, ⟨13, true, (211877/500000)⟩, ⟨145, true, (412821/1000000)⟩, ⟨359, true, (248981/500000)⟩, ⟨357, true, (199811/500000)⟩, ⟨259, true, (440917/1000000)⟩, ⟨125, true, (476267/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [28, 38, 43, 14, 7, 24], ⟨156, true, (161623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, false⟩, [29, 39, 44, 15, 7, 5], ⟨569, true, (25559/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [3, 36, 39, 2, 43, 29], ⟨357, false, (262067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [4, 37, 40, 3, 27, 6], ⟨157, true, (178017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [1, 35, 17, 42, 40, 36, 34], ⟨169, true, (126003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [31, 3, 38, 40, 39, 1, 35], ⟨167, true, (13911/125000)⟩⟩]
def state76 : List Endpoint := [⟨167, true, (13911/125000)⟩, ⟨169, true, (126003/1000000)⟩, ⟨157, true, (178017/1000000)⟩, ⟨357, false, (262067/500000)⟩, ⟨569, true, (25559/200000)⟩, ⟨156, true, (161623/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-211877/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-16139/62500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-193157/500000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-255747/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((587179/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-248981/500000),[])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-22223/31250),[])]
def factor12 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-281739/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-25559/200000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-126003/1000000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-384479/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-161623/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-13911/125000),[])]
def factor19 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-31641/200000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-199811/500000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (211877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((211877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (16139/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((16139/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (193157/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((193157/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (255747/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((255747/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (587179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((587179/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (248981/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((248981/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (22223/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((22223/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (281739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((281739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (25559/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((25559/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (126003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((126003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (384479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((384479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (161623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((161623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (13911/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((13911/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (31641/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((31641/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (199811/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((199811/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((143763/1000000),(301009/1000000)), ((65321/500000),(266521/1000000)), ((681147/1000000),(193649/250000)), ((435433/1000000),(278177/500000)), ((681147/1000000),(193649/250000)), ((698941/1000000),(855627/1000000)), ((600123/1000000),(684863/1000000)), ((69707/100000),(776437/1000000)), ((44687/200000),(369569/1000000)), ((509053/1000000),(669917/1000000)), ((462811/500000),1), ((143763/1000000),(66171/250000)), ((65321/500000),(280053/1000000)), ((434263/500000),1)]

def box0 : Box := [((68057/500000),(17069/50000)), ((63891/500000),(350953/1000000)), ((639383/1000000),(405481/500000)), ((213233/500000),(6277/10000)), ((639383/1000000),(405481/500000)), ((329323/500000),(107989/125000)), ((548727/1000000),(11253/15625)), ((129651/200000),(830691/1000000)), ((220581/1000000),(107609/250000)), ((484377/1000000),(707427/1000000)), ((429147/500000),1), ((2127/15625),(92369/250000)), ((63891/500000),(363781/1000000)), ((786019/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(68057/500000)⟩, ⟨1,1,true,(63891/500000)⟩, ⟨2,0,false,(17069/50000)⟩, ⟨2,5,true,(329323/500000)⟩, ⟨3,11,false,(92369/250000)⟩, ⟨4,12,false,(363781/1000000)⟩, ⟨5,12,true,(63891/500000)⟩, ⟨6,11,true,(2127/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((68057/500000),(17069/50000)), ((63891/500000),(74867/250000)), ((639383/1000000),(202703/250000)), ((213233/500000),(71313/125000)), ((659477/1000000),(405481/500000)), ((329323/500000),(13498/15625)), ((548727/1000000),(11253/15625)), ((129651/200000),(830691/1000000)), ((220581/1000000),(107609/250000)), ((484377/1000000),(707427/1000000)), ((865749/1000000),1), ((2127/15625),(82039/250000)), ((63891/500000),(313/1000)), ((786019/1000000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(74867/250000)⟩, ⟨8,2,false,(202703/250000)⟩, ⟨8,10,true,(865749/1000000)⟩, ⟨9,3,false,(71313/125000)⟩, ⟨10,12,false,(313/1000)⟩, ⟨11,4,true,(659477/1000000)⟩, ⟨12,11,false,(82039/250000)⟩, ⟨13,5,false,(13498/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((68057/500000),(10313/31250)), ((63891/500000),(74867/250000)), ((639383/1000000),(202703/250000)), ((213233/500000),(71313/125000)), ((659477/1000000),(405481/500000)), ((66997/100000),(13498/15625)), ((548727/1000000),(11253/15625)), ((130561/200000),(392733/500000)), ((220581/1000000),(107609/250000)), ((484377/1000000),(685333/1000000)), ((865749/1000000),1), ((2127/15625),(82039/250000)), ((63891/500000),(313/1000)), ((829087/1000000),1)]
def cutGroup2 : List Cut := [⟨13,13,true,(827111/1000000)⟩, ⟨14,7,false,(812941/1000000)⟩, ⟨15,13,true,(829087/1000000)⟩, ⟨16,0,false,(10313/31250)⟩, ⟨16,5,true,(66997/100000)⟩, ⟨17,7,false,(392733/500000)⟩, ⟨18,9,false,(685333/1000000)⟩, ⟨19,7,true,(130561/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((68057/500000),(10313/31250)), ((63891/500000),(74867/250000)), ((659477/1000000),(202703/250000)), ((213233/500000),(71313/125000)), ((659477/1000000),(405481/500000)), ((66997/100000),(13498/15625)), ((4543/8000),(71793/100000)), ((132659/200000),(392733/500000)), ((110391/500000),(5099/12500)), ((485983/1000000),(685333/1000000)), ((865749/1000000),1), ((2127/15625),(82039/250000)), ((63891/500000),(313/1000)), ((829087/1000000),1)]
def cutGroup3 : List Cut := [⟨20,6,true,(4543/8000)⟩, ⟨21,8,true,(110391/500000)⟩, ⟨22,6,false,(71793/100000)⟩, ⟨23,7,true,(132659/200000)⟩, ⟨24,8,false,(411293/1000000)⟩, ⟨25,8,false,(5099/12500)⟩, ⟨25,9,true,(485983/1000000)⟩, ⟨26,2,true,(659477/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((68079/500000),(10313/31250)), ((63891/500000),(74867/250000)), ((659477/1000000),(157177/200000)), ((213233/500000),(71313/125000)), ((659477/1000000),(157177/200000)), ((66997/100000),(171737/200000)), ((4543/8000),(71793/100000)), ((132659/200000),(392733/500000)), ((110391/500000),(5099/12500)), ((485983/1000000),(685333/1000000)), ((865749/1000000),1), ((68079/500000),(59479/200000)), ((64357/500000),(313/1000)), ((829087/1000000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(202703/250000)⟩, ⟨27,0,true,(68079/500000)⟩, ⟨28,11,true,(68079/500000)⟩, ⟨29,2,false,(157177/200000)⟩, ⟨29,11,false,(59479/200000)⟩, ⟨30,4,false,(157177/200000)⟩, ⟨31,5,false,(171737/200000)⟩, ⟨32,12,true,(64357/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((28303/200000),(319479/1000000)), ((32419/250000),(74867/250000)), ((659477/1000000),(157177/200000)), ((85391/200000),(71313/125000)), ((659477/1000000),(157177/200000)), ((680721/1000000),(171737/200000)), ((4543/8000),(71793/100000)), ((132659/200000),(392733/500000)), ((110391/500000),(5099/12500)), ((485983/1000000),(685333/1000000)), ((865749/1000000),1), ((141723/1000000),(59479/200000)), ((32419/250000),(313/1000)), ((829087/1000000),1)]
def cutGroup5 : List Cut := [⟨33,1,true,(64357/500000)⟩, ⟨34,3,true,(85391/200000)⟩, ⟨0,0,true,(28303/200000)⟩, ⟨1,1,true,(32419/250000)⟩, ⟨2,0,false,(319479/1000000)⟩, ⟨2,5,true,(680721/1000000)⟩, ⟨5,12,true,(32419/250000)⟩, ⟨6,11,true,(141723/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((28303/200000),(319479/1000000)), ((32419/250000),(274391/1000000)), ((659477/1000000),(783107/1000000)), ((85391/200000),(70159/125000)), ((677379/1000000),(157177/200000)), ((680721/1000000),(858277/1000000)), ((4543/8000),(71793/100000)), ((132659/200000),(392733/500000)), ((110391/500000),(5099/12500)), ((485983/1000000),(685333/1000000)), ((453541/500000),1), ((141723/1000000),(59479/200000)), ((32419/250000),(287923/1000000)), ((851741/1000000),1)]
def cutGroup6 : List Cut := [⟨7,1,false,(274391/1000000)⟩, ⟨8,2,false,(783107/1000000)⟩, ⟨8,10,true,(453541/500000)⟩, ⟨9,3,false,(70159/125000)⟩, ⟨10,12,false,(287923/1000000)⟩, ⟨11,4,true,(677379/1000000)⟩, ⟨13,5,false,(858277/1000000)⟩, ⟨13,13,true,(851741/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((28303/200000),(319479/1000000)), ((32419/250000),(274391/1000000)), ((659477/1000000),(783107/1000000)), ((85391/200000),(70159/125000)), ((677379/1000000),(157177/200000)), ((680721/1000000),(858277/1000000)), ((146491/250000),(17307/25000)), ((684003/1000000),(97761/125000)), ((55669/250000),(192233/500000)), ((485983/1000000),(135967/200000)), ((453541/500000),1), ((141723/1000000),(59479/200000)), ((32419/250000),(287923/1000000)), ((851741/1000000),1)]
def cutGroup7 : List Cut := [⟨17,7,false,(97761/125000)⟩, ⟨18,9,false,(135967/200000)⟩, ⟨20,6,true,(146491/250000)⟩, ⟨21,8,true,(55669/250000)⟩, ⟨22,6,false,(17307/25000)⟩, ⟨23,7,true,(684003/1000000)⟩, ⟨24,8,false,(192687/500000)⟩, ⟨25,8,false,(192233/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5693/40000),(319479/1000000)), ((32419/250000),(274391/1000000)), ((677379/1000000),(155603/200000)), ((107647/250000),(70159/125000)), ((677379/1000000),(783107/1000000)), ((680721/1000000),(858277/1000000)), ((146491/250000),(17307/25000)), ((684003/1000000),(97761/125000)), ((55669/250000),(192233/500000)), ((503099/1000000),(135967/200000)), ((453541/500000),1), ((5693/40000),(273009/1000000)), ((32419/250000),(287923/1000000)), ((851741/1000000),1)]
def cutGroup8 : List Cut := [⟨25,9,true,(503099/1000000)⟩, ⟨26,2,true,(677379/1000000)⟩, ⟨26,4,false,(783107/1000000)⟩, ⟨27,0,true,(5693/40000)⟩, ⟨28,11,true,(5693/40000)⟩, ⟨29,2,false,(155603/200000)⟩, ⟨29,3,true,(107647/250000)⟩, ⟨29,11,false,(273009/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((143561/1000000),(311897/1000000)), ((26087/200000),(274391/1000000)), ((677379/1000000),(155603/200000)), ((107647/250000),(70159/125000)), ((677379/1000000),(155603/200000)), ((688221/1000000),(856557/1000000)), ((146491/250000),(17307/25000)), ((684003/1000000),(97761/125000)), ((55669/250000),(192233/500000)), ((503099/1000000),(135967/200000)), ((453541/500000),1), ((5693/40000),(273009/1000000)), ((130209/1000000),(287923/1000000)), ((851741/1000000),1)]
def cutGroup9 : List Cut := [⟨30,4,false,(155603/200000)⟩, ⟨31,5,false,(856557/1000000)⟩, ⟨32,12,true,(130209/1000000)⟩, ⟨33,1,true,(130209/1000000)⟩, ⟨0,0,true,(143561/1000000)⟩, ⟨1,1,true,(26087/200000)⟩, ⟨2,0,false,(311897/1000000)⟩, ⟨2,5,true,(688221/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((143561/1000000),(311897/1000000)), ((26087/200000),(266521/1000000)), ((677379/1000000),(194333/250000)), ((215937/500000),(139559/250000)), ((677379/1000000),(155603/200000)), ((688221/1000000),(856557/1000000)), ((146491/250000),(17307/25000)), ((684003/1000000),(97761/125000)), ((55669/250000),(192233/500000)), ((503099/1000000),(135967/200000)), ((462811/500000),1), ((143611/1000000),(273009/1000000)), ((26087/200000),(280053/1000000)), ((851741/1000000),1)]
def cutGroup10 : List Cut := [⟨5,12,true,(26087/200000)⟩, ⟨6,11,true,(143611/1000000)⟩, ⟨7,1,false,(266521/1000000)⟩, ⟨8,2,false,(194333/250000)⟩, ⟨8,3,true,(215937/500000)⟩, ⟨8,10,true,(462811/500000)⟩, ⟨9,3,false,(139559/250000)⟩, ⟨10,12,false,(280053/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((143561/1000000),(301009/1000000)), ((26087/200000),(266521/1000000)), ((677379/1000000),(194333/250000)), ((215937/500000),(139559/250000)), ((681147/1000000),(155603/200000)), ((698941/1000000),(856389/1000000)), ((146491/250000),(17307/25000)), ((684003/1000000),(776437/1000000)), ((55669/250000),(192233/500000)), ((503099/1000000),(669917/1000000)), ((462811/500000),1), ((143611/1000000),(273009/1000000)), ((26087/200000),(280053/1000000)), ((434263/500000),1)]
def cutGroup11 : List Cut := [⟨11,4,true,(681147/1000000)⟩, ⟨13,5,false,(856389/1000000)⟩, ⟨13,13,true,(430013/500000)⟩, ⟨15,13,true,(434263/500000)⟩, ⟨16,0,false,(301009/1000000)⟩, ⟨16,5,true,(698941/1000000)⟩, ⟨17,7,false,(776437/1000000)⟩, ⟨18,9,false,(669917/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((143561/1000000),(301009/1000000)), ((26087/200000),(266521/1000000)), ((677379/1000000),(194333/250000)), ((215937/500000),(278177/500000)), ((681147/1000000),(155603/200000)), ((698941/1000000),(856389/1000000)), ((600123/1000000),(684863/1000000)), ((69707/100000),(776437/1000000)), ((44687/200000),(369569/1000000)), ((509053/1000000),(669917/1000000)), ((462811/500000),1), ((143611/1000000),(273009/1000000)), ((26087/200000),(280053/1000000)), ((434263/500000),1)]
def cutGroup12 : List Cut := [⟨20,6,true,(600123/1000000)⟩, ⟨21,8,true,(44687/200000)⟩, ⟨22,6,false,(684863/1000000)⟩, ⟨23,3,false,(278177/500000)⟩, ⟨23,7,true,(69707/100000)⟩, ⟨24,8,false,(47271/125000)⟩, ⟨25,8,false,(369569/1000000)⟩, ⟨25,9,true,(509053/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((143763/1000000),(301009/1000000)), ((26087/200000),(266521/1000000)), ((681147/1000000),(193649/250000)), ((435433/1000000),(278177/500000)), ((681147/1000000),(193649/250000)), ((698941/1000000),(856389/1000000)), ((600123/1000000),(684863/1000000)), ((69707/100000),(776437/1000000)), ((44687/200000),(369569/1000000)), ((509053/1000000),(669917/1000000)), ((462811/500000),1), ((143763/1000000),(66171/250000)), ((26087/200000),(280053/1000000)), ((434263/500000),1)]
def cutGroup13 : List Cut := [⟨26,2,true,(681147/1000000)⟩, ⟨26,4,false,(194333/250000)⟩, ⟨27,0,true,(143763/1000000)⟩, ⟨28,11,true,(143763/1000000)⟩, ⟨29,2,false,(193649/250000)⟩, ⟨29,3,true,(435433/1000000)⟩, ⟨29,11,false,(66171/250000)⟩, ⟨30,4,false,(193649/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨31,5,false,(855627/1000000)⟩, ⟨32,12,true,(65321/500000)⟩, ⟨33,1,true,(65321/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  exact coordinate_bounds p hbox hs hstate76


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) false, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (4,6,9) true] ++ base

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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (4,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) true hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-225209093037/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-208964492383/1000000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-23780767447/1000000000000))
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
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-388402242917/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-207434966907/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-200686379743/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-139269980731/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-38702663227/125000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-8261844353/200000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-52368988619/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-98807769691/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-174355550071/500000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-17452204073/62500000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-308242184521/1000000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-155789/500000))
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
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((17090097013/250000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-69184711811/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-51473787733/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-309805330073/1000000000000))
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
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((-196081485989/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,6,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) false) := by
    apply Bracket.fact_intro (6,8,9) false
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 true
            [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((-1725904741/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((15275266481/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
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

def seeds : List Endpoint := [⟨569, false, (9753649261/50000000000)⟩, ⟨158, false, (91387207261/125000000000)⟩, ⟨156, false, (221693343871/1000000000000)⟩, ⟨459, false, (196594971707/500000000000)⟩, ⟨145, false, (31573202673/62500000000)⟩, ⟨136, false, (538706921699/1000000000000)⟩, ⟨359, false, (321977/500000)⟩, ⟨357, false, (551161/1000000)⟩, ⟨135, false, (193649/250000)⟩, ⟨134, false, (651778093869/1000000000000)⟩, ⟨239, false, (321977/500000)⟩, ⟨235, false, (321977/500000)⟩, ⟨15, false, (17231468967/31250000000)⟩, ⟨45, false, (65756685451/100000000000)⟩, ⟨35, false, (193649/250000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (348221906131/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (40728080363/250000000000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (108458254107/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (390663824149/1000000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (411109576623/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (291104704103/1000000000000)⟩, ⟨346, true, (196195075669/1000000000000)⟩, ⟨134, true, (30926797327/62500000000)⟩, ⟨345, true, (56351/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (124747142641/250000000000)⟩, ⟨126, true, (52368988619/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (103082503041/200000000000)⟩, ⟨249, true, (314758499813/500000000000)⟩, ⟨246, true, (139269980731/500000000000)⟩, ⟨124, true, (157177646083/250000000000)⟩, ⟨123, true, (144899555533/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (99483/250000)⟩, ⟨36, true, (225209093037/500000000000)⟩, ⟨13, true, (67762547001/250000000000)⟩, ⟨35, true, (681147/1000000)⟩, ⟨34, true, (34243314549/100000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (158560615943/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (41956850063/200000000000)⟩, ⟨24, true, (9093367607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (9753649261/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((9753649261/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (91387207261/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((91387207261/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (221693343871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((221693343871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (196594971707/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((196594971707/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31573202673/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31573202673/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (538706921699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((538706921699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (321977/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((321977/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (551161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((551161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (193649/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((193649/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (651778093869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((651778093869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (321977/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((321977/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (321977/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((321977/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (17231468967/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((17231468967/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (65756685451/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((65756685451/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (193649/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((193649/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (348221906131/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-348221906131/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,7) true (40728080363/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 7 false
              [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((-40728080363/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,8) false (108458254107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-108458254107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,6) false (390663824149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 true
              [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5])] ((-390663824149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (411109576623/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-411109576623/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (291104704103/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-291104704103/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (196195075669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-196195075669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (30926797327/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-30926797327/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (56351/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-56351/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (124747142641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-124747142641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (52368988619/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-52368988619/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (103082503041/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-103082503041/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (314758499813/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-314758499813/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,6) true (139269980731/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-139269980731/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (157177646083/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-157177646083/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (144899555533/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-144899555533/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (99483/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-99483/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (225209093037/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-225209093037/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (67762547001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-67762547001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (681147/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-681147/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (34243314549/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-34243314549/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (158560615943/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-158560615943/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (41956850063/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-41956850063/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (9093367607/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-9093367607/50000000000))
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [[(1,[235, 456]), (-1,[245, 356]), (-1,[256, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [[(-1,[456, 169]), (1,[146, 569]), (-1,[469, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(1,[146, 359]), (-1,[169, 345]), (-1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(-1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (-1,[256, 349]), (1,[236, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 9 3 5 6 7
def clause : Clause := [[(-1,[356, 479]), (-1,[567, 349]), (1,[367, 459]), (-1,[357, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 1 3 4 6 9
def clause : Clause := [[(-1,[346, 159]), (-1,[469, 135]), (1,[369, 145]), (-1,[349, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (3,2,0,7,5) false
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (-1,[356, 457]), (1,[357, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (1,[136, 149]), (-1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(1,[146, 679]), (-1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (-1,[179, 345]), (1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(1,[467, 359]), (-1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 6 0 2 5 7
def clause : Clause := [[(-1,[25, 467]), (1,[257, 46]), (-1,[57, 246]), (-1,[27, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(1,[345, 168]), (-1,[458, 136]), (-1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (1,[145, 369]), (-1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(1,[136]), (-1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,7,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 43, 32], ⟨236, false, (228977/500000)⟩⟩, ⟨.polynomial 1, [47, 44, 25], ⟨245, true, (464539/1000000)⟩⟩, ⟨.polynomial 2, [34, 29, 19], ⟨357, true, (21807/62500)⟩⟩, ⟨.polynomial 3, [62, 35, 57, 46, 14], ⟨56, true, (32167/250000)⟩⟩, ⟨.polynomial 4, [2, 36, 47, 43, 15], ⟨456, true, (99641/1000000)⟩⟩, ⟨.polynomial 5, [49, 37, 48, 38, 7], ⟨235, true, (253673/500000)⟩⟩, ⟨.polynomial 5, [50, 38, 49, 39, 17], ⟨156, true, (174663/1000000)⟩⟩, ⟨.polynomial 6, [2, 25, 28, 0, 11], ⟨569, true, (114807/1000000)⟩⟩]
def state0 : List Endpoint := [⟨569, true, (114807/1000000)⟩, ⟨156, true, (174663/1000000)⟩, ⟨235, true, (253673/500000)⟩, ⟨456, true, (99641/1000000)⟩, ⟨56, true, (32167/250000)⟩, ⟨357, true, (21807/62500)⟩, ⟨245, true, (464539/1000000)⟩, ⟨236, false, (228977/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [61, 28, 59, 38, 17], ⟨17, true, (47727/500000)⟩⟩, ⟨.polynomial 8, [47, 27, 37, 34, 17], ⟨149, true, (36967/200000)⟩⟩, ⟨.polynomial 9, [43, 26, 40, 3, 15], ⟨157, true, (74981/500000)⟩⟩, ⟨.polynomial 10, [42, 29, 39, 4, 19], ⟨169, true, (21963/200000)⟩⟩, ⟨.polynomial 11, [7, 0, 31, 5, 12], ⟨146, true, (139361/1000000)⟩⟩, ⟨.polynomial 12, [60, 45, 0, 7, 55, 52, 21], ⟨246, true, (72169/250000)⟩⟩, ⟨.polynomial 13, [2, 53, 33, 47, 4, 46, 20], ⟨146, true, (2067/12500)⟩⟩, ⟨.polynomial 14, [14, 19, 47, 62, 58, 53, 9], ⟨146, false, (250039/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, false, (250039/1000000)⟩, ⟨146, true, (2067/12500)⟩, ⟨246, true, (72169/250000)⟩, ⟨146, true, (139361/1000000)⟩, ⟨169, true, (21963/200000)⟩, ⟨157, true, (74981/500000)⟩, ⟨149, true, (36967/200000)⟩, ⟨17, true, (47727/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [10, 1, 48, 63, 59, 54, 20], ⟨236, true, (37291/100000)⟩⟩, ⟨.polynomial 15, [50, 36, 35, 54, 45, 12, 1], ⟨359, true, (221141/500000)⟩⟩, ⟨.polynomial 15, [51, 37, 36, 55, 46, 13, 24], ⟨146, true, (42933/250000)⟩⟩, ⟨.polynomial 16, [37, 55, 47, 42, 1, 39, 27], ⟨479, true, (2946/15625)⟩⟩, ⟨.polynomial 17, [14, 39, 52, 65, 63, 54, 19], ⟨459, true, (314357/1000000)⟩⟩, ⟨.polynomial 18, [53, 1, 38, 55, 18, 40, 24], ⟨367, true, (224361/1000000)⟩⟩, ⟨.polynomial 19, [59, 40, 41, 55, 56, 15, 26], ⟨369, true, (153011/500000)⟩⟩, ⟨.polynomial 20, [77, 73, 30], ⟨37, true, (111493/500000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (111493/500000)⟩, ⟨369, true, (153011/500000)⟩, ⟨367, true, (224361/1000000)⟩, ⟨459, true, (314357/1000000)⟩, ⟨479, true, (2946/15625)⟩, ⟨146, true, (42933/250000)⟩, ⟨359, true, (221141/500000)⟩, ⟨236, true, (37291/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [74, 15, 13], ⟨15, true, (21151/62500)⟩⟩, ⟨.polynomial 22, [8, 68, 57], ⟨235, true, (55891/100000)⟩⟩, ⟨.polynomial 23, [34, 56, 15], ⟨357, false, (265817/500000)⟩⟩, ⟨.polynomial 24, [59, 5, 44], ⟨357, true, (410361/1000000)⟩⟩, ⟨.polynomial 25, [60, 5, 20], ⟨359, true, (513829/1000000)⟩⟩, ⟨.polynomial 26, [59, 7, 45], ⟨136, true, (410361/1000000)⟩⟩, ⟨.polynomial 27, [25, 11, 23], ⟨145, true, (111509/250000)⟩⟩, ⟨.polynomial 28, [5, 4], ⟨237, true, (134227/500000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (134227/500000)⟩, ⟨145, true, (111509/250000)⟩, ⟨136, true, (410361/1000000)⟩, ⟨359, true, (513829/1000000)⟩, ⟨357, true, (410361/1000000)⟩, ⟨357, false, (265817/500000)⟩, ⟨235, true, (55891/100000)⟩, ⟨15, true, (21151/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨237, true, (134227/500000)⟩, ⟨145, true, (111509/250000)⟩, ⟨136, true, (410361/1000000)⟩, ⟨359, true, (513829/1000000)⟩, ⟨357, true, (410361/1000000)⟩, ⟨235, true, (55891/100000)⟩, ⟨15, true, (21151/62500)⟩, ⟨37, true, (111493/500000)⟩, ⟨369, true, (153011/500000)⟩, ⟨367, true, (224361/1000000)⟩, ⟨459, true, (314357/1000000)⟩, ⟨146, true, (42933/250000)⟩, ⟨236, true, (37291/100000)⟩, ⟨246, true, (72169/250000)⟩, ⟨157, true, (74981/500000)⟩, ⟨17, true, (47727/500000)⟩, ⟨156, true, (174663/1000000)⟩, ⟨56, true, (32167/250000)⟩, ⟨158, false, (91387207261/125000000000)⟩, ⟨459, false, (196594971707/500000000000)⟩, ⟨145, false, (31573202673/62500000000)⟩, ⟨359, false, (321977/500000)⟩, ⟨135, false, (193649/250000)⟩, ⟨239, false, (321977/500000)⟩, ⟨235, false, (321977/500000)⟩, ⟨15, false, (17231468967/31250000000)⟩, ⟨45, false, (65756685451/100000000000)⟩, ⟨35, false, (193649/250000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (108458254107/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (196195075669/1000000000000)⟩, ⟨134, true, (30926797327/62500000000)⟩, ⟨345, true, (56351/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (124747142641/250000000000)⟩, ⟨126, true, (52368988619/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (157177646083/250000000000)⟩, ⟨123, true, (144899555533/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (225209093037/500000000000)⟩, ⟨34, true, (34243314549/100000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (158560615943/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (41956850063/200000000000)⟩, ⟨24, true, (9093367607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 18, 21, 23, 25, 28, 33, 35, 36, 38, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 54, 58, 60, 61, 62, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [6], ⟨13, true, (21151/62500)⟩⟩, ⟨.polynomial 30, [2], ⟨134, false, (138491/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [29, 40, 19, 54, 52, 37, 32], ⟨169, true, (15487/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 17, 18, 54, 58, 50, 49], ⟨267, true, (41451/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [29, 18, 19, 55, 57, 47, 46], ⟨347, true, (18917/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,4, true⟩, [29, 43, 52, 17, 63, 58, 31], ⟨46, false, (97979/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [30, 44, 53, 18, 60, 13, 57], ⟨67, true, (27943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,8, true⟩, [31, 45, 54, 19, 52, 43, 25], ⟨168, false, (52067/125000)⟩⟩]
def state4 : List Endpoint := [⟨168, false, (52067/125000)⟩, ⟨67, true, (27943/250000)⟩, ⟨46, false, (97979/250000)⟩, ⟨347, true, (18917/62500)⟩, ⟨267, true, (41451/250000)⟩, ⟨169, true, (15487/125000)⟩, ⟨134, false, (138491/250000)⟩, ⟨13, true, (21151/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [31, 42, 52, 8, 64, 7, 58], ⟨17, true, (128443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,6, false⟩, [32, 43, 53, 9, 22, 50, 40], ⟨467, true, (136163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 42, 47, 5, 69, 68, 66], ⟨27, true, (107919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [9, 43, 48, 6, 60, 59], ⟨127, true, (771/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [10, 44, 49, 7, 55, 34], ⟨357, false, (119169/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [11, 45, 50, 8, 11], ⟨137, false, (39573/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 46, 51, 9, 53, 15], ⟨157, true, (19139/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 47, 52, 10, 18, 25, 45], ⟨579, true, (20081/100000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (20081/100000)⟩, ⟨157, true, (19139/100000)⟩, ⟨137, false, (39573/250000)⟩, ⟨357, false, (119169/250000)⟩, ⟨127, true, (771/5000)⟩, ⟨27, true, (107919/1000000)⟩, ⟨467, true, (136163/1000000)⟩, ⟨17, true, (128443/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 6,9, false⟩, [14, 48, 53, 11, 24, 47, 13], ⟨679, true, (145643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, false⟩, [39, 33, 19, 55, 60, 18], ⟨456, true, (52189/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [5, 47, 27, 56, 40, 4], ⟨136, false, (50323/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,7, false⟩, [6, 48, 28, 57, 6], ⟨367, false, (72669/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, false⟩, [7, 49, 29, 58, 41, 54], ⟨369, false, (187269/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, false⟩, [8, 50, 30, 59, 63, 41, 53], ⟨146, false, (193367/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [9, 51, 31, 60, 25, 6], ⟨569, true, (69713/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [10, 52, 32, 61, 58, 53, 51], ⟨169, true, (16161/125000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (16161/125000)⟩, ⟨569, true, (69713/500000)⟩, ⟨146, false, (193367/1000000)⟩, ⟨369, false, (187269/500000)⟩, ⟨367, false, (72669/250000)⟩, ⟨136, false, (50323/100000)⟩, ⟨456, true, (52189/500000)⟩, ⟨679, true, (145643/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 3,1, true⟩, [43, 1, 55, 6, 66, 63, 59], ⟨136, true, (113423/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 3,7, true⟩, [44, 2, 56, 7, 20, 29, 59], ⟨367, true, (121207/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [45, 3, 57, 8, 58, 11, 54], ⟨167, true, (116271/1000000)⟩⟩, ⟨.polynomial 31, [18, 20, 0], ⟨16, true, (178243/500000)⟩⟩, ⟨.polynomial 32, [16, 24, 1], ⟨126, true, (17451/40000)⟩⟩, ⟨.polynomial 33, [67, 4, 45], ⟨135, true, (144271/200000)⟩⟩, ⟨.polynomial 2, [68, 4, 59], ⟨357, true, (214207/500000)⟩⟩, ⟨.polynomial 34, [13, 21, 60], ⟨457, true, (333541/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (333541/1000000)⟩, ⟨357, true, (214207/500000)⟩, ⟨135, true, (144271/200000)⟩, ⟨126, true, (17451/40000)⟩, ⟨16, true, (178243/500000)⟩, ⟨167, true, (116271/1000000)⟩, ⟨367, true, (121207/500000)⟩, ⟨136, true, (113423/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨457, true, (333541/1000000)⟩, ⟨357, true, (214207/500000)⟩, ⟨135, true, (144271/200000)⟩, ⟨126, true, (17451/40000)⟩, ⟨16, true, (178243/500000)⟩, ⟨167, true, (116271/1000000)⟩, ⟨367, true, (121207/500000)⟩, ⟨136, true, (113423/250000)⟩, ⟨169, true, (16161/125000)⟩, ⟨146, false, (193367/1000000)⟩, ⟨369, false, (187269/500000)⟩, ⟨367, false, (72669/250000)⟩, ⟨136, false, (50323/100000)⟩, ⟨679, true, (145643/1000000)⟩, ⟨357, false, (119169/250000)⟩, ⟨27, true, (107919/1000000)⟩, ⟨168, false, (52067/125000)⟩, ⟨46, false, (97979/250000)⟩, ⟨134, false, (138491/250000)⟩, ⟨13, true, (21151/62500)⟩, ⟨235, true, (55891/100000)⟩, ⟨146, true, (42933/250000)⟩, ⟨145, false, (31573202673/62500000000)⟩, ⟨359, false, (321977/500000)⟩, ⟨135, false, (193649/250000)⟩, ⟨235, false, (321977/500000)⟩, ⟨15, false, (17231468967/31250000000)⟩, ⟨35, false, (193649/250000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (108458254107/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (196195075669/1000000000000)⟩, ⟨134, true, (30926797327/62500000000)⟩, ⟨345, true, (56351/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (157177646083/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (34243314549/100000000000)⟩, ⟨25, true, (41956850063/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 19, 21, 24, 26, 30, 31, 37, 43, 52, 53, 54, 56, 57, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 79, 80, 83, 85, 89, 91] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [46, 2, 19, 20, 27], ⟨123, true, (330791/1000000)⟩⟩, ⟨.polynomial 36, [41, 35, 38, 3, 19], ⟨358, true, (209363/1000000)⟩⟩, ⟨.polynomial 37, [42, 31, 38, 2, 16], ⟨456, true, (2181/20000)⟩⟩, ⟨.polynomial 38, [22, 8, 7, 38, 15], ⟨17, true, (144071/1000000)⟩⟩, ⟨.polynomial 39, [3, 35, 46, 39, 22], ⟨127, true, (80541/500000)⟩⟩, ⟨.polynomial 40, [44, 13, 38, 26, 17], ⟨149, true, (11117/50000)⟩⟩, ⟨.polynomial 41, [44, 14, 13, 36, 16], ⟨146, true, (180379/1000000)⟩⟩, ⟨.polynomial 41, [17, 16, 14, 37, 45], ⟨169, false, (154081/1000000)⟩⟩]
def state8 : List Endpoint := [⟨169, false, (154081/1000000)⟩, ⟨146, true, (180379/1000000)⟩, ⟨149, true, (11117/50000)⟩, ⟨127, true, (80541/500000)⟩, ⟨17, true, (144071/1000000)⟩, ⟨456, true, (2181/20000)⟩, ⟨358, true, (209363/1000000)⟩, ⟨123, true, (330791/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [46, 21, 14, 38, 18], ⟨467, true, (27297/200000)⟩⟩, ⟨.polynomial 43, [45, 14, 16, 38, 20], ⟨156, true, (45589/250000)⟩⟩, ⟨.polynomial 11, [7, 18, 40, 0, 19], ⟨569, true, (20077/125000)⟩⟩, ⟨.polynomial 44, [2, 19, 41, 16, 20], ⟨679, true, (18397/125000)⟩⟩, ⟨.polynomial 45, [13, 17, 47, 41, 23], ⟨157, true, (201121/1000000)⟩⟩, ⟨.polynomial 12, [55, 49, 6, 33, 16, 53, 37], ⟨246, true, (332591/1000000)⟩⟩, ⟨.polynomial 13, [22, 54, 44, 16, 8, 50, 37], ⟨146, true, (181543/1000000)⟩⟩, ⟨.polynomial 13, [23, 55, 45, 17, 9, 51, 24], ⟨359, true, (604579/1000000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (604579/1000000)⟩, ⟨146, true, (181543/1000000)⟩, ⟨246, true, (332591/1000000)⟩, ⟨157, true, (201121/1000000)⟩, ⟨679, true, (18397/125000)⟩, ⟨569, true, (20077/125000)⟩, ⟨156, true, (45589/250000)⟩, ⟨467, true, (27297/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [47, 0, 44, 56, 10, 17, 40], ⟨479, true, (222621/1000000)⟩⟩, ⟨.polynomial 47, [5, 57, 0, 53, 47, 18, 40], ⟨467, true, (72769/500000)⟩⟩, ⟨.polynomial 14, [38, 3, 54, 60, 59, 57, 40], ⟨236, true, (203847/500000)⟩⟩, ⟨.polynomial 48, [64, 1, 62, 5, 34, 16, 36], ⟨257, true, (93427/500000)⟩⟩, ⟨.polynomial 15, [43, 29, 22, 50, 53, 17, 58], ⟨159, false, (68831/500000)⟩⟩, ⟨.polynomial 49, [53, 28, 19, 6, 58, 11, 37], ⟨345, true, (233259/1000000)⟩⟩, ⟨.polynomial 50, [0, 30, 24, 52, 61, 11, 44], ⟨369, true, (349823/1000000)⟩⟩, ⟨.polynomial 51, [3, 18, 10], ⟨125, true, (549057/1000000)⟩⟩]
def state10 : List Endpoint := [⟨125, true, (549057/1000000)⟩, ⟨369, true, (349823/1000000)⟩, ⟨345, true, (233259/1000000)⟩, ⟨159, false, (68831/500000)⟩, ⟨257, true, (93427/500000)⟩, ⟨236, true, (203847/500000)⟩, ⟨467, true, (72769/500000)⟩, ⟨479, true, (222621/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨125, true, (549057/1000000)⟩, ⟨369, true, (349823/1000000)⟩, ⟨345, true, (233259/1000000)⟩, ⟨159, false, (68831/500000)⟩, ⟨236, true, (203847/500000)⟩, ⟨359, true, (604579/1000000)⟩, ⟨146, true, (181543/1000000)⟩, ⟨157, true, (201121/1000000)⟩, ⟨156, true, (45589/250000)⟩, ⟨169, false, (154081/1000000)⟩, ⟨17, true, (144071/1000000)⟩, ⟨456, true, (2181/20000)⟩, ⟨235, false, (321977/500000)⟩, ⟨15, false, (17231468967/31250000000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (30926797327/62500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (34243314549/100000000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 5, 8, 9, 11, 14, 16, 20, 21, 49, 50, 53, 55, 57, 59, 60, 63, 65, 67, 68] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [5, 16, 3], ⟨135, true, (745917/1000000)⟩⟩, ⟨.polynomial 53, [17, 2, 10], ⟨136, true, (237371/500000)⟩⟩, ⟨.polynomial 27, [13, 8, 10], ⟨145, true, (472949/1000000)⟩⟩, ⟨.polynomial 30, [0], ⟨134, false, (527051/1000000)⟩⟩, ⟨.polynomial 54, [6], ⟨135, false, (766741/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [18, 12, 15, 26, 27, 7, 24], ⟨347, true, (63439/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [18, 24, 26, 10, 6, 5], ⟨156, true, (9351/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [3, 22, 24, 1, 9, 2], ⟨357, false, (227497/500000)⟩⟩]
def state11 : List Endpoint := [⟨357, false, (227497/500000)⟩, ⟨156, true, (9351/50000)⟩, ⟨347, true, (63439/200000)⟩, ⟨135, false, (766741/1000000)⟩, ⟨134, false, (527051/1000000)⟩, ⟨145, true, (472949/1000000)⟩, ⟨136, true, (237371/500000)⟩, ⟨135, true, (745917/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [4, 23, 25, 2, 7, 5], ⟨157, true, (215073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,7, true⟩, [4, 2, 7, 27, 1, 0], ⟨567, false, (46001/500000)⟩⟩]
def state12 : List Endpoint := [⟨567, false, (46001/500000)⟩, ⟨157, true, (215073/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 24) (u := 0) (low := (93/1000)) (high := (46001/500000))
    hstate12 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : False := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hEHP hAQS hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS
  exact Stage2.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS hEPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpppmp
