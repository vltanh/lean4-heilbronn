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

/-! The scalar contradiction of the EF/HA route Rmpmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpppp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (8,9,6) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (6,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf21 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((170971578353/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (8,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb23 := (Bracket.fact (7,9,4) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨589, false, (42381025257/62500000000)⟩, ⟨569, false, (32713620041/100000000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨358, false, (436507/1000000)⟩, ⟨135, false, (856887/1000000)⟩, ⟨349, false, (48586407337/62500000000)⟩, ⟨345, false, (436507/1000000)⟩, ⟨126, false, (20982327339919/31375000000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨235, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (214096605287/1000000000000)⟩, ⟨134, true, (443993857231/1000000000000)⟩, ⟨345, true, (143113/1000000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (92366841867/250000000000)⟩, ⟨124, true, (31152644511/62500000000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (27079592027/125000000000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (42381025257/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((42381025257/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (32713620041/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((32713620041/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (811389316701/1000000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,9) true (73223/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((73223/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (436507/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((436507/1000000))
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
    cap_seed hs (3,4,9) true (48586407337/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((48586407337/62500000000))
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
    cap_seed hs (2,1,6) false (20982327339919/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((20982327339919/31375000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (27079592027/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-27079592027/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,9)]), (1,[(5,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (-1,[57, 358]), (1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,6,9⟩
def clause : Clause := [[(1,[235, 569]), (-1,[256, 359]), (-1,[259, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(1,[135, 579]), (-1,[357, 159]), (-1,[359, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(-1,[356, 679]), (1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [[(1,[17, 679]), (-1,[67, 179]), (-1,[79, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,1,6,9⟩
def clause : Clause := [[(1,[137, 679]), (-1,[367, 179]), (-1,[379, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (-1,[567, 139]), (1,[157, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 3 5 7 9
def clause : Clause := [[(-1,[357, 169]), (1,[579, 136]), (-1,[379, 156]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 3 4 5 9
def clause : Clause := [[(1,[345, 679]), (1,[459, 367]), (-1,[359, 467]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(1,[135, 679]), (-1,[159, 367]), (-1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,4,8,3,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,7,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,4,5,7,9⟩
def clause : Clause := [[(-1,[345, 379]), (1,[347, 359]), (-1,[349, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (1,[56, 126]), (-1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(-1,[347, 567]), (-1,[357, 467]), (1,[367, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 3 4 7 8
def clause : Clause := [[(1,[347, 58]), (-1,[478, 35]), (-1,[378, 45]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(-1,[37, 149]), (-1,[379, 14]), (1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(-1,[67, 149]), (1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(-1,[589]), (1,[568]), (1,[689]), (1,[569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(-1,[356, 389]), (-1,[358, 369]), (1,[359, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (-1,[356, 457]), (1,[357, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(1,[345, 578]), (-1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(1,[357, 589]), (1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,4,6,7,8⟩
def clause : Clause := [[(1,[456, 578]), (-1,[457, 568]), (-1,[458, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (-1,[356, 467]), (1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(1,[346, 568]), (-1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 3) (W 5) (W 9) at hS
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
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 25], ⟨679, false, (6619/50000)⟩⟩, ⟨.polynomial 1, [47, 39, 30], ⟨349, true, (12503/31250)⟩⟩, ⟨.polynomial 2, [8, 45, 30], ⟨136, false, (670887/1000000)⟩⟩, ⟨.polynomial 3, [7, 46, 26], ⟨369, false, (54623/100000)⟩⟩, ⟨.polynomial 4, [8, 42, 25], ⟨357, false, (54623/100000)⟩⟩, ⟨.polynomial 5, [1, 43, 22], ⟨367, false, (36023/100000)⟩⟩, ⟨.polynomial 6, [54, 43, 51, 47, 13], ⟨358, true, (134387/1000000)⟩⟩, ⟨.polynomial 7, [54, 40, 52, 43, 15], ⟨148, true, (154037/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (154037/1000000)⟩, ⟨358, true, (134387/1000000)⟩, ⟨367, false, (36023/100000)⟩, ⟨357, false, (54623/100000)⟩, ⟨369, false, (54623/100000)⟩, ⟨136, false, (670887/1000000)⟩, ⟨349, true, (12503/31250)⟩, ⟨679, false, (6619/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 51, 68, 58, 20], ⟨56, true, (94477/1000000)⟩⟩, ⟨.polynomial 9, [69, 43, 66, 57, 4], ⟨45, true, (312183/1000000)⟩⟩, ⟨.polynomial 10, [70, 32, 67, 3, 5], ⟨58, true, (310697/1000000)⟩⟩, ⟨.polynomial 11, [64, 37, 62, 52, 17], ⟨259, true, (65903/200000)⟩⟩, ⟨.polynomial 12, [62, 53, 0, 55, 13], ⟨235, true, (29097/100000)⟩⟩, ⟨.polynomial 13, [55, 39, 54, 40, 19], ⟨579, true, (52801/500000)⟩⟩, ⟨.polynomial 14, [57, 0, 55, 39, 9], ⟨569, true, (68069/500000)⟩⟩, ⟨.polynomial 15, [58, 32, 54, 40, 16], ⟨367, true, (52877/500000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (52877/500000)⟩, ⟨569, true, (68069/500000)⟩, ⟨579, true, (52801/500000)⟩, ⟨235, true, (29097/100000)⟩, ⟨259, true, (65903/200000)⟩, ⟨58, true, (310697/1000000)⟩, ⟨45, true, (312183/1000000)⟩, ⟨56, true, (94477/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 35, 1, 36, 15], ⟨156, true, (80487/500000)⟩⟩, ⟨.polynomial 17, [72, 35, 71, 37, 16], ⟨17, true, (130669/1000000)⟩⟩, ⟨.polynomial 18, [2, 36, 56, 38, 17], ⟨137, true, (139629/1000000)⟩⟩, ⟨.polynomial 19, [78, 45, 75, 60, 32], ⟨139, true, (132477/1000000)⟩⟩, ⟨.polynomial 20, [67, 77, 51, 80, 1, 10, 34], ⟨347, true, (6711/31250)⟩⟩, ⟨.polynomial 21, [61, 78, 41, 81, 2, 12, 35], ⟨367, true, (71599/500000)⟩⟩, ⟨.polynomial 22, [40, 82, 60, 80, 2, 79, 35], ⟨137, true, (35459/250000)⟩⟩, ⟨.polynomial 23, [39, 83, 60, 80, 61, 12, 36], ⟨378, true, (167763/1000000)⟩⟩]
def state2 : List Endpoint := [⟨378, true, (167763/1000000)⟩, ⟨137, true, (35459/250000)⟩, ⟨367, true, (71599/500000)⟩, ⟨347, true, (6711/31250)⟩, ⟨139, true, (132477/1000000)⟩, ⟨137, true, (139629/1000000)⟩, ⟨17, true, (130669/1000000)⟩, ⟨156, true, (80487/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 67, 56, 11, 73, 72, 30], ⟨246, true, (66137/500000)⟩⟩, ⟨.polynomial 25, [15, 63, 59, 84, 82, 23, 29], ⟨47, true, (17301/100000)⟩⟩, ⟨.polynomial 26, [9, 64, 46, 67, 51, 6, 22], ⟨157, true, (168121/1000000)⟩⟩, ⟨.polynomial 27, [69, 46, 65, 10, 68, 47, 24], ⟨579, true, (78597/500000)⟩⟩, ⟨.polynomial 28, [69, 58, 26, 53, 36, 27, 22], ⟨459, true, (2441/20000)⟩⟩, ⟨.polynomial 29, [55, 7, 9, 54, 70, 49, 35], ⟨679, true, (105241/1000000)⟩⟩, ⟨.polynomial 29, [36, 29, 56, 8, 10, 55, 71], ⟨167, false, (126509/1000000)⟩⟩, ⟨.polynomial 30, [88, 13, 4], ⟨15, true, (39179/100000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (39179/100000)⟩, ⟨167, false, (126509/1000000)⟩, ⟨679, true, (105241/1000000)⟩, ⟨459, true, (2441/20000)⟩, ⟨579, true, (78597/500000)⟩, ⟨157, true, (168121/1000000)⟩, ⟨47, true, (17301/100000)⟩, ⟨246, true, (66137/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨15, true, (39179/100000)⟩, ⟨167, false, (126509/1000000)⟩, ⟨679, true, (105241/1000000)⟩, ⟨459, true, (2441/20000)⟩, ⟨579, true, (78597/500000)⟩, ⟨157, true, (168121/1000000)⟩, ⟨47, true, (17301/100000)⟩, ⟨246, true, (66137/500000)⟩, ⟨378, true, (167763/1000000)⟩, ⟨137, true, (35459/250000)⟩, ⟨367, true, (71599/500000)⟩, ⟨347, true, (6711/31250)⟩, ⟨139, true, (132477/1000000)⟩, ⟨17, true, (130669/1000000)⟩, ⟨156, true, (80487/500000)⟩, ⟨148, true, (154037/1000000)⟩, ⟨358, true, (134387/1000000)⟩, ⟨679, false, (6619/50000)⟩, ⟨589, false, (42381025257/62500000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨459, false, (57483187979/125000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨358, false, (436507/1000000)⟩, ⟨349, false, (48586407337/62500000000)⟩, ⟨126, false, (20982327339919/31375000000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨245, false, (5381626813/7812500000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11272897033/62500000000)⟩, ⟨24, true, (41024819099/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 24, 25, 31, 32, 34, 35, 36, 37, 39, 41, 42, 43, 45, 46, 47, 48, 50, 52, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67, 70, 73, 75, 76, 77, 82, 88, 89, 92, 93, 94, 95, 96, 97, 98] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [11, 9, 38], ⟨134, true, (112397/250000)⟩⟩, ⟨.polynomial 32, [46, 11, 36], ⟨357, true, (164599/500000)⟩⟩, ⟨.polynomial 33, [23, 45, 6], ⟨357, false, (120509/250000)⟩⟩, ⟨.polynomial 34, [13, 46, 5], ⟨369, true, (341439/1000000)⟩⟩, ⟨.polynomial 35, [12, 47, 34], ⟨389, true, (353763/1000000)⟩⟩, ⟨.polynomial 36, [47, 44, 19], ⟨145, true, (173487/500000)⟩⟩, ⟨.polynomial 37, [47, 3], ⟨345, true, (29507/200000)⟩⟩, ⟨.polynomial 38, [48, 27], ⟨479, true, (76791/500000)⟩⟩]
def state4 : List Endpoint := [⟨479, true, (76791/500000)⟩, ⟨345, true, (29507/200000)⟩, ⟨145, true, (173487/500000)⟩, ⟨389, true, (353763/1000000)⟩, ⟨369, true, (341439/1000000)⟩, ⟨357, false, (120509/250000)⟩, ⟨357, true, (164599/500000)⟩, ⟨134, true, (112397/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [8], ⟨13, true, (39179/100000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (326513/500000)⟩⟩, ⟨.polynomial 40, [9], ⟨145, false, (137603/250000)⟩⟩, ⟨.polynomial 41, [4], ⟨135, false, (170493/200000)⟩⟩, ⟨.polynomial 41, [58], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 18, 26, 63, 65, 6, 12], ⟨347, true, (230227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [40, 56, 62, 21, 67, 20, 64], ⟨67, true, (103801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [5, 53, 24, 1, 72, 71, 69], ⟨27, true, (54221/500000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (54221/500000)⟩, ⟨67, true, (103801/1000000)⟩, ⟨347, true, (230227/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (170493/200000)⟩, ⟨145, false, (137603/250000)⟩, ⟨134, false, (326513/500000)⟩, ⟨13, true, (39179/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [6, 54, 25, 2, 6], ⟨137, false, (329799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [7, 55, 26, 3, 63, 11], ⟨157, true, (174197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [8, 56, 27, 4, 62, 21, 54], ⟨579, true, (1849/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [7, 1, 28, 17, 66, 59, 34], ⟨478, true, (11657/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [17, 55, 30, 65, 8, 3], ⟨136, false, (587159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [18, 56, 31, 66, 67, 3], ⟨156, true, (83751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [19, 57, 32, 67, 66, 3], ⟨569, true, (169567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [20, 58, 33, 68, 35, 59, 54], ⟨169, true, (12577/125000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (12577/125000)⟩, ⟨569, true, (169567/1000000)⟩, ⟨156, true, (83751/500000)⟩, ⟨136, false, (587159/1000000)⟩, ⟨478, true, (11657/100000)⟩, ⟨579, true, (1849/10000)⟩, ⟨157, true, (174197/1000000)⟩, ⟨137, false, (329799/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,9, false⟩, [45, 1, 20, 69, 45], ⟨369, false, (469663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 6, 68, 23, 16, 25, 74], ⟨17, true, (103199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [47, 7, 69, 24, 47], ⟨357, false, (45433/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,1, true⟩, [48, 8, 70, 25, 73, 39], ⟨137, true, (147703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, false⟩, [49, 9, 71, 26, 44, 23], ⟨378, true, (88057/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,5, true⟩, [50, 10, 72, 27, 16, 49], ⟨457, false, (72521/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 62, 40, 2, 74, 66, 7], ⟨579, true, (207453/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [20, 9, 70, 73, 83, 82, 22], ⟨36, true, (356643/1000000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (356643/1000000)⟩, ⟨579, true, (207453/1000000)⟩, ⟨457, false, (72521/200000)⟩, ⟨378, true, (88057/500000)⟩, ⟨137, true, (147703/1000000)⟩, ⟨357, false, (45433/100000)⟩, ⟨17, true, (103199/500000)⟩, ⟨369, false, (469663/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 0,2, false⟩, [2, 67, 69, 74, 88, 87, 16], ⟨26, true, (141163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,7, true⟩, [3, 68, 70, 75, 19, 31], ⟨367, true, (143479/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 7,8, false⟩, [4, 69, 71, 76, 14, 67], ⟨678, true, (50727/500000)⟩⟩, ⟨.polynomial 0, [70, 37], ⟨359, true, (705091/1000000)⟩⟩, ⟨.polynomial 42, [42, 10, 74], ⟨14, true, (59051/125000)⟩⟩, ⟨.polynomial 43, [87, 11, 19], ⟨15, true, (94719/200000)⟩⟩, ⟨.polynomial 44, [12, 23, 70], ⟨16, true, (403199/1000000)⟩⟩, ⟨.polynomial 45, [25, 11, 77], ⟨134, true, (47093/100000)⟩⟩]
def state8 : List Endpoint := [⟨134, true, (47093/100000)⟩, ⟨16, true, (403199/1000000)⟩, ⟨15, true, (94719/200000)⟩, ⟨14, true, (59051/125000)⟩, ⟨359, true, (705091/1000000)⟩, ⟨678, true, (50727/500000)⟩, ⟨367, true, (143479/1000000)⟩, ⟨26, true, (141163/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨134, true, (47093/100000)⟩, ⟨16, true, (403199/1000000)⟩, ⟨15, true, (94719/200000)⟩, ⟨14, true, (59051/125000)⟩, ⟨359, true, (705091/1000000)⟩, ⟨678, true, (50727/500000)⟩, ⟨367, true, (143479/1000000)⟩, ⟨26, true, (141163/1000000)⟩, ⟨36, true, (356643/1000000)⟩, ⟨579, true, (207453/1000000)⟩, ⟨457, false, (72521/200000)⟩, ⟨378, true, (88057/500000)⟩, ⟨137, true, (147703/1000000)⟩, ⟨357, false, (45433/100000)⟩, ⟨369, false, (469663/1000000)⟩, ⟨169, true, (12577/125000)⟩, ⟨156, true, (83751/500000)⟩, ⟨157, true, (174197/1000000)⟩, ⟨347, true, (230227/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (170493/200000)⟩, ⟨134, false, (326513/500000)⟩, ⟨13, true, (39179/100000)⟩, ⟨479, true, (76791/500000)⟩, ⟨345, true, (29507/200000)⟩, ⟨167, false, (126509/1000000)⟩, ⟨679, true, (105241/1000000)⟩, ⟨139, true, (132477/1000000)⟩, ⟨679, false, (6619/50000)⟩, ⟨589, false, (42381025257/62500000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨358, false, (436507/1000000)⟩, ⟨349, false, (48586407337/62500000000)⟩, ⟨126, false, (20982327339919/31375000000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨15, false, (319638559401/500000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41024819099/250000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 22, 26, 27, 28, 30, 31, 32, 33, 41, 42, 52, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [21, 12, 46], ⟨347, false, (412323/1000000)⟩⟩, ⟨.polynomial 1, [19, 52, 24], ⟨349, true, (476809/1000000)⟩⟩, ⟨.polynomial 46, [54, 8, 45], ⟨357, true, (329479/1000000)⟩⟩, ⟨.polynomial 46, [16, 55, 46], ⟨367, false, (26833/100000)⟩⟩, ⟨.polynomial 4, [35, 55, 13], ⟨357, false, (431777/1000000)⟩⟩, ⟨.polynomial 4, [36, 2, 56], ⟨579, false, (309751/1000000)⟩⟩, ⟨.polynomial 47, [18, 12, 47], ⟨136, true, (192091/500000)⟩⟩, ⟨.polynomial 5, [13, 58, 33], ⟨369, true, (8543/25000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (8543/25000)⟩, ⟨136, true, (192091/500000)⟩, ⟨579, false, (309751/1000000)⟩, ⟨357, false, (431777/1000000)⟩, ⟨367, false, (26833/100000)⟩, ⟨357, true, (329479/1000000)⟩, ⟨349, true, (476809/1000000)⟩, ⟨347, false, (412323/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [19, 59, 47], ⟨389, true, (181057/500000)⟩⟩, ⟨.polynomial 49, [59, 56, 25], ⟨145, true, (176751/500000)⟩⟩, ⟨.polynomial 50, [53, 52, 15], ⟨578, true, (143727/500000)⟩⟩, ⟨.polynomial 51, [69, 38, 33, 15, 31], ⟨39, true, (205813/500000)⟩⟩, ⟨.polynomial 52, [70, 63, 0, 9, 43], ⟨37, true, (128393/500000)⟩⟩, ⟨.polynomial 53, [37, 64, 11, 10, 44], ⟨347, true, (116643/500000)⟩⟩, ⟨.polynomial 6, [38, 5, 68, 18, 47], ⟨358, true, (6123/40000)⟩⟩, ⟨.polynomial 7, [15, 63, 69, 5, 34], ⟨148, true, (125281/500000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (125281/500000)⟩, ⟨358, true, (6123/40000)⟩, ⟨347, true, (116643/500000)⟩, ⟨37, true, (128393/500000)⟩, ⟨39, true, (205813/500000)⟩, ⟨578, true, (143727/500000)⟩, ⟨145, true, (176751/500000)⟩, ⟨389, true, (181057/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [2, 64, 70, 65, 35], ⟨478, true, (77847/500000)⟩⟩, ⟨.polynomial 9, [75, 66, 74, 41, 12], ⟨45, true, (395887/1000000)⟩⟩, ⟨.polynomial 55, [71, 61, 70, 35, 13], ⟨156, true, (187/1000)⟩⟩, ⟨.polynomial 14, [71, 28, 23, 62, 14], ⟨569, true, (196551/1000000)⟩⟩, ⟨.polynomial 56, [67, 60, 66, 35, 45], ⟨149, true, (35583/250000)⟩⟩, ⟨.polynomial 57, [28, 2, 22, 76, 55], ⟨56, true, (47771/500000)⟩⟩, ⟨.polynomial 16, [65, 37, 2, 63, 50], ⟨156, true, (104383/500000)⟩⟩, ⟨.polynomial 58, [9, 66, 20, 68, 33], ⟨367, true, (9021/62500)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (9021/62500)⟩, ⟨156, true, (104383/500000)⟩, ⟨56, true, (47771/500000)⟩, ⟨149, true, (35583/250000)⟩, ⟨569, true, (196551/1000000)⟩, ⟨156, true, (187/1000)⟩, ⟨45, true, (395887/1000000)⟩, ⟨478, true, (77847/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [21, 63, 75, 13, 18], ⟨378, true, (46307/250000)⟩⟩, ⟨.polynomial 18, [1, 65, 76, 66, 53], ⟨137, true, (83367/500000)⟩⟩, ⟨.polynomial 19, [14, 70, 82, 30, 62], ⟨139, true, (162457/1000000)⟩⟩, ⟨.polynomial 60, [10, 85, 2, 9, 81, 84, 26], ⟨58, true, (102899/250000)⟩⟩, ⟨.polynomial 61, [51, 86, 79, 10, 26, 85, 64], ⟨347, true, (262333/1000000)⟩⟩, ⟨.polynomial 21, [22, 86, 70, 87, 3, 7, 66], ⟨367, true, (162783/1000000)⟩⟩, ⟨.polynomial 22, [70, 88, 81, 32, 3, 87, 66], ⟨137, true, (87253/500000)⟩⟩, ⟨.polynomial 23, [70, 89, 22, 88, 82, 3, 67], ⟨378, true, (48633/250000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (48633/250000)⟩, ⟨137, true, (87253/500000)⟩, ⟨367, true, (162783/1000000)⟩, ⟨347, true, (262333/1000000)⟩, ⟨58, true, (102899/250000)⟩, ⟨139, true, (162457/1000000)⟩, ⟨137, true, (83367/500000)⟩, ⟨378, true, (46307/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨378, true, (48633/250000)⟩, ⟨137, true, (87253/500000)⟩, ⟨367, true, (162783/1000000)⟩, ⟨347, true, (262333/1000000)⟩, ⟨139, true, (162457/1000000)⟩, ⟨156, true, (104383/500000)⟩, ⟨56, true, (47771/500000)⟩, ⟨149, true, (35583/250000)⟩, ⟨45, true, (395887/1000000)⟩, ⟨148, true, (125281/500000)⟩, ⟨358, true, (6123/40000)⟩, ⟨37, true, (128393/500000)⟩, ⟨39, true, (205813/500000)⟩, ⟨145, true, (176751/500000)⟩, ⟨369, true, (8543/25000)⟩, ⟨367, false, (26833/100000)⟩, ⟨357, true, (329479/1000000)⟩, ⟨349, true, (476809/1000000)⟩, ⟨16, true, (403199/1000000)⟩, ⟨15, true, (94719/200000)⟩, ⟨14, true, (59051/125000)⟩, ⟨359, true, (705091/1000000)⟩, ⟨36, true, (356643/1000000)⟩, ⟨579, true, (207453/1000000)⟩, ⟨369, false, (469663/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (170493/200000)⟩, ⟨134, false, (326513/500000)⟩, ⟨13, true, (39179/100000)⟩, ⟨679, false, (6619/50000)⟩, ⟨589, false, (42381025257/62500000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨358, false, (436507/1000000)⟩, ⟨124, false, (430499627073/500000000000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41024819099/250000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 9, 10, 11, 14, 16, 17, 19, 20, 22, 24, 28, 29, 30, 33, 34, 35, 36, 40, 41, 46, 51, 52, 53, 54, 60, 61, 62, 63, 64, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [16, 51, 23, 28, 47, 19, 32], ⟨17, true, (106499/500000)⟩⟩, ⟨.polynomial 63, [41, 23, 5, 7, 22, 19, 27], ⟨69, true, (390609/1000000)⟩⟩, ⟨.polynomial 25, [10, 49, 47, 14, 54, 19, 34], ⟨47, true, (267681/1000000)⟩⟩, ⟨.polynomial 64, [9, 50, 42, 15, 55, 17, 35], ⟨67, true, (13477/125000)⟩⟩, ⟨.polynomial 26, [9, 51, 42, 25, 43, 8, 28], ⟨157, true, (341/1600)⟩⟩, ⟨.polynomial 65, [16, 12, 52, 25, 17, 47, 32], ⟨79, true, (181867/1000000)⟩⟩, ⟨.polynomial 66, [2, 13, 0, 49, 4, 48, 35], ⟨14, true, (259049/500000)⟩⟩, ⟨.polynomial 67, [23, 14, 54, 20, 28, 49, 34], ⟨579, true, (22257/100000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (22257/100000)⟩, ⟨14, true, (259049/500000)⟩, ⟨79, true, (181867/1000000)⟩, ⟨157, true, (341/1600)⟩, ⟨67, true, (13477/125000)⟩, ⟨47, true, (267681/1000000)⟩, ⟨69, true, (390609/1000000)⟩, ⟨17, true, (106499/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [48, 11, 12, 53, 29, 50, 34], ⟨479, true, (158711/1000000)⟩⟩, ⟨.polynomial 69, [65, 14, 2, 59, 64, 55, 43], ⟨56, true, (26449/250000)⟩⟩, ⟨.polynomial 28, [31, 51, 27, 49, 35, 39, 25], ⟨459, true, (64667/250000)⟩⟩, ⟨.polynomial 29, [51, 13, 15, 50, 32, 49, 40], ⟨135, true, (723831/1000000)⟩⟩, ⟨.polynomial 29, [52, 14, 16, 51, 33, 50, 38], ⟨679, true, (28101/250000)⟩⟩, ⟨.polynomial 30, [65, 12, 8], ⟨15, true, (519123/1000000)⟩⟩, ⟨.polynomial 31, [17, 15, 56], ⟨134, true, (529839/1000000)⟩⟩, ⟨.polynomial 70, [18, 62, 6], ⟨349, true, (128511/250000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (128511/250000)⟩, ⟨134, true, (529839/1000000)⟩, ⟨15, true, (519123/1000000)⟩, ⟨679, true, (28101/250000)⟩, ⟨135, true, (723831/1000000)⟩, ⟨459, true, (64667/250000)⟩, ⟨56, true, (26449/250000)⟩, ⟨479, true, (158711/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [64, 18, 55], ⟨357, true, (348783/1000000)⟩⟩, ⟨.polynomial 33, [49, 64, 9], ⟨357, false, (20833/50000)⟩⟩, ⟨.polynomial 71, [19, 20, 56], ⟨136, true, (430289/1000000)⟩⟩, ⟨.polynomial 34, [21, 66, 6], ⟨369, true, (368187/1000000)⟩⟩, ⟨.polynomial 35, [20, 67, 57], ⟨389, true, (95133/250000)⟩⟩, ⟨.polynomial 36, [67, 64, 26], ⟨145, true, (197383/500000)⟩⟩, ⟨.polynomial 37, [67, 4], ⟨345, true, (33073/200000)⟩⟩, ⟨.polynomial 39, [9], ⟨13, true, (519123/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (519123/1000000)⟩, ⟨345, true, (33073/200000)⟩, ⟨145, true, (197383/500000)⟩, ⟨389, true, (95133/250000)⟩, ⟨369, true, (368187/1000000)⟩, ⟨136, true, (430289/1000000)⟩, ⟨357, false, (20833/50000)⟩, ⟨357, true, (348783/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨13, true, (519123/1000000)⟩, ⟨345, true, (33073/200000)⟩, ⟨145, true, (197383/500000)⟩, ⟨389, true, (95133/250000)⟩, ⟨369, true, (368187/1000000)⟩, ⟨136, true, (430289/1000000)⟩, ⟨357, false, (20833/50000)⟩, ⟨357, true, (348783/1000000)⟩, ⟨349, true, (128511/250000)⟩, ⟨134, true, (529839/1000000)⟩, ⟨15, true, (519123/1000000)⟩, ⟨135, true, (723831/1000000)⟩, ⟨459, true, (64667/250000)⟩, ⟨56, true, (26449/250000)⟩, ⟨479, true, (158711/1000000)⟩, ⟨47, true, (267681/1000000)⟩, ⟨17, true, (106499/500000)⟩, ⟨137, true, (87253/500000)⟩, ⟨367, true, (162783/1000000)⟩, ⟨347, true, (262333/1000000)⟩, ⟨156, true, (104383/500000)⟩, ⟨148, true, (125281/500000)⟩, ⟨358, true, (6123/40000)⟩, ⟨359, true, (705091/1000000)⟩, ⟨589, false, (42381025257/62500000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨358, false, (436507/1000000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨14, false, (373023/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (563493/1000000)⟩, ⟨34, true, (73721172951/250000000000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 21, 23, 25, 26, 27, 29, 33, 34, 45, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [2], ⟨134, false, (302617/500000)⟩⟩, ⟨.polynomial 40, [10], ⟨145, false, (470161/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨135, false, (166927/200000)⟩⟩, ⟨.polynomial 41, [14], ⟨345, false, (276169/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [33, 39, 20, 19, 4, 3], ⟨137, false, (123959/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [4, 40, 22, 24, 4], ⟨347, false, (5277/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [5, 41, 23, 25, 2, 4], ⟨457, false, (38099/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [6, 42, 24, 26, 18, 9], ⟨157, true, (45009/200000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (45009/200000)⟩, ⟨457, false, (38099/125000)⟩, ⟨347, false, (5277/15625)⟩, ⟨137, false, (123959/500000)⟩, ⟨345, false, (276169/1000000)⟩, ⟨135, false, (166927/200000)⟩, ⟨145, false, (470161/1000000)⟩, ⟨134, false, (302617/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [7, 43, 25, 27, 35, 45, 33], ⟨578, false, (19721/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [8, 44, 26, 28, 32, 21, 42], ⟨579, true, (11741/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [7, 30, 15, 50, 51, 47, 31], ⟨468, true, (27639/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [17, 43, 29, 51, 8, 6], ⟨136, false, (103477/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, false⟩, [18, 44, 30, 52, 13, 50], ⟨456, true, (99183/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [19, 45, 31, 53, 24, 5], ⟨156, true, (13237/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [20, 46, 32, 54, 37, 4], ⟨569, true, (209791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 8,9, false⟩, [21, 47, 33, 55, 18, 39, 45], ⟨689, false, (4214/15625)⟩⟩]
def state17 : List Endpoint := [⟨689, false, (4214/15625)⟩, ⟨569, true, (209791/1000000)⟩, ⟨156, true, (13237/62500)⟩, ⟨456, true, (99183/1000000)⟩, ⟨136, false, (103477/200000)⟩, ⟨468, true, (27639/250000)⟩, ⟨579, true, (11741/50000)⟩, ⟨578, false, (19721/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,9, false⟩, [42, 1, 20, 56, 42], ⟨369, false, (429439/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 7, 56, 24, 17, 27, 59], ⟨17, true, (11351/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,4, false⟩, [44, 8, 57, 25, 19, 26], ⟨347, true, (265857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, false⟩, [45, 9, 58, 26, 41, 22], ⟨378, true, (2007/10000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [8, 51, 38, 37, 43, 53, 5], ⟨579, true, (48483/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [19, 7, 57, 8, 66, 65, 21], ⟨36, true, (9883/25000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,7, true⟩, [15, 54, 56, 9, 3, 29], ⟨367, true, (93771/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,9, true⟩, [16, 55, 57, 10, 31, 46, 62], ⟨369, true, (102059/250000)⟩⟩]
def state18 : List Endpoint := [⟨369, true, (102059/250000)⟩, ⟨367, true, (93771/500000)⟩, ⟨36, true, (9883/25000)⟩, ⟨579, true, (48483/200000)⟩, ⟨378, true, (2007/10000)⟩, ⟨347, true, (265857/1000000)⟩, ⟨17, true, (11351/40000)⟩, ⟨369, false, (429439/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨369, true, (102059/250000)⟩, ⟨367, true, (93771/500000)⟩, ⟨36, true, (9883/25000)⟩, ⟨579, true, (48483/200000)⟩, ⟨378, true, (2007/10000)⟩, ⟨17, true, (11351/40000)⟩, ⟨369, false, (429439/1000000)⟩, ⟨689, false, (4214/15625)⟩, ⟨156, true, (13237/62500)⟩, ⟨456, true, (99183/1000000)⟩, ⟨468, true, (27639/250000)⟩, ⟨578, false, (19721/40000)⟩, ⟨157, true, (45009/200000)⟩, ⟨457, false, (38099/125000)⟩, ⟨347, false, (5277/15625)⟩, ⟨345, true, (33073/200000)⟩, ⟨56, true, (26449/250000)⟩, ⟨479, true, (158711/1000000)⟩, ⟨158, false, (811389316701/1000000000000)⟩, ⟨359, false, (73223/100000)⟩, ⟨59, false, (15981871649/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 25, 37, 38, 49, 50, 52, 54, 56, 57, 58, 60, 61, 63, 64, 65, 67] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 4,5, true⟩, [13, 22, 24, 9, 13], ⟨456, false, (14849/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 5,8, false⟩, [14, 23, 25, 10, 27, 12], ⟨568, false, (163779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 7,9, true⟩, [15, 24, 26, 11, 19, 5], ⟨679, true, (61197/500000)⟩⟩, ⟨.polynomial 0, [25, 0], ⟨359, true, (180561/250000)⟩⟩, ⟨.polynomial 72, [6, 20, 32], ⟨35, true, (148529/250000)⟩⟩, ⟨.polynomial 43, [35, 10, 17], ⟨15, true, (30091/50000)⟩⟩, ⟨.polynomial 46, [34, 7, 28], ⟨357, true, (186771/500000)⟩⟩, ⟨.polynomial 3, [26, 35, 7], ⟨569, false, (115497/500000)⟩⟩]
def state19 : List Endpoint := [⟨569, false, (115497/500000)⟩, ⟨357, true, (186771/500000)⟩, ⟨15, true, (30091/50000)⟩, ⟨35, true, (148529/250000)⟩, ⟨359, true, (180561/250000)⟩, ⟨679, true, (61197/500000)⟩, ⟨568, false, (163779/1000000)⟩, ⟨456, false, (14849/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 4, [27, 35, 11], ⟨357, false, (79363/200000)⟩⟩, ⟨.polynomial 4, [28, 2, 36], ⟨579, false, (33211/125000)⟩⟩, ⟨.polynomial 5, [16, 37, 7], ⟨367, false, (42809/200000)⟩⟩, ⟨.polynomial 48, [15, 38, 32], ⟨389, true, (3867/10000)⟩⟩, ⟨.polynomial 49, [21, 37, 20], ⟨145, true, (16159/40000)⟩⟩, ⟨.polynomial 73, [22, 37, 35], ⟨457, true, (285183/1000000)⟩⟩, ⟨.polynomial 74, [12, 6, 21], ⟨589, false, (664469/1000000)⟩⟩, ⟨.polynomial 53, [29, 34, 30, 42, 8], ⟨349, false, (77607/125000)⟩⟩]
def state20 : List Endpoint := [⟨349, false, (77607/125000)⟩, ⟨589, false, (664469/1000000)⟩, ⟨457, true, (285183/1000000)⟩, ⟨145, true, (16159/40000)⟩, ⟨389, true, (3867/10000)⟩, ⟨367, false, (42809/200000)⟩, ⟨579, false, (33211/125000)⟩, ⟨357, false, (79363/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [31, 4, 45, 12, 0], ⟨358, true, (13199/62500)⟩⟩, ⟨.polynomial 75, [45, 5, 0, 17, 36], ⟨368, true, (83427/500000)⟩⟩, ⟨.polynomial 76, [13, 41, 12, 14, 38], ⟨135, true, (383179/500000)⟩⟩, ⟨.polynomial 77, [0, 45, 2, 6, 37], ⟨345, true, (192983/1000000)⟩⟩, ⟨.polynomial 78, [0, 42, 48, 6, 19], ⟨357, true, (374347/1000000)⟩⟩, ⟨.polynomial 78, [12, 20, 49, 7, 43], ⟨345, false, (221683/1000000)⟩⟩, ⟨.polynomial 79, [1, 48, 5, 8, 0], ⟨578, true, (428721/1000000)⟩⟩, ⟨.polynomial 80, [19, 9, 1, 13, 14], ⟨459, true, (185317/500000)⟩⟩]
def state21 : List Endpoint := [⟨459, true, (185317/500000)⟩, ⟨578, true, (428721/1000000)⟩, ⟨345, false, (221683/1000000)⟩, ⟨357, true, (374347/1000000)⟩, ⟨345, true, (192983/1000000)⟩, ⟨135, true, (383179/500000)⟩, ⟨368, true, (83427/500000)⟩, ⟨358, true, (13199/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨459, true, (185317/500000)⟩, ⟨578, true, (428721/1000000)⟩, ⟨345, false, (221683/1000000)⟩, ⟨368, true, (83427/500000)⟩, ⟨358, true, (13199/62500)⟩, ⟨589, false, (664469/1000000)⟩, ⟨457, true, (285183/1000000)⟩, ⟨367, false, (42809/200000)⟩, ⟨357, false, (79363/200000)⟩, ⟨569, false, (115497/500000)⟩, ⟨359, true, (180561/250000)⟩, ⟨456, false, (14849/125000)⟩, ⟨468, true, (27639/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 6, 7, 9, 10, 13, 15, 16, 20, 23, 34, 46, 48, 50, 52] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 81, [2, 5, 10, 15, 0], ⟨358, false, (43241/200000)⟩⟩, ⟨.polynomial 82, [17, 2, 5, 14, 9], ⟨568, true, (37493/250000)⟩⟩, ⟨.polynomial 14, [10, 11, 12, 15, 18], ⟨579, false, (32921/125000)⟩⟩, ⟨.polynomial 83, [11, 8, 2, 0, 13], ⟨578, false, (55489/125000)⟩⟩, ⟨.polynomial 84, [10, 2, 19, 17, 0], ⟨456, true, (11583/100000)⟩⟩, ⟨.polynomial 84, [16, 1, 20, 18, 11], ⟨568, false, (154583/1000000)⟩⟩, ⟨.polynomial 85, [13, 17, 22, 20, 19], ⟨346, false, (180407/1000000)⟩⟩, ⟨.polynomial 86, [23, 19, 10, 2, 1], ⟨346, true, (191537/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (191537/1000000)⟩, ⟨346, false, (180407/1000000)⟩, ⟨568, false, (154583/1000000)⟩, ⟨456, true, (11583/100000)⟩, ⟨578, false, (55489/125000)⟩, ⟨579, false, (32921/125000)⟩, ⟨568, true, (37493/250000)⟩, ⟨358, false, (43241/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  exact false_of_endpoints (index := areaIndex (3,4,6))
    (l := 0) (u := 1) (low := (191537/1000000)) (high := (180407/1000000))
    hstate22 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hEHP hAQS hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP hCPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmpppp
