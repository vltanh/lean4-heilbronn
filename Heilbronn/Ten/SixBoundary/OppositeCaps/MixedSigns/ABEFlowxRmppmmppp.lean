module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRmppmm

/-! The scalar contradiction of the AB/EF route Rmppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmppp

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31247994453/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((82468911329/1100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((17828926474987/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-53706393759/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3262774917/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1234359605287/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1532953303/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-194042427/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-32964821109/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-152084993307/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((42236568437/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,8,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩]) ht11 (by rfl)
  let tb21 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht19 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (13762993467/27500000000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (145943/200000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨347, false, (153111631761/313750000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨259, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨123, false, (73169676921/125000000000)⟩, ⟨235, false, (83857/125000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨156, true, (12530733411/100000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (85654657699/250000000000)⟩, ⟨249, true, (132683782809/500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3945046019/12500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (13762993467/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((13762993467/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (427837918743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((427837918743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (131373936519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((131373936519/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (145943/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((145943/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (100436271/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((100436271/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (433849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((433849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (153111631761/313750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((153111631761/313750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (838905717/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((838905717/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (572148036833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((572148036833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (145943/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((145943/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (827034887627/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((827034887627/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (170033556087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((170033556087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (73169676921/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((73169676921/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (83857/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((83857/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (861709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((861709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (4550155286051/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4550155286051/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3148327225927/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3148327225927/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (159279417219/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((159279417219/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (433849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((433849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (200730297391/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((200730297391/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6198538955297/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6198538955297/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6212862220097/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6212862220097/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (12530733411/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-12530733411/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (18922940851/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-18922940851/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (118626063481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-118626063481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (66151/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-66151/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85654657699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85654657699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (132683782809/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-132683782809/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (250917742991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-250917742991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3945046019/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3945046019/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,8,9⟩
def clause : Clause := [[(1,[25, 289]), (-1,[28, 259]), (-1,[29, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(1,[237, 157]), (-1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 9 2 3 5 7
def clause : Clause := [[(1,[235, 79]), (-1,[357, 29]), (-1,[257, 39]), (-1,[237, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 1 0 4 5 9
def clause : Clause := [[(-1,[45, 129]), (-1,[459, 12]), (-1,[59, 124]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (-1,[578, 49]), (1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [[(-1,[157, 489]), (1,[178, 459]), (-1,[578, 149]), (-1,[158, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 9 0 3 6 8
def clause : Clause := [[(-1,[36, 589]), (-1,[368, 59]), (-1,[68, 359]), (1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 9 2 3 5 7
def clause : Clause := [[(1,[235, 179]), (-1,[357, 129]), (-1,[257, 139]), (-1,[237, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 8 0 2 5 9
def clause : Clause := [[(1,[25, 689]), (-1,[259, 68]), (-1,[59, 268]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (3,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (1,[35, 346]), (-1,[36, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(1,[147, 489]), (-1,[148, 479]), (-1,[149, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(-1,[26, 568]), (1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(1,[147, 789]), (-1,[478, 179]), (-1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 6 3 5 8 9
def clause : Clause := [[(-1,[358, 69]), (-1,[589, 36]), (1,[389, 56]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(-1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 8 4 1 7 9
def clause : Clause := [[(1,[147, 589]), (-1,[179, 458]), (-1,[479, 158]), (-1,[149, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C126

namespace C127
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C127

namespace C128
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C126.terms (by
      have h := p.upper_area.1
      norm_num [C126.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C127.terms (by
      have h := p.upper_area.2
      norm_num [C127.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 76, 68], ⟨368, false, (48303/125000)⟩⟩, ⟨.polynomial 1, [3, 42, 39], ⟨157, false, (42437/125000)⟩⟩, ⟨.polynomial 2, [3, 43, 37], ⟨579, false, (120919/500000)⟩⟩, ⟨.polynomial 3, [88, 75, 83, 81, 27], ⟨39, true, (9161/31250)⟩⟩, ⟨.polynomial 4, [82, 74, 81, 76, 21], ⟨15, true, (54689/500000)⟩⟩, ⟨.polynomial 5, [83, 73, 81, 78, 23], ⟨56, true, (494/3125)⟩⟩, ⟨.polynomial 6, [87, 63, 86, 64, 30], ⟨289, true, (150417/1000000)⟩⟩, ⟨.polynomial 7, [70, 59, 68, 63, 16], ⟨246, true, (24941/200000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (24941/200000)⟩, ⟨289, true, (150417/1000000)⟩, ⟨56, true, (494/3125)⟩, ⟨15, true, (54689/500000)⟩, ⟨39, true, (9161/31250)⟩, ⟨579, false, (120919/500000)⟩, ⟨157, false, (42437/125000)⟩, ⟨368, false, (48303/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 57, 83, 59, 29], ⟨358, true, (31589/250000)⟩⟩, ⟨.polynomial 9, [84, 54, 5, 0, 29], ⟨389, true, (132399/1000000)⟩⟩, ⟨.polynomial 10, [89, 50, 84, 59, 18], ⟨48, true, (105467/1000000)⟩⟩, ⟨.polynomial 11, [75, 49, 74, 52, 13], ⟨247, true, (34547/250000)⟩⟩, ⟨.polynomial 12, [76, 49, 75, 51, 14], ⟨249, true, (157907/500000)⟩⟩, ⟨.polynomial 13, [63, 53, 62, 56, 21], ⟨148, true, (33413/250000)⟩⟩, ⟨.polynomial 14, [65, 51, 64, 53, 16], ⟨349, true, (275341/1000000)⟩⟩, ⟨.polynomial 15, [64, 54, 0, 55, 23], ⟨489, true, (3933/40000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (3933/40000)⟩, ⟨349, true, (275341/1000000)⟩, ⟨148, true, (33413/250000)⟩, ⟨249, true, (157907/500000)⟩, ⟨247, true, (34547/250000)⟩, ⟨48, true, (105467/1000000)⟩, ⟨389, true, (132399/1000000)⟩, ⟨358, true, (31589/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [100, 62, 94, 75, 30], ⟨57, true, (26977/200000)⟩⟩, ⟨.polynomial 17, [95, 56, 89, 68, 21], ⟨45, true, (141103/500000)⟩⟩, ⟨.polynomial 17, [96, 57, 90, 69, 34], ⟨359, true, (298449/1000000)⟩⟩, ⟨.polynomial 18, [97, 51, 14, 0, 25], ⟨59, true, (28001/250000)⟩⟩, ⟨.polynomial 19, [98, 47, 0, 11, 24], ⟨58, true, (284739/1000000)⟩⟩, ⟨.polynomial 20, [81, 67, 80, 69, 35], ⟨157, true, (56539/500000)⟩⟩, ⟨.polynomial 21, [86, 54, 82, 61, 24], ⟨259, true, (231281/1000000)⟩⟩, ⟨.polynomial 22, [65, 55, 62, 57, 25], ⟨569, true, (23181/200000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (23181/200000)⟩, ⟨259, true, (231281/1000000)⟩, ⟨157, true, (56539/500000)⟩, ⟨58, true, (284739/1000000)⟩, ⟨59, true, (28001/250000)⟩, ⟨359, true, (298449/1000000)⟩, ⟨45, true, (141103/500000)⟩, ⟨57, true, (26977/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [101, 67, 19, 74, 30], ⟨14, true, (149523/1000000)⟩⟩, ⟨.polynomial 24, [88, 69, 81, 75, 38], ⟨146, true, (77559/500000)⟩⟩, ⟨.polynomial 25, [91, 58, 80, 74, 37], ⟨139, true, (47741/250000)⟩⟩, ⟨.polynomial 26, [90, 59, 81, 70, 38], ⟨149, true, (150551/1000000)⟩⟩, ⟨.polynomial 27, [78, 6, 76, 66, 30], ⟨137, true, (46457/250000)⟩⟩, ⟨.polynomial 28, [88, 0, 84, 75, 27], ⟨237, true, (31833/250000)⟩⟩, ⟨.polynomial 29, [84, 57, 23, 62, 40], ⟨189, true, (125843/1000000)⟩⟩, ⟨.polynomial 30, [63, 116, 85, 109, 8, 108, 42], ⟨39, true, (322601/1000000)⟩⟩]
def state3 : List Endpoint := [⟨39, true, (322601/1000000)⟩, ⟨189, true, (125843/1000000)⟩, ⟨237, true, (31833/250000)⟩, ⟨137, true, (46457/250000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨139, true, (47741/250000)⟩, ⟨146, true, (77559/500000)⟩, ⟨14, true, (149523/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [8, 117, 84, 110, 9, 108, 49], ⟨256, true, (117043/1000000)⟩⟩, ⟨.polynomial 32, [89, 13, 85, 28, 87, 27, 57], ⟨169, true, (93757/1000000)⟩⟩, ⟨.polynomial 33, [84, 102, 20, 110, 83, 105, 37], ⟨46, true, (94503/1000000)⟩⟩, ⟨.polynomial 34, [81, 115, 94, 3, 5, 15, 49], ⟨79, true, (52329/500000)⟩⟩, ⟨.polynomial 35, [112, 94, 104, 102, 111, 3, 60], ⟨368, true, (61267/500000)⟩⟩, ⟨.polynomial 36, [19, 91, 76, 120, 17, 100, 48], ⟨49, true, (97269/500000)⟩⟩, ⟨.polynomial 37, [81, 90, 70, 30, 77, 94, 38], ⟨256, true, (126863/1000000)⟩⟩, ⟨.polynomial 38, [74, 117, 3, 90, 1, 85, 43], ⟨47, true, (16527/125000)⟩⟩]
def state4 : List Endpoint := [⟨47, true, (16527/125000)⟩, ⟨256, true, (126863/1000000)⟩, ⟨49, true, (97269/500000)⟩, ⟨368, true, (61267/500000)⟩, ⟨79, true, (52329/500000)⟩, ⟨46, true, (94503/1000000)⟩, ⟨169, true, (93757/1000000)⟩, ⟨256, true, (117043/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨47, true, (16527/125000)⟩, ⟨256, true, (126863/1000000)⟩, ⟨368, true, (61267/500000)⟩, ⟨46, true, (94503/1000000)⟩, ⟨169, true, (93757/1000000)⟩, ⟨39, true, (322601/1000000)⟩, ⟨189, true, (125843/1000000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨139, true, (47741/250000)⟩, ⟨146, true, (77559/500000)⟩, ⟨14, true, (149523/1000000)⟩, ⟨259, true, (231281/1000000)⟩, ⟨157, true, (56539/500000)⟩, ⟨58, true, (284739/1000000)⟩, ⟨59, true, (28001/250000)⟩, ⟨359, true, (298449/1000000)⟩, ⟨57, true, (26977/200000)⟩, ⟨489, true, (3933/40000)⟩, ⟨349, true, (275341/1000000)⟩, ⟨148, true, (33413/250000)⟩, ⟨249, true, (157907/500000)⟩, ⟨247, true, (34547/250000)⟩, ⟨48, true, (105467/1000000)⟩, ⟨389, true, (132399/1000000)⟩, ⟨358, true, (31589/250000)⟩, ⟨56, true, (494/3125)⟩, ⟨15, true, (54689/500000)⟩, ⟨579, false, (120919/500000)⟩, ⟨368, false, (48303/125000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (145943/200000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨347, false, (153111631761/313750000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨245, false, (170033556087/250000000000)⟩, ⟨235, false, (83857/125000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 5, 6, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 79, 80, 81, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 111, 115, 116, 117, 118, 120, 121, 122, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [51, 70, 59, 67, 7, 65, 32], ⟨147, true, (4817/50000)⟩⟩, ⟨.polynomial 40, [80, 0, 66, 79, 77, 70, 31], ⟨237, true, (223937/1000000)⟩⟩, ⟨.polynomial 41, [78, 21, 56, 80, 77, 1, 32], ⟨278, true, (32723/200000)⟩⟩, ⟨.polynomial 42, [69, 2, 59, 72, 68, 12, 33], ⟨367, true, (162577/1000000)⟩⟩, ⟨.polynomial 43, [92, 64, 28, 4, 89, 67, 45], ⟨347, true, (62199/500000)⟩⟩, ⟨.polynomial 44, [93, 64, 19, 0, 10, 68, 37], ⟨47, true, (9291/62500)⟩⟩, ⟨.polynomial 45, [73, 65, 63, 1, 14, 69, 38], ⟨147, true, (100483/1000000)⟩⟩, ⟨.polynomial 46, [95, 14, 33, 25, 94, 68, 41], ⟨49, true, (244831/1000000)⟩⟩]
def state5 : List Endpoint := [⟨49, true, (244831/1000000)⟩, ⟨147, true, (100483/1000000)⟩, ⟨47, true, (9291/62500)⟩, ⟨347, true, (62199/500000)⟩, ⟨367, true, (162577/1000000)⟩, ⟨278, true, (32723/200000)⟩, ⟨237, true, (223937/1000000)⟩, ⟨147, true, (4817/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [24, 25, 62, 0, 21, 67, 37], ⟨78, true, (2283/15625)⟩⟩, ⟨.polynomial 48, [21, 26, 63, 16, 67, 68, 38], ⟨178, true, (119359/1000000)⟩⟩, ⟨.polynomial 49, [96, 68, 12, 36, 91, 77, 53], ⟨156, true, (91/625)⟩⟩, ⟨.polynomial 50, [97, 63, 13, 25, 92, 26, 54], ⟨569, true, (3681/31250)⟩⟩, ⟨.polynomial 51, [77, 85, 88, 20, 10, 69, 52], ⟨179, true, (48097/500000)⟩⟩, ⟨.polynomial 52, [24, 94, 27, 85, 102, 68, 62], ⟨689, true, (159081/1000000)⟩⟩, ⟨.polynomial 53, [81, 95, 40, 16, 101, 69, 59], ⟨168, true, (155859/1000000)⟩⟩, ⟨.polynomial 54, [108, 3, 94, 95, 103, 86, 64], ⟨369, true, (147019/1000000)⟩⟩]
def state6 : List Endpoint := [⟨369, true, (147019/1000000)⟩, ⟨168, true, (155859/1000000)⟩, ⟨689, true, (159081/1000000)⟩, ⟨179, true, (48097/500000)⟩, ⟨569, true, (3681/31250)⟩, ⟨156, true, (91/625)⟩, ⟨178, true, (119359/1000000)⟩, ⟨78, true, (2283/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [86, 3, 83, 75, 85, 69, 46], ⟨379, true, (47979/250000)⟩⟩, ⟨.polynomial 56, [105, 23, 43, 40, 104, 69, 51], ⟨89, true, (4141/20000)⟩⟩, ⟨.polynomial 57, [104, 100, 14], ⟨37, true, (348577/1000000)⟩⟩, ⟨.polynomial 58, [105, 100, 21], ⟨38, true, (154267/500000)⟩⟩, ⟨.polynomial 59, [106, 100, 4], ⟨39, true, (333019/1000000)⟩⟩, ⟨.polynomial 60, [15, 37, 84], ⟨45, true, (376541/1000000)⟩⟩, ⟨.polynomial 61, [38, 13, 76], ⟨58, true, (373997/1000000)⟩⟩, ⟨.polynomial 62, [21, 99, 88], ⟨235, true, (409937/1000000)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (409937/1000000)⟩, ⟨58, true, (373997/1000000)⟩, ⟨45, true, (376541/1000000)⟩, ⟨39, true, (333019/1000000)⟩, ⟨38, true, (154267/500000)⟩, ⟨37, true, (348577/1000000)⟩, ⟨89, true, (4141/20000)⟩, ⟨379, true, (47979/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [45, 100, 87], ⟨245, true, (81047/250000)⟩⟩, ⟨.polynomial 64, [26, 99, 14], ⟨125, true, (365463/1000000)⟩⟩, ⟨.polynomial 65, [102, 23, 80], ⟨258, true, (69923/200000)⟩⟩, ⟨.polynomial 66, [101, 99, 12], ⟨128, true, (341859/1000000)⟩⟩, ⟨.polynomial 67, [102, 99, 32], ⟨129, true, (279757/1000000)⟩⟩, ⟨.polynomial 68, [94, 12, 82], ⟨359, true, (94479/250000)⟩⟩, ⟨.polynomial 69, [42, 84, 20], ⟨158, true, (325437/1000000)⟩⟩, ⟨.polynomial 70, [7, 70], ⟨234, true, (137393/1000000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (137393/1000000)⟩, ⟨158, true, (325437/1000000)⟩, ⟨359, true, (94479/250000)⟩, ⟨129, true, (279757/1000000)⟩, ⟨128, true, (341859/1000000)⟩, ⟨258, true, (69923/200000)⟩, ⟨125, true, (365463/1000000)⟩, ⟨245, true, (81047/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨234, true, (137393/1000000)⟩, ⟨158, true, (325437/1000000)⟩, ⟨359, true, (94479/250000)⟩, ⟨129, true, (279757/1000000)⟩, ⟨128, true, (341859/1000000)⟩, ⟨258, true, (69923/200000)⟩, ⟨125, true, (365463/1000000)⟩, ⟨245, true, (81047/250000)⟩, ⟨235, true, (409937/1000000)⟩, ⟨58, true, (373997/1000000)⟩, ⟨45, true, (376541/1000000)⟩, ⟨39, true, (333019/1000000)⟩, ⟨38, true, (154267/500000)⟩, ⟨37, true, (348577/1000000)⟩, ⟨89, true, (4141/20000)⟩, ⟨379, true, (47979/250000)⟩, ⟨369, true, (147019/1000000)⟩, ⟨689, true, (159081/1000000)⟩, ⟨147, true, (100483/1000000)⟩, ⟨47, true, (9291/62500)⟩, ⟨237, true, (223937/1000000)⟩, ⟨256, true, (126863/1000000)⟩, ⟨46, true, (94503/1000000)⟩, ⟨189, true, (125843/1000000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨139, true, (47741/250000)⟩, ⟨14, true, (149523/1000000)⟩, ⟨59, true, (28001/250000)⟩, ⟨57, true, (26977/200000)⟩, ⟨349, true, (275341/1000000)⟩, ⟨148, true, (33413/250000)⟩, ⟨249, true, (157907/500000)⟩, ⟨48, true, (105467/1000000)⟩, ⟨358, true, (31589/250000)⟩, ⟨56, true, (494/3125)⟩, ⟨15, true, (54689/500000)⟩, ⟨579, false, (120919/500000)⟩, ⟨368, false, (48303/125000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (145943/200000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨347, false, (153111631761/313750000000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨235, false, (83857/125000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨13, false, (159279417219/250000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨28, false, (6212862220097/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18922940851/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 25, 26, 30, 33, 35, 38, 39, 40, 42, 46, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 89, 91, 94, 95, 96, 97, 99, 100, 101, 102, 103, 106, 108, 109, 110, 112, 113, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [70, 44], ⟨137, true, (248149/1000000)⟩⟩, ⟨.polynomial 72, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 73, [], ⟨238, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [60, 24, 37, 89, 88, 8], ⟨268, true, (49209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [61, 25, 38, 90, 83, 7, 66], ⟨169, true, (67893/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [61, 1, 83, 91, 3, 2], ⟨236, false, (208001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 2, 84, 92, 32, 82, 36], ⟨146, true, (98521/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 79, 84, 93, 90, 15, 9], ⟨356, true, (217683/500000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (217683/500000)⟩, ⟨146, true, (98521/500000)⟩, ⟨236, false, (208001/1000000)⟩, ⟨169, true, (67893/500000)⟩, ⟨268, true, (49209/500000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨137, true, (248149/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 80, 85, 94, 21, 28, 23], ⟨367, true, (44611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 81, 86, 95, 37, 83, 69], ⟨567, true, (12489/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [65, 82, 87, 96, 19, 15, 69], ⟨568, true, (76583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [64, 3, 45, 92, 65, 21], ⟨46, false, (136821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [65, 4, 46, 93, 65], ⟨56, false, (84833/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [66, 5, 47, 94, 25, 46], ⟨368, true, (168349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 80, 94, 95, 46, 83, 44], ⟨468, true, (100753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [66, 1, 93, 96, 98, 24], ⟨56, true, (86757/500000)⟩⟩]
def state10 : List Endpoint := [⟨56, true, (86757/500000)⟩, ⟨468, true, (100753/1000000)⟩, ⟨368, true, (168349/1000000)⟩, ⟨56, false, (84833/250000)⟩, ⟨46, false, (136821/500000)⟩, ⟨568, true, (76583/250000)⟩, ⟨567, true, (12489/125000)⟩, ⟨367, true, (44611/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [67, 2, 94, 97, 73, 24, 21], ⟨256, false, (342393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 3, 95, 98, 70, 50], ⟨356, false, (22609/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 4, 96, 99, 53, 86, 19], ⟨156, true, (203569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [70, 5, 97, 100, 46, 21, 78], ⟨569, true, (182337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [68, 87, 94, 40, 108, 73], ⟨37, false, (61423/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [69, 88, 95, 41, 105, 32, 48], ⟨79, true, (165793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [70, 89, 96, 42, 28, 90], ⟨157, true, (23249/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [71, 90, 97, 43, 26, 48, 85], ⟨179, true, (13247/100000)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (13247/100000)⟩, ⟨157, true, (23249/200000)⟩, ⟨79, true, (165793/1000000)⟩, ⟨37, false, (61423/100000)⟩, ⟨569, true, (182337/1000000)⟩, ⟨156, true, (203569/1000000)⟩, ⟨356, false, (22609/40000)⟩, ⟨256, false, (342393/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 19, 96, 97, 100, 55], ⟨246, true, (26581/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [71, 20, 97, 98, 25, 95, 54], ⟨346, true, (214611/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [72, 21, 98, 99, 73, 88], ⟨156, false, (543057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [70, 4, 26, 94, 96, 91, 57], ⟨478, true, (97357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 18, 19, 95, 111, 12], ⟨57, true, (18903/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 19, 20, 96, 41, 78, 107], ⟨78, false, (497767/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, true⟩, [12, 20, 21, 97, 78, 24], ⟨237, false, (119029/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [13, 21, 22, 98, 101, 70, 24], ⟨147, false, (28731/125000)⟩⟩]
def state12 : List Endpoint := [⟨147, false, (28731/125000)⟩, ⟨237, false, (119029/250000)⟩, ⟨78, false, (497767/1000000)⟩, ⟨57, true, (18903/125000)⟩, ⟨478, true, (97357/1000000)⟩, ⟨156, false, (543057/1000000)⟩, ⟨346, true, (214611/1000000)⟩, ⟨246, true, (26581/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 22, 23, 99, 100, 13], ⟨157, true, (117117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [15, 23, 24, 100, 35, 13], ⟨579, true, (96803/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [73, 1, 52, 99, 41, 110], ⟨247, true, (75401/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [74, 2, 53, 100, 110, 40, 39], ⟨278, true, (18611/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [74, 2, 99, 101, 58, 20, 113], ⟨67, true, (110841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [75, 3, 100, 102, 69, 46, 51], ⟨78, true, (185919/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [76, 4, 101, 103, 13, 59, 110], ⟨267, true, (109389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [77, 5, 102, 104, 109, 107, 64], ⟨137, true, (7911/25000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (7911/25000)⟩, ⟨267, true, (109389/1000000)⟩, ⟨78, true, (185919/1000000)⟩, ⟨67, true, (110841/1000000)⟩, ⟨278, true, (18611/100000)⟩, ⟨247, true, (75401/500000)⟩, ⟨579, true, (96803/1000000)⟩, ⟨157, true, (117117/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨137, true, (7911/25000)⟩, ⟨267, true, (109389/1000000)⟩, ⟨78, true, (185919/1000000)⟩, ⟨67, true, (110841/1000000)⟩, ⟨278, true, (18611/100000)⟩, ⟨247, true, (75401/500000)⟩, ⟨579, true, (96803/1000000)⟩, ⟨157, true, (117117/1000000)⟩, ⟨147, false, (28731/125000)⟩, ⟨237, false, (119029/250000)⟩, ⟨78, false, (497767/1000000)⟩, ⟨57, true, (18903/125000)⟩, ⟨478, true, (97357/1000000)⟩, ⟨156, false, (543057/1000000)⟩, ⟨346, true, (214611/1000000)⟩, ⟨179, true, (13247/100000)⟩, ⟨79, true, (165793/1000000)⟩, ⟨37, false, (61423/100000)⟩, ⟨156, true, (203569/1000000)⟩, ⟨356, false, (22609/40000)⟩, ⟨256, false, (342393/1000000)⟩, ⟨468, true, (100753/1000000)⟩, ⟨368, true, (168349/1000000)⟩, ⟨56, false, (84833/250000)⟩, ⟨46, false, (136821/500000)⟩, ⟨568, true, (76583/250000)⟩, ⟨567, true, (12489/125000)⟩, ⟨356, true, (217683/500000)⟩, ⟨146, true, (98521/500000)⟩, ⟨236, false, (208001/1000000)⟩, ⟨169, true, (67893/500000)⟩, ⟨158, true, (325437/1000000)⟩, ⟨359, true, (94479/250000)⟩, ⟨235, true, (409937/1000000)⟩, ⟨379, true, (47979/250000)⟩, ⟨369, true, (147019/1000000)⟩, ⟨689, true, (159081/1000000)⟩, ⟨147, true, (100483/1000000)⟩, ⟨47, true, (9291/62500)⟩, ⟨256, true, (126863/1000000)⟩, ⟨46, true, (94503/1000000)⟩, ⟨189, true, (125843/1000000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨148, true, (33413/250000)⟩, ⟨15, true, (54689/500000)⟩, ⟨579, false, (120919/500000)⟩, ⟨368, false, (48303/125000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (145943/200000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨345, false, (838905717/1600000000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨345, true, (66151/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 41, 42, 48, 55, 56, 57, 58, 59, 61, 62, 63, 64, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 93, 94, 95, 97, 98, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [47, 6, 66, 68, 14, 27, 35], ⟨367, true, (224991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [48, 7, 67, 69, 29, 19, 31], ⟨167, true, (164379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [49, 8, 68, 70, 45, 33, 43], ⟨178, true, (42749/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [50, 9, 69, 71, 24, 28, 39], ⟨678, true, (158119/1000000)⟩⟩, ⟨.polynomial 74, [36, 63], ⟨59, true, (61907/500000)⟩⟩, ⟨.polynomial 75, [82, 59], ⟨249, true, (346599/1000000)⟩⟩, ⟨.polynomial 76, [9, 32], ⟨35, true, (717603/1000000)⟩⟩, ⟨.polynomial 77, [88, 47, 21], ⟨34, true, (201057/500000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (201057/500000)⟩, ⟨35, true, (717603/1000000)⟩, ⟨249, true, (346599/1000000)⟩, ⟨59, true, (61907/500000)⟩, ⟨678, true, (158119/1000000)⟩, ⟨178, true, (42749/250000)⟩, ⟨167, true, (164379/1000000)⟩, ⟨367, true, (224991/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [89, 11, 7], ⟨37, true, (13401/31250)⟩⟩, ⟨.polynomial 0, [90, 87, 31], ⟨38, true, (354349/1000000)⟩⟩, ⟨.polynomial 79, [48, 21, 78], ⟨45, true, (4911/12500)⟩⟩, ⟨.polynomial 80, [22, 13, 75], ⟨58, true, (430143/1000000)⟩⟩, ⟨.polynomial 81, [17, 88, 80], ⟨245, true, (168401/500000)⟩⟩, ⟨.polynomial 82, [52, 88, 31], ⟨125, true, (52929/125000)⟩⟩, ⟨.polynomial 83, [90, 18, 78], ⟨258, true, (37211/100000)⟩⟩, ⟨.polynomial 84, [90, 16, 13], ⟨127, true, (22923/62500)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (22923/62500)⟩, ⟨258, true, (37211/100000)⟩, ⟨125, true, (52929/125000)⟩, ⟨245, true, (168401/500000)⟩, ⟨58, true, (430143/1000000)⟩, ⟨45, true, (4911/12500)⟩, ⟨38, true, (354349/1000000)⟩, ⟨37, true, (13401/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [91, 90, 46], ⟨129, true, (160893/500000)⟩⟩, ⟨.polynomial 86, [87, 17, 24], ⟨135, true, (526557/1000000)⟩⟩, ⟨.polynomial 87, [88, 52, 24], ⟨359, true, (381719/1000000)⟩⟩, ⟨.polynomial 1, [87, 56, 26], ⟨145, true, (1553/5000)⟩⟩, ⟨.polynomial 2, [88, 86, 26], ⟨459, true, (282803/1000000)⟩⟩, ⟨.polynomial 88, [28, 85, 18], ⟨158, true, (381113/1000000)⟩⟩, ⟨.polynomial 89, [48, 86, 18], ⟨568, true, (351031/1000000)⟩⟩, ⟨.polynomial 90, [87, 29, 86], ⟨589, true, (282803/1000000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (282803/1000000)⟩, ⟨568, true, (351031/1000000)⟩, ⟨158, true, (381113/1000000)⟩, ⟨459, true, (282803/1000000)⟩, ⟨145, true, (1553/5000)⟩, ⟨359, true, (381719/1000000)⟩, ⟨135, true, (526557/1000000)⟩, ⟨129, true, (160893/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 91, [16, 68, 106, 13, 83], ⟨14, true, (35403/200000)⟩⟩, ⟨.polynomial 4, [18, 104, 107, 20, 82], ⟨15, true, (122423/1000000)⟩⟩, ⟨.polynomial 5, [19, 104, 107, 14, 84], ⟨56, true, (186471/1000000)⟩⟩, ⟨.polynomial 7, [104, 101, 21, 102, 81], ⟨246, true, (137909/1000000)⟩⟩, ⟨.polynomial 92, [20, 55, 109, 101, 87], ⟨346, true, (10797/50000)⟩⟩, ⟨.polynomial 8, [22, 100, 19, 102, 89], ⟨358, true, (28301/200000)⟩⟩, ⟨.polynomial 13, [102, 97, 101, 10, 83], ⟨148, true, (139257/1000000)⟩⟩, ⟨.polynomial 14, [104, 73, 103, 10, 79], ⟨349, true, (18329/62500)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (18329/62500)⟩, ⟨148, true, (139257/1000000)⟩, ⟨358, true, (28301/200000)⟩, ⟨346, true, (10797/50000)⟩, ⟨246, true, (137909/1000000)⟩, ⟨56, true, (186471/1000000)⟩, ⟨15, true, (122423/1000000)⟩, ⟨14, true, (35403/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨349, true, (18329/62500)⟩, ⟨148, true, (139257/1000000)⟩, ⟨358, true, (28301/200000)⟩, ⟨346, true, (10797/50000)⟩, ⟨246, true, (137909/1000000)⟩, ⟨56, true, (186471/1000000)⟩, ⟨15, true, (122423/1000000)⟩, ⟨14, true, (35403/200000)⟩, ⟨589, true, (282803/1000000)⟩, ⟨568, true, (351031/1000000)⟩, ⟨158, true, (381113/1000000)⟩, ⟨459, true, (282803/1000000)⟩, ⟨145, true, (1553/5000)⟩, ⟨359, true, (381719/1000000)⟩, ⟨135, true, (526557/1000000)⟩, ⟨129, true, (160893/500000)⟩, ⟨127, true, (22923/62500)⟩, ⟨258, true, (37211/100000)⟩, ⟨125, true, (52929/125000)⟩, ⟨245, true, (168401/500000)⟩, ⟨58, true, (430143/1000000)⟩, ⟨45, true, (4911/12500)⟩, ⟨38, true, (354349/1000000)⟩, ⟨37, true, (13401/31250)⟩, ⟨35, true, (717603/1000000)⟩, ⟨178, true, (42749/250000)⟩, ⟨137, true, (7911/25000)⟩, ⟨147, false, (28731/125000)⟩, ⟨237, false, (119029/250000)⟩, ⟨78, false, (497767/1000000)⟩, ⟨478, true, (97357/1000000)⟩, ⟨156, false, (543057/1000000)⟩, ⟨179, true, (13247/100000)⟩, ⟨79, true, (165793/1000000)⟩, ⟨37, false, (61423/100000)⟩, ⟨356, false, (22609/40000)⟩, ⟨256, false, (342393/1000000)⟩, ⟨56, false, (84833/250000)⟩, ⟨46, false, (136821/500000)⟩, ⟨567, true, (12489/125000)⟩, ⟨356, true, (217683/500000)⟩, ⟨236, false, (208001/1000000)⟩, ⟨235, true, (409937/1000000)⟩, ⟨47, true, (9291/62500)⟩, ⟨256, true, (126863/1000000)⟩, ⟨149, true, (150551/1000000)⟩, ⟨579, false, (120919/500000)⟩, ⟨368, false, (48303/125000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (145943/200000)⟩, ⟨358, false, (100436271/200000000)⟩, ⟨135, false, (433849/500000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨39, false, (4550155286051/5500000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 32, 40, 41, 42, 44, 45, 47, 48, 49, 51, 52, 55, 56, 58, 59, 61, 65, 70, 71, 74, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [1, 65, 45, 30, 27], ⟨489, true, (60057/500000)⟩⟩, ⟨.polynomial 94, [25, 67, 22, 3, 57], ⟨345, true, (141963/1000000)⟩⟩, ⟨.polynomial 95, [26, 41, 7, 71, 37], ⟨57, true, (19691/125000)⟩⟩, ⟨.polynomial 96, [24, 67, 9, 14, 52], ⟨59, true, (135413/1000000)⟩⟩, ⟨.polynomial 21, [23, 68, 22, 15, 53], ⟨259, true, (287481/1000000)⟩⟩, ⟨.polynomial 97, [86, 14, 81, 49, 42], ⟨268, true, (5239/40000)⟩⟩, ⟨.polynomial 98, [85, 15, 82, 46, 53], ⟨56, true, (9463/50000)⟩⟩, ⟨.polynomial 98, [86, 16, 83, 47, 44], ⟨368, true, (107763/500000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (107763/500000)⟩, ⟨56, true, (9463/50000)⟩, ⟨268, true, (5239/40000)⟩, ⟨259, true, (287481/1000000)⟩, ⟨59, true, (135413/1000000)⟩, ⟨57, true, (19691/125000)⟩, ⟨345, true, (141963/1000000)⟩, ⟨489, true, (60057/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [52, 76, 81, 48, 39], ⟨236, true, (96283/1000000)⟩⟩, ⟨.polynomial 99, [53, 77, 82, 49, 50], ⟨156, true, (12569/50000)⟩⟩, ⟨.polynomial 28, [84, 36, 26, 79, 38], ⟨157, true, (133451/1000000)⟩⟩, ⟨.polynomial 100, [78, 43, 76, 0, 57], ⟨147, true, (102261/1000000)⟩⟩, ⟨.polynomial 100, [79, 44, 77, 1, 39], ⟨579, true, (21519/200000)⟩⟩, ⟨.polynomial 101, [43, 45, 78, 38, 40], ⟨789, true, (62649/500000)⟩⟩, ⟨.polynomial 102, [36, 80, 34, 84, 66], ⟨48, true, (145281/1000000)⟩⟩, ⟨.polynomial 30, [79, 98, 30, 39, 10, 95, 70], ⟨39, true, (386647/1000000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (386647/1000000)⟩, ⟨48, true, (145281/1000000)⟩, ⟨789, true, (62649/500000)⟩, ⟨579, true, (21519/200000)⟩, ⟨147, true, (102261/1000000)⟩, ⟨157, true, (133451/1000000)⟩, ⟨156, true, (12569/50000)⟩, ⟨236, true, (96283/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [80, 97, 31, 9, 11, 94, 71], ⟨69, true, (116423/1000000)⟩⟩, ⟨.polynomial 104, [15, 93, 83, 96, 87, 10, 55], ⟨358, true, (9011/62500)⟩⟩, ⟨.polynomial 33, [89, 94, 19, 97, 88, 96, 68], ⟨46, true, (95259/1000000)⟩⟩, ⟨.polynomial 105, [1, 2, 27, 98, 32, 95, 56], ⟨389, true, (23159/100000)⟩⟩, ⟨.polynomial 106, [86, 43, 2, 63, 90, 17, 49], ⟨345, true, (152609/1000000)⟩⟩, ⟨.polynomial 36, [42, 36, 32, 103, 17, 96, 76], ⟨49, true, (266831/1000000)⟩⟩, ⟨.polynomial 107, [46, 94, 35, 103, 18, 13, 79], ⟨256, true, (69669/500000)⟩⟩, ⟨.polynomial 108, [37, 95, 87, 14, 36, 96, 59], ⟨139, true, (34107/125000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (34107/125000)⟩, ⟨256, true, (69669/500000)⟩, ⟨49, true, (266831/1000000)⟩, ⟨345, true, (152609/1000000)⟩, ⟨389, true, (23159/100000)⟩, ⟨46, true, (95259/1000000)⟩, ⟨358, true, (9011/62500)⟩, ⟨69, true, (116423/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [36, 96, 88, 28, 35, 97, 60], ⟨149, true, (198637/1000000)⟩⟩, ⟨.polynomial 109, [35, 97, 33, 98, 89, 19, 61], ⟨189, true, (107953/500000)⟩⟩, ⟨.polynomial 38, [91, 50, 59, 5, 4, 95, 77], ⟨47, true, (20017/125000)⟩⟩, ⟨.polynomial 110, [102, 96, 15, 69, 43, 6, 80], ⟨247, true, (33321/200000)⟩⟩, ⟨.polynomial 111, [103, 41, 3, 70, 43, 7, 81], ⟨249, true, (371207/1000000)⟩⟩, ⟨.polynomial 39, [61, 8, 94, 43, 4, 98, 80], ⟨147, true, (120127/1000000)⟩⟩, ⟨.polynomial 112, [94, 21, 45, 70, 25, 98, 85], ⟨369, true, (53137/250000)⟩⟩, ⟨.polynomial 40, [73, 1, 100, 106, 105, 102, 80], ⟨237, true, (266499/1000000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (266499/1000000)⟩, ⟨369, true, (53137/250000)⟩, ⟨147, true, (120127/1000000)⟩, ⟨249, true, (371207/1000000)⟩, ⟨247, true, (33321/200000)⟩, ⟨47, true, (20017/125000)⟩, ⟨189, true, (107953/500000)⟩, ⟨149, true, (198637/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [106, 33, 95, 107, 49, 2, 81], ⟨278, true, (198521/1000000)⟩⟩, ⟨.polynomial 43, [57, 63, 15, 6, 55, 100, 89], ⟨347, true, (146111/1000000)⟩⟩, ⟨.polynomial 44, [58, 99, 30, 0, 18, 101, 85], ⟨47, true, (167847/1000000)⟩⟩, ⟨.polynomial 113, [41, 100, 99, 0, 112, 102, 62], ⟨59, true, (38769/250000)⟩⟩, ⟨.polynomial 114, [54, 101, 100, 8, 51, 103, 63], ⟨259, true, (368937/1000000)⟩⟩, ⟨.polynomial 45, [51, 102, 101, 3, 13, 104, 88], ⟨147, true, (15063/125000)⟩⟩, ⟨.polynomial 46, [62, 13, 44, 38, 118, 49, 91], ⟨49, true, (59317/200000)⟩⟩, ⟨.polynomial 47, [36, 38, 102, 0, 59, 104, 87], ⟨78, true, (40439/200000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (40439/200000)⟩, ⟨49, true, (59317/200000)⟩, ⟨147, true, (15063/125000)⟩, ⟨259, true, (368937/1000000)⟩, ⟨59, true, (38769/250000)⟩, ⟨47, true, (167847/1000000)⟩, ⟨347, true, (146111/1000000)⟩, ⟨278, true, (198521/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨78, true, (40439/200000)⟩, ⟨147, true, (15063/125000)⟩, ⟨259, true, (368937/1000000)⟩, ⟨59, true, (38769/250000)⟩, ⟨47, true, (167847/1000000)⟩, ⟨278, true, (198521/1000000)⟩, ⟨237, true, (266499/1000000)⟩, ⟨369, true, (53137/250000)⟩, ⟨249, true, (371207/1000000)⟩, ⟨189, true, (107953/500000)⟩, ⟨149, true, (198637/1000000)⟩, ⟨139, true, (34107/125000)⟩, ⟨256, true, (69669/500000)⟩, ⟨345, true, (152609/1000000)⟩, ⟨389, true, (23159/100000)⟩, ⟨46, true, (95259/1000000)⟩, ⟨358, true, (9011/62500)⟩, ⟨69, true, (116423/1000000)⟩, ⟨48, true, (145281/1000000)⟩, ⟨789, true, (62649/500000)⟩, ⟨579, true, (21519/200000)⟩, ⟨157, true, (133451/1000000)⟩, ⟨156, true, (12569/50000)⟩, ⟨368, true, (107763/500000)⟩, ⟨56, true, (9463/50000)⟩, ⟨268, true, (5239/40000)⟩, ⟨57, true, (19691/125000)⟩, ⟨148, true, (139257/1000000)⟩, ⟨346, true, (10797/50000)⟩, ⟨15, true, (122423/1000000)⟩, ⟨14, true, (35403/200000)⟩, ⟨568, true, (351031/1000000)⟩, ⟨158, true, (381113/1000000)⟩, ⟨135, true, (526557/1000000)⟩, ⟨129, true, (160893/500000)⟩, ⟨37, true, (13401/31250)⟩, ⟨35, true, (717603/1000000)⟩, ⟨178, true, (42749/250000)⟩, ⟨137, true, (7911/25000)⟩, ⟨147, false, (28731/125000)⟩, ⟨156, false, (543057/1000000)⟩, ⟨179, true, (13247/100000)⟩, ⟨37, false, (61423/100000)⟩, ⟨356, false, (22609/40000)⟩, ⟨356, true, (217683/500000)⟩, ⟨236, false, (208001/1000000)⟩, ⟨368, false, (48303/125000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨359, false, (145943/200000)⟩, ⟨135, false, (433849/500000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 37, 41, 43, 46, 47, 49, 50, 54, 55, 63, 64, 65, 66, 67, 71, 72, 74, 75, 80, 81, 87, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 115, [41, 62, 61, 32, 10, 59, 39], ⟨589, true, (11527/40000)⟩⟩, ⟨.polynomial 53, [34, 73, 30, 24, 77, 32, 56], ⟨168, true, (39943/200000)⟩⟩, ⟨.polynomial 116, [62, 27, 36, 33, 4, 0, 54], ⟨689, true, (601/2500)⟩⟩, ⟨.polynomial 55, [16, 44, 36, 64, 70, 23, 51], ⟨379, true, (57203/250000)⟩⟩, ⟨.polynomial 56, [40, 13, 33, 18, 80, 3, 54], ⟨89, true, (303893/1000000)⟩⟩, ⟨.polynomial 117, [82, 29, 17], ⟨25, true, (210799/500000)⟩⟩, ⟨.polynomial 118, [83, 23, 74], ⟨29, true, (302423/1000000)⟩⟩, ⟨.polynomial 119, [82, 22, 35], ⟨34, true, (404199/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (404199/1000000)⟩, ⟨29, true, (302423/1000000)⟩, ⟨25, true, (210799/500000)⟩, ⟨89, true, (303893/1000000)⟩, ⟨379, true, (57203/250000)⟩, ⟨689, true, (601/2500)⟩, ⟨168, true, (39943/200000)⟩, ⟨589, true, (11527/40000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 120, [83, 32, 52], ⟨35, true, (358813/500000)⟩⟩, ⟨.polynomial 58, [84, 81, 32], ⟨38, true, (200763/500000)⟩⟩, ⟨.polynomial 59, [85, 27, 17], ⟨39, true, (421971/1000000)⟩⟩, ⟨.polynomial 61, [37, 11, 70], ⟨58, true, (452723/1000000)⟩⟩, ⟨.polynomial 121, [57, 24, 55], ⟨235, false, (19809/31250)⟩⟩, ⟨.polynomial 62, [19, 83, 78], ⟨235, true, (452499/1000000)⟩⟩, ⟨.polynomial 64, [26, 83, 36], ⟨125, true, (241859/500000)⟩⟩, ⟨.polynomial 65, [85, 20, 74], ⟨258, true, (384521/1000000)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (384521/1000000)⟩, ⟨125, true, (241859/500000)⟩, ⟨235, true, (452499/1000000)⟩, ⟨235, false, (19809/31250)⟩, ⟨58, true, (452723/1000000)⟩, ⟨39, true, (421971/1000000)⟩, ⟨38, true, (200763/500000)⟩, ⟨35, true, (358813/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 122, [81, 54, 37], ⟨135, true, (542891/1000000)⟩⟩, ⟨.polynomial 68, [82, 13, 37], ⟨359, true, (429407/1000000)⟩⟩, ⟨.polynomial 123, [81, 19, 39], ⟨145, true, (69391/200000)⟩⟩, ⟨.polynomial 69, [40, 78, 56], ⟨158, true, (397447/1000000)⟩⟩, ⟨.polynomial 124, [79, 40, 39], ⟨589, true, (325893/1000000)⟩⟩, ⟨.polynomial 125, [11, 63], ⟨378, true, (160441/1000000)⟩⟩, ⟨.polynomial 126, [3], ⟨134, false, (130609/200000)⟩⟩, ⟨.polynomial 127, [36], ⟨135, false, (847391/1000000)⟩⟩]
def state25 : List Endpoint := [⟨135, false, (847391/1000000)⟩, ⟨134, false, (130609/200000)⟩, ⟨378, true, (160441/1000000)⟩, ⟨589, true, (325893/1000000)⟩, ⟨158, true, (397447/1000000)⟩, ⟨145, true, (69391/200000)⟩, ⟨359, true, (429407/1000000)⟩, ⟨135, true, (542891/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 127, [7], ⟨345, false, (457109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [83, 37, 49, 102, 98, 59, 85], ⟨169, true, (155753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [83, 94, 43, 103, 17, 12, 8], ⟨356, true, (96349/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [84, 95, 44, 104, 62, 33, 23], ⟨367, true, (269609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [85, 96, 45, 105, 16, 12, 7], ⟨568, true, (358937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [84, 2, 53, 104, 84], ⟨56, false, (292953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [85, 3, 54, 105, 108, 16], ⟨236, true, (25033/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [86, 4, 55, 106, 23, 44], ⟨346, true, (240767/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (240767/1000000)⟩, ⟨236, true, (25033/250000)⟩, ⟨56, false, (292953/1000000)⟩, ⟨568, true, (358937/1000000)⟩, ⟨367, true, (269609/1000000)⟩, ⟨356, true, (96349/200000)⟩, ⟨169, true, (155753/1000000)⟩, ⟨345, false, (457109/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [87, 5, 56, 107, 22, 48], ⟨368, true, (238379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [88, 6, 57, 108, 51, 99, 95], ⟨468, true, (61013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [89, 99, 60, 69, 52, 100, 96], ⟨478, true, (98603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [89, 2, 107, 110, 26, 23], ⟨56, true, (190143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [90, 3, 108, 111, 25, 31], ⟨69, true, (117929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [91, 4, 109, 112, 95, 23, 21], ⟨256, false, (329807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [92, 5, 110, 113, 93, 54], ⟨356, false, (56233/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [93, 6, 111, 114, 69, 106, 66], ⟨146, true, (209447/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (209447/1000000)⟩, ⟨356, false, (56233/100000)⟩, ⟨256, false, (329807/1000000)⟩, ⟨69, true, (117929/1000000)⟩, ⟨56, true, (190143/1000000)⟩, ⟨478, true, (98603/1000000)⟩, ⟨468, true, (61013/500000)⟩, ⟨368, true, (238379/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨146, true, (209447/1000000)⟩, ⟨356, false, (56233/100000)⟩, ⟨256, false, (329807/1000000)⟩, ⟨69, true, (117929/1000000)⟩, ⟨56, true, (190143/1000000)⟩, ⟨478, true, (98603/1000000)⟩, ⟨468, true, (61013/500000)⟩, ⟨368, true, (238379/1000000)⟩, ⟨346, true, (240767/1000000)⟩, ⟨236, true, (25033/250000)⟩, ⟨56, false, (292953/1000000)⟩, ⟨568, true, (358937/1000000)⟩, ⟨367, true, (269609/1000000)⟩, ⟨356, true, (96349/200000)⟩, ⟨169, true, (155753/1000000)⟩, ⟨345, false, (457109/1000000)⟩, ⟨135, false, (847391/1000000)⟩, ⟨134, false, (130609/200000)⟩, ⟨378, true, (160441/1000000)⟩, ⟨589, true, (325893/1000000)⟩, ⟨158, true, (397447/1000000)⟩, ⟨359, true, (429407/1000000)⟩, ⟨135, true, (542891/1000000)⟩, ⟨125, true, (241859/500000)⟩, ⟨235, true, (452499/1000000)⟩, ⟨235, false, (19809/31250)⟩, ⟨58, true, (452723/1000000)⟩, ⟨39, true, (421971/1000000)⟩, ⟨38, true, (200763/500000)⟩, ⟨35, true, (358813/500000)⟩, ⟨29, true, (302423/1000000)⟩, ⟨25, true, (210799/500000)⟩, ⟨89, true, (303893/1000000)⟩, ⟨689, true, (601/2500)⟩, ⟨147, true, (15063/125000)⟩, ⟨259, true, (368937/1000000)⟩, ⟨59, true, (38769/250000)⟩, ⟨47, true, (167847/1000000)⟩, ⟨237, true, (266499/1000000)⟩, ⟨369, true, (53137/250000)⟩, ⟨249, true, (371207/1000000)⟩, ⟨189, true, (107953/500000)⟩, ⟨139, true, (34107/125000)⟩, ⟨256, true, (69669/500000)⟩, ⟨345, true, (152609/1000000)⟩, ⟨46, true, (95259/1000000)⟩, ⟨48, true, (145281/1000000)⟩, ⟨148, true, (139257/1000000)⟩, ⟨15, true, (122423/1000000)⟩, ⟨129, true, (160893/500000)⟩, ⟨156, false, (543057/1000000)⟩, ⟨236, false, (208001/1000000)⟩, ⟨368, false, (48303/125000)⟩, ⟨459, false, (427837918743/1000000000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨359, false, (145943/200000)⟩, ⟨129, false, (572148036833/1000000000000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 55, 58, 67, 69, 74, 80, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [59, 7, 76, 78, 36, 21, 19], ⟨569, true, (227397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [26, 70, 75, 39, 32, 30], ⟨57, true, (167139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [27, 71, 76, 40, 32, 29, 38], ⟨79, true, (4317/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [28, 72, 77, 41, 26, 25], ⟨157, true, (150617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [29, 73, 78, 42, 39, 25], ⟨579, true, (117127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [30, 74, 79, 43, 54, 47, 69], ⟨179, true, (152953/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [62, 20, 78, 79, 81, 46], ⟨246, true, (35477/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 21, 79, 80, 81, 3, 2], ⟨567, true, (106287/1000000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (106287/1000000)⟩, ⟨246, true, (35477/250000)⟩, ⟨179, true, (152953/1000000)⟩, ⟨579, true, (117127/1000000)⟩, ⟨157, true, (150617/1000000)⟩, ⟨79, true, (4317/20000)⟩, ⟨57, true, (167139/1000000)⟩, ⟨569, true, (227397/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [9, 0, 20, 77, 86, 18], ⟨67, false, (85777/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 1, 21, 78, 37, 67, 85], ⟨78, false, (9301/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, true⟩, [11, 2, 22, 79, 35, 61], ⟨237, false, (221821/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [12, 3, 23, 80, 27, 79], ⟨137, false, (5317/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [13, 4, 24, 81, 67, 51], ⟨379, false, (108989/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [14, 5, 25, 82, 84, 67, 13], ⟨147, false, (214937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [15, 6, 26, 83, 35, 13], ⟨579, true, (11877/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [68, 0, 80, 82, 60, 19, 18], ⟨67, true, (120811/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (120811/1000000)⟩, ⟨579, true, (11877/100000)⟩, ⟨147, false, (214937/1000000)⟩, ⟨379, false, (108989/250000)⟩, ⟨137, false, (5317/10000)⟩, ⟨237, false, (221821/500000)⟩, ⟨78, false, (9301/20000)⟩, ⟨67, false, (85777/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [69, 1, 81, 83, 62, 42, 48], ⟨78, true, (61647/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [70, 2, 82, 84, 92, 40, 66], ⟨127, true, (50871/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [71, 3, 83, 85, 11, 61, 90], ⟨267, true, (116649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [72, 4, 84, 86, 90, 41, 61], ⟨137, true, (96883/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [73, 5, 85, 87, 28, 33, 59], ⟨367, true, (278897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [74, 6, 86, 88, 68, 41, 62], ⟨178, true, (212041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [75, 7, 87, 89, 28, 33, 55], ⟨678, true, (39851/200000)⟩⟩, ⟨.polynomial 77, [101, 68, 31], ⟨34, true, (214513/500000)⟩⟩]
def state30 : List Endpoint := [⟨34, true, (214513/500000)⟩, ⟨678, true, (39851/200000)⟩, ⟨178, true, (212041/1000000)⟩, ⟨367, true, (278897/1000000)⟩, ⟨137, true, (96883/250000)⟩, ⟨267, true, (116649/1000000)⟩, ⟨127, true, (50871/125000)⟩, ⟨78, true, (61647/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨34, true, (214513/500000)⟩, ⟨678, true, (39851/200000)⟩, ⟨178, true, (212041/1000000)⟩, ⟨367, true, (278897/1000000)⟩, ⟨137, true, (96883/250000)⟩, ⟨267, true, (116649/1000000)⟩, ⟨127, true, (50871/125000)⟩, ⟨78, true, (61647/250000)⟩, ⟨67, true, (120811/1000000)⟩, ⟨579, true, (11877/100000)⟩, ⟨147, false, (214937/1000000)⟩, ⟨379, false, (108989/250000)⟩, ⟨137, false, (5317/10000)⟩, ⟨237, false, (221821/500000)⟩, ⟨78, false, (9301/20000)⟩, ⟨67, false, (85777/500000)⟩, ⟨567, true, (106287/1000000)⟩, ⟨179, true, (152953/1000000)⟩, ⟨157, true, (150617/1000000)⟩, ⟨79, true, (4317/20000)⟩, ⟨57, true, (167139/1000000)⟩, ⟨356, false, (56233/100000)⟩, ⟨256, false, (329807/1000000)⟩, ⟨56, true, (190143/1000000)⟩, ⟨478, true, (98603/1000000)⟩, ⟨368, true, (238379/1000000)⟩, ⟨236, true, (25033/250000)⟩, ⟨56, false, (292953/1000000)⟩, ⟨356, true, (96349/200000)⟩, ⟨169, true, (155753/1000000)⟩, ⟨345, false, (457109/1000000)⟩, ⟨134, false, (130609/200000)⟩, ⟨378, true, (160441/1000000)⟩, ⟨235, true, (452499/1000000)⟩, ⟨147, true, (15063/125000)⟩, ⟨47, true, (167847/1000000)⟩, ⟨256, true, (69669/500000)⟩, ⟨345, true, (152609/1000000)⟩, ⟨15, true, (122423/1000000)⟩, ⟨156, false, (543057/1000000)⟩, ⟨368, false, (48303/125000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨359, false, (145943/200000)⟩, ⟨125, false, (827034887627/1000000000000)⟩, ⟨58, false, (861709/1000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨34, false, (200730297391/250000000000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 26, 28, 29, 31, 33, 34, 37, 38, 39, 41, 42, 48, 58, 61, 67, 68, 72, 74, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 128, [64, 23, 28], ⟨35, true, (95611/125000)⟩⟩, ⟨.polynomial 78, [65, 9, 4], ⟨37, true, (123177/250000)⟩⟩, ⟨.polynomial 0, [66, 64, 27], ⟨38, true, (424379/1000000)⟩⟩, ⟨.polynomial 79, [38, 23, 56], ⟨45, true, (213993/500000)⟩⟩, ⟨.polynomial 80, [24, 11, 53], ⟨58, true, (506727/1000000)⟩⟩, ⟨.polynomial 129, [31, 64, 59], ⟨123, true, (71533/250000)⟩⟩, ⟨.polynomial 85, [65, 64, 35], ⟨129, true, (341753/1000000)⟩⟩, ⟨.polynomial 86, [62, 11, 25], ⟨135, true, (631149/1000000)⟩⟩]
def state31 : List Endpoint := [⟨135, true, (631149/1000000)⟩, ⟨129, true, (341753/1000000)⟩, ⟨123, true, (71533/250000)⟩, ⟨58, true, (506727/1000000)⟩, ⟨45, true, (213993/500000)⟩, ⟨38, true, (424379/1000000)⟩, ⟨37, true, (123177/250000)⟩, ⟨35, true, (95611/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [61, 42, 26], ⟨145, true, (364121/1000000)⟩⟩, ⟨.polynomial 2, [62, 60, 18], ⟨459, true, (30477/100000)⟩⟩, ⟨.polynomial 89, [26, 59, 11], ⟨568, true, (199271/500000)⟩⟩, ⟨.polynomial 91, [11, 49, 76, 7, 57], ⟨14, true, (39629/200000)⟩⟩, ⟨.polynomial 5, [11, 74, 76, 7, 57], ⟨56, true, (41319/200000)⟩⟩, ⟨.polynomial 8, [12, 69, 10, 50, 60], ⟨358, true, (33851/200000)⟩⟩, ⟨.polynomial 130, [79, 0, 11, 6, 60], ⟨138, true, (90777/250000)⟩⟩, ⟨.polynomial 131, [52, 0, 71, 7, 46], ⟨358, true, (34947/200000)⟩⟩]
def state32 : List Endpoint := [⟨358, true, (34947/200000)⟩, ⟨138, true, (90777/250000)⟩, ⟨358, true, (33851/200000)⟩, ⟨56, true, (41319/200000)⟩, ⟨14, true, (39629/200000)⟩, ⟨568, true, (199271/500000)⟩, ⟨459, true, (30477/100000)⟩, ⟨145, true, (364121/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [73, 68, 72, 7, 46], ⟨148, true, (8531/50000)⟩⟩, ⟨.polynomial 94, [16, 69, 13, 1, 61], ⟨345, true, (21167/125000)⟩⟩, ⟨.polynomial 95, [17, 34, 5, 73, 39], ⟨57, true, (8937/50000)⟩⟩, ⟨.polynomial 25, [13, 69, 12, 11, 62], ⟨139, true, (292983/1000000)⟩⟩, ⟨.polynomial 98, [84, 9, 82, 48, 60], ⟨56, true, (211857/1000000)⟩⟩, ⟨.polynomial 99, [57, 75, 80, 49, 60], ⟨236, true, (53181/500000)⟩⟩, ⟨.polynomial 132, [20, 46, 57, 54, 36], ⟨347, true, (162373/1000000)⟩⟩, ⟨.polynomial 133, [21, 74, 42, 0, 34], ⟨47, true, (371/2000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (371/2000)⟩, ⟨347, true, (162373/1000000)⟩, ⟨236, true, (53181/500000)⟩, ⟨56, true, (211857/1000000)⟩, ⟨139, true, (292983/1000000)⟩, ⟨57, true, (8937/50000)⟩, ⟨345, true, (21167/125000)⟩, ⟨148, true, (8531/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨47, true, (371/2000)⟩, ⟨347, true, (162373/1000000)⟩, ⟨236, true, (53181/500000)⟩, ⟨56, true, (211857/1000000)⟩, ⟨139, true, (292983/1000000)⟩, ⟨57, true, (8937/50000)⟩, ⟨345, true, (21167/125000)⟩, ⟨148, true, (8531/50000)⟩, ⟨14, true, (39629/200000)⟩, ⟨459, true, (30477/100000)⟩, ⟨145, true, (364121/1000000)⟩, ⟨135, true, (631149/1000000)⟩, ⟨38, true, (424379/1000000)⟩, ⟨37, true, (123177/250000)⟩, ⟨178, true, (212041/1000000)⟩, ⟨137, true, (96883/250000)⟩, ⟨267, true, (116649/1000000)⟩, ⟨127, true, (50871/125000)⟩, ⟨67, true, (120811/1000000)⟩, ⟨147, false, (214937/1000000)⟩, ⟨379, false, (108989/250000)⟩, ⟨137, false, (5317/10000)⟩, ⟨237, false, (221821/500000)⟩, ⟨78, false, (9301/20000)⟩, ⟨67, false, (85777/500000)⟩, ⟨179, true, (152953/1000000)⟩, ⟨256, false, (329807/1000000)⟩, ⟨478, true, (98603/1000000)⟩, ⟨56, false, (292953/1000000)⟩, ⟨356, true, (96349/200000)⟩, ⟨134, false, (130609/200000)⟩, ⟨235, true, (452499/1000000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨359, false, (145943/200000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (250917742991/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 15, 16, 21, 22, 26, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 41, 46, 48, 51, 52, 55, 57, 65, 66, 69, 70, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 28, [46, 15, 17, 41, 22], ⟨157, true, (166549/1000000)⟩⟩, ⟨.polynomial 134, [2, 26, 16, 39, 20], ⟨379, true, (141613/500000)⟩⟩, ⟨.polynomial 134, [3, 27, 17, 40, 22], ⟨147, true, (139637/1000000)⟩⟩, ⟨.polynomial 100, [43, 28, 41, 2, 22], ⟨579, true, (138243/1000000)⟩⟩, ⟨.polynomial 135, [34, 32, 10, 53, 14, 54, 15], ⟨46, false, (3508/15625)⟩⟩, ⟨.polynomial 104, [11, 53, 44, 55, 47, 8, 0], ⟨358, true, (7857/40000)⟩⟩, ⟨.polynomial 136, [36, 30, 3, 56, 7, 55, 21], ⟨46, false, (27077/125000)⟩⟩, ⟨.polynomial 137, [8, 55, 34, 57, 49, 25, 0], ⟨378, true, (163913/1000000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (163913/1000000)⟩, ⟨46, false, (27077/125000)⟩, ⟨358, true, (7857/40000)⟩, ⟨46, false, (3508/15625)⟩, ⟨579, true, (138243/1000000)⟩, ⟨147, true, (139637/1000000)⟩, ⟨379, true, (141613/500000)⟩, ⟨157, true, (166549/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 138, [23, 56, 22, 58, 0, 57, 32], ⟨138, true, (6467/15625)⟩⟩, ⟨.polynomial 139, [34, 59, 7, 58, 13, 27, 30], ⟨69, true, (71431/500000)⟩⟩, ⟨.polynomial 106, [49, 23, 4, 10, 52, 15, 33], ⟨345, true, (1701/8000)⟩⟩, ⟨.polynomial 140, [54, 27, 8, 13, 12, 56, 32], ⟨246, true, (80217/500000)⟩⟩, ⟨.polynomial 37, [22, 56, 49, 0, 21, 57, 38], ⟨149, true, (46771/200000)⟩⟩, ⟨.polynomial 39, [38, 2, 51, 24, 0, 54, 46], ⟨147, true, (154809/1000000)⟩⟩, ⟨.polynomial 141, [27, 21, 6, 22, 26, 0, 44], ⟨78, true, (55813/200000)⟩⟩, ⟨.polynomial 40, [46, 1, 56, 62, 61, 58, 47], ⟨237, true, (76523/250000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (76523/250000)⟩, ⟨78, true, (55813/200000)⟩, ⟨147, true, (154809/1000000)⟩, ⟨149, true, (46771/200000)⟩, ⟨246, true, (80217/500000)⟩, ⟨345, true, (1701/8000)⟩, ⟨69, true, (71431/500000)⟩, ⟨138, true, (6467/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨237, true, (76523/250000)⟩, ⟨78, true, (55813/200000)⟩, ⟨345, true, (1701/8000)⟩, ⟨69, true, (71431/500000)⟩, ⟨138, true, (6467/15625)⟩, ⟨579, true, (138243/1000000)⟩, ⟨157, true, (166549/1000000)⟩, ⟨56, true, (211857/1000000)⟩, ⟨57, true, (8937/50000)⟩, ⟨148, true, (8531/50000)⟩, ⟨135, true, (631149/1000000)⟩, ⟨179, true, (152953/1000000)⟩, ⟨356, true, (96349/200000)⟩, ⟨134, false, (130609/200000)⟩, ⟨145, false, (131373936519/250000000000)⟩, ⟨38, false, (3148327225927/5500000000000)⟩, ⟨35, false, (433849/500000)⟩, ⟨29, false, (6198538955297/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118626063481/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 5, 6, 7, 12, 15, 19, 21, 23, 27, 41, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 64, 66, 67] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 142, [9, 20, 4, 19, 21, 6, 13], ⟨578, true, (106957/1000000)⟩⟩, ⟨.polynomial 55, [3, 12, 11, 19, 23, 6, 15], ⟨379, true, (149207/500000)⟩⟩, ⟨.polynomial 120, [28, 9, 14], ⟨35, true, (393301/500000)⟩⟩, ⟨.polynomial 61, [11, 4, 2], ⟨58, true, (282381/500000)⟩⟩, ⟨.polynomial 62, [4, 28, 24], ⟨235, true, (123023/250000)⟩⟩, ⟨.polynomial 68, [25, 3, 10], ⟨359, true, (529657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [23, 29, 9, 33, 3, 1, 0], ⟨356, true, (546897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, false⟩, [23, 0, 14, 33, 22, 3], ⟨68, false, (359/4000)⟩⟩]
def state36 : List Endpoint := [⟨68, false, (359/4000)⟩, ⟨356, true, (546897/1000000)⟩, ⟨359, true, (529657/1000000)⟩, ⟨235, true, (123023/250000)⟩, ⟨58, true, (282381/500000)⟩, ⟨35, true, (393301/500000)⟩, ⟨379, true, (149207/500000)⟩, ⟨578, true, (106957/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact false_of_endpoints (index := areaIndex (0,6,8))
    (l := 33) (u := 0) (low := (93/1000)) (high := (359/4000))
    hstate36 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmppmmppp
