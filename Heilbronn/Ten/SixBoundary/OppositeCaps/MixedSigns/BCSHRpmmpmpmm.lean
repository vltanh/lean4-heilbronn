module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpm

/-! The scalar contradiction of the BC/SH route Rpmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmpmm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((3129591/62750000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7702254093/552200000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((4248519/126002000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2413992940449/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((989534269/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((948042527/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((1542090649/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3237573026663/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2407533115597/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((132720988849/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,9,0) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (13179699341/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (387641662253077/3937562500000000)⟩, ⟨37, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (11042619744227/31375000000000)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,6,9) true (2859080056817/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((2859080056817/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (2164052681/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((2164052681/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (13179699341/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((13179699341/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3276800941/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3276800941/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (59960793/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-59960793/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (817671491227/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-817671491227/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (114310121/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-114310121/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (131877839/393756250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-131877839/393756250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (48558548343/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-48558548343/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (387641662253077/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-387641662253077/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (11042619744227/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11042619744227/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (26584267/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-26584267/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (2570550659/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2570550659/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 6 9
def clause : Clause := [[(-1,[346, 59]), (1,[469, 35]), (-1,[369, 45]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (-1,[349, 267]), (-1,[249, 367]), (1,[239, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 7 0 3 4 9
def clause : Clause := [[(-1,[34, 679]), (-1,[349, 67]), (-1,[49, 367]), (1,[39, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 50, 47], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [71, 54, 68, 62, 13], ⟨36, true, (104973/1000000)⟩⟩, ⟨.polynomial 2, [70, 60, 68, 62, 21], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [74, 42, 1, 46, 21], ⟨346, true, (12203/100000)⟩⟩, ⟨.polynomial 4, [71, 45, 70, 46, 24], ⟨389, true, (6599/62500)⟩⟩, ⟨.polynomial 5, [3, 42, 71, 44, 23], ⟨369, true, (17771/125000)⟩⟩, ⟨.polynomial 6, [49, 41, 48, 45, 5], ⟨138, true, (107603/1000000)⟩⟩, ⟨.polynomial 7, [77, 39, 65, 51, 23], ⟨359, true, (22037/200000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (22037/200000)⟩, ⟨138, true, (107603/1000000)⟩, ⟨369, true, (17771/125000)⟩, ⟨389, true, (6599/62500)⟩, ⟨346, true, (12203/100000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨36, true, (104973/1000000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 34, 63, 0, 11], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 9, [75, 30, 6, 3, 19], ⟨379, true, (144141/1000000)⟩⟩, ⟨.polynomial 10, [62, 5, 61, 4, 27], ⟨689, true, (19081/125000)⟩⟩, ⟨.polynomial 11, [8, 0, 62, 32, 21], ⟨789, true, (14611/100000)⟩⟩, ⟨.polynomial 12, [8, 3, 6, 77, 53, 73, 31], ⟨469, true, (135759/1000000)⟩⟩, ⟨.polynomial 13, [61, 66, 44, 85, 60, 69, 27], ⟨126, true, (5347/40000)⟩⟩, ⟨.polynomial 14, [61, 65, 1, 86, 60, 67, 28], ⟨269, true, (5847/40000)⟩⟩, ⟨.polynomial 15, [58, 68, 46, 82, 54, 77, 26], ⟨346, true, (127183/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (127183/1000000)⟩, ⟨269, true, (5847/40000)⟩, ⟨126, true, (5347/40000)⟩, ⟨469, true, (135759/1000000)⟩, ⟨789, true, (14611/100000)⟩, ⟨689, true, (19081/125000)⟩, ⟨379, true, (144141/1000000)⟩, ⟨59, true, (10839/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 69, 44, 83, 55, 75, 27], ⟨356, true, (453/2500)⟩⟩, ⟨.polynomial 17, [56, 68, 39, 84, 54, 70, 28], ⟨369, true, (3133/20000)⟩⟩, ⟨.polynomial 18, [87, 65, 57, 94, 16, 66, 26], ⟨16, true, (27909/200000)⟩⟩, ⟨.polynomial 19, [84, 64, 52, 93, 78, 66, 33], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [96, 3, 67, 90, 94, 64, 27], ⟨46, true, (70121/500000)⟩⟩, ⟨.polynomial 21, [0, 14, 74, 64, 83, 60, 39], ⟨468, true, (7897/62500)⟩⟩, ⟨.polynomial 22, [83, 15, 75, 62, 81, 61, 40], ⟨568, true, (210603/1000000)⟩⟩, ⟨.polynomial 23, [99, 5, 70, 89, 97, 64, 28], ⟨46, true, (148929/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (148929/1000000)⟩, ⟨568, true, (210603/1000000)⟩, ⟨468, true, (7897/62500)⟩, ⟨46, true, (70121/500000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (27909/200000)⟩, ⟨369, true, (3133/20000)⟩, ⟨356, true, (453/2500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [92, 56, 14, 89, 21, 68, 41], ⟨457, true, (94019/1000000)⟩⟩, ⟨.polynomial 25, [92, 47, 20, 6, 76, 64, 42], ⟨168, true, (5087/40000)⟩⟩, ⟨.polynomial 26, [96, 47, 18, 80, 17, 62, 43], ⟨567, true, (20223/200000)⟩⟩, ⟨.polynomial 27, [94, 48, 22, 81, 78, 63, 44], ⟨678, true, (6219/62500)⟩⟩, ⟨.polynomial 28, [71, 49, 57, 64, 69, 51, 31], ⟨467, true, (2117/20000)⟩⟩, ⟨.polynomial 29, [99, 50, 89, 11, 97, 54, 39], ⟨357, true, (38231/200000)⟩⟩, ⟨.polynomial 30, [101, 54, 74, 27, 95, 20, 49], ⟨479, true, (97773/1000000)⟩⟩, ⟨.polynomial 31, [29, 12, 70], ⟨13, true, (168759/500000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (168759/500000)⟩, ⟨479, true, (97773/1000000)⟩, ⟨357, true, (38231/200000)⟩, ⟨467, true, (2117/20000)⟩, ⟨678, true, (6219/62500)⟩, ⟨567, true, (20223/200000)⟩, ⟨168, true, (5087/40000)⟩, ⟨457, true, (94019/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [30, 86, 68], ⟨37, true, (290973/1000000)⟩⟩, ⟨.polynomial 33, [50, 30, 23], ⟨37, false, (11839/20000)⟩⟩, ⟨.polynomial 34, [97, 94, 9], ⟨45, true, (280019/1000000)⟩⟩, ⟨.polynomial 35, [11, 88, 13], ⟨48, true, (368281/1000000)⟩⟩, ⟨.polynomial 36, [96, 90, 9], ⟨56, true, (57423/200000)⟩⟩, ⟨.polynomial 37, [49, 90, 14], ⟨56, false, (143223/250000)⟩⟩, ⟨.polynomial 38, [92, 35, 59], ⟨69, true, (289239/1000000)⟩⟩, ⟨.polynomial 39, [89, 86, 23], ⟨234, true, (313183/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (313183/1000000)⟩, ⟨69, true, (289239/1000000)⟩, ⟨56, false, (143223/250000)⟩, ⟨56, true, (57423/200000)⟩, ⟨48, true, (368281/1000000)⟩, ⟨45, true, (280019/1000000)⟩, ⟨37, false, (11839/20000)⟩, ⟨37, true, (290973/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [90, 20, 23], ⟨235, true, (405859/1000000)⟩⟩, ⟨.polynomial 41, [91, 27, 80], ⟨123, true, (12787/40000)⟩⟩, ⟨.polynomial 42, [72, 13, 65], ⟨146, true, (5837/20000)⟩⟩, ⟨.polynomial 43, [70, 16, 66], ⟨156, true, (57423/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 27, 7, 42, 8, 86, 77], ⟨468, true, (149909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [64, 15, 105, 12, 111, 36], ⟨79, true, (109619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 85, 27, 44, 11, 90, 80], ⟨456, true, (3639/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [13, 83, 101, 45, 98, 42, 35], ⟨689, true, (41043/200000)⟩⟩]
def state5 : List Endpoint := [⟨689, true, (41043/200000)⟩, ⟨456, true, (3639/25000)⟩, ⟨79, true, (109619/1000000)⟩, ⟨468, true, (149909/1000000)⟩, ⟨156, true, (57423/200000)⟩, ⟨146, true, (5837/20000)⟩, ⟨123, true, (12787/40000)⟩, ⟨235, true, (405859/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨689, true, (41043/200000)⟩, ⟨456, true, (3639/25000)⟩, ⟨79, true, (109619/1000000)⟩, ⟨468, true, (149909/1000000)⟩, ⟨156, true, (57423/200000)⟩, ⟨146, true, (5837/20000)⟩, ⟨123, true, (12787/40000)⟩, ⟨235, true, (405859/1000000)⟩, ⟨234, true, (313183/1000000)⟩, ⟨69, true, (289239/1000000)⟩, ⟨56, false, (143223/250000)⟩, ⟨56, true, (57423/200000)⟩, ⟨45, true, (280019/1000000)⟩, ⟨37, true, (290973/1000000)⟩, ⟨13, true, (168759/500000)⟩, ⟨479, true, (97773/1000000)⟩, ⟨467, true, (2117/20000)⟩, ⟨678, true, (6219/62500)⟩, ⟨567, true, (20223/200000)⟩, ⟨168, true, (5087/40000)⟩, ⟨46, true, (148929/1000000)⟩, ⟨568, true, (210603/1000000)⟩, ⟨369, true, (3133/20000)⟩, ⟨356, true, (453/2500)⟩, ⟨346, true, (127183/1000000)⟩, ⟨269, true, (5847/40000)⟩, ⟨59, true, (10839/100000)⟩, ⟨359, true, (22037/200000)⟩, ⟨389, true, (6599/62500)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (13179699341/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (387641662253077/3937562500000000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 30, 31, 32, 33, 39, 40, 43, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 78, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 101, 102, 103, 105, 108, 111, 112, 114, 115, 118, 120, 121, 122, 123, 124, 125] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [43, 53, 72, 74, 26, 54, 52], ⟨579, true, (949/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [43, 4, 70, 21, 44, 32], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [43, 17, 4, 76, 83, 68, 27], ⟨267, true, (98909/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [13, 21, 73, 76, 74, 55, 53], ⟨179, true, (61597/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 25, 73, 15, 88, 11, 72], ⟨236, true, (25239/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [43, 54, 7, 75, 83, 28, 32], ⟨357, true, (11157/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [44, 55, 8, 76, 82, 28], ⟨379, true, (3717/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [45, 56, 9, 77, 19, 8, 61], ⟨457, true, (13513/100000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (13513/100000)⟩, ⟨379, true, (3717/25000)⟩, ⟨357, true, (11157/50000)⟩, ⟨236, true, (25239/200000)⟩, ⟨179, true, (61597/500000)⟩, ⟨267, true, (98909/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨579, true, (949/10000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [45, 8, 17, 77, 85, 84], ⟨36, true, (106123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [46, 9, 18, 78, 49, 35], ⟨56, false, (566779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 34, 76, 5, 92, 24, 85], ⟨16, true, (163019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 35, 77, 6, 91, 24, 85], ⟨67, true, (1889/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [48, 36, 78, 7, 18, 79], ⟨126, true, (137893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [49, 37, 79, 8, 49], ⟨346, false, (88159/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [48, 73, 1, 9, 22, 77], ⟨346, true, (13121/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [13, 66, 31, 68, 98, 97, 96], ⟨27, true, (25723/250000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (25723/250000)⟩, ⟨346, true, (13121/100000)⟩, ⟨346, false, (88159/200000)⟩, ⟨126, true, (137893/1000000)⟩, ⟨67, true, (1889/15625)⟩, ⟨16, true, (163019/1000000)⟩, ⟨56, false, (566779/1000000)⟩, ⟨36, true, (106123/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [46, 65, 12, 67, 79, 1, 77], ⟨347, true, (52031/250000)⟩⟩, ⟨.polynomial 44, [74, 35], ⟨35, true, (140193/200000)⟩⟩, ⟨.polynomial 45, [36, 35], ⟨58, true, (707469/1000000)⟩⟩, ⟨.polynomial 46, [36, 68], ⟨89, true, (349677/500000)⟩⟩, ⟨.polynomial 47, [67, 93, 14], ⟨37, false, (112071/200000)⟩⟩, ⟨.polynomial 48, [12, 10, 80], ⟨13, true, (181071/500000)⟩⟩, ⟨.polynomial 49, [13, 10, 79], ⟨37, true, (320019/1000000)⟩⟩, ⟨.polynomial 50, [97, 96, 15], ⟨45, true, (32113/100000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (32113/100000)⟩, ⟨37, true, (320019/1000000)⟩, ⟨13, true, (181071/500000)⟩, ⟨37, false, (112071/200000)⟩, ⟨89, true, (349677/500000)⟩, ⟨58, true, (707469/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨347, true, (52031/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [44, 93, 27], ⟨48, true, (195919/500000)⟩⟩, ⟨.polynomial 52, [98, 13, 43], ⟨56, true, (315011/1000000)⟩⟩, ⟨.polynomial 53, [15, 95, 45], ⟨18, true, (191597/500000)⟩⟩, ⟨.polynomial 54, [15, 29, 76], ⟨69, true, (64703/200000)⟩⟩, ⟨.polynomial 0, [23, 94, 13], ⟨234, true, (70081/200000)⟩⟩, ⟨.polynomial 55, [24, 26, 86], ⟨237, true, (39763/125000)⟩⟩, ⟨.polynomial 56, [88, 23, 26], ⟨139, true, (182437/500000)⟩⟩, ⟨.polynomial 57, [82, 27, 80], ⟨169, true, (154597/500000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (154597/500000)⟩, ⟨139, true, (182437/500000)⟩, ⟨237, true, (39763/125000)⟩, ⟨234, true, (70081/200000)⟩, ⟨69, true, (64703/200000)⟩, ⟨18, true, (191597/500000)⟩, ⟨56, true, (315011/1000000)⟩, ⟨48, true, (195919/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, true, (154597/500000)⟩, ⟨139, true, (182437/500000)⟩, ⟨237, true, (39763/125000)⟩, ⟨234, true, (70081/200000)⟩, ⟨69, true, (64703/200000)⟩, ⟨18, true, (191597/500000)⟩, ⟨56, true, (315011/1000000)⟩, ⟨48, true, (195919/500000)⟩, ⟨45, true, (32113/100000)⟩, ⟨37, true, (320019/1000000)⟩, ⟨13, true, (181071/500000)⟩, ⟨37, false, (112071/200000)⟩, ⟨89, true, (349677/500000)⟩, ⟨58, true, (707469/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨347, true, (52031/250000)⟩, ⟨27, true, (25723/250000)⟩, ⟨346, false, (88159/200000)⟩, ⟨67, true, (1889/15625)⟩, ⟨16, true, (163019/1000000)⟩, ⟨56, false, (566779/1000000)⟩, ⟨457, true, (13513/100000)⟩, ⟨357, true, (11157/50000)⟩, ⟨267, true, (98909/1000000)⟩, ⟨579, true, (949/10000)⟩, ⟨689, true, (41043/200000)⟩, ⟨468, true, (149909/1000000)⟩, ⟨156, true, (57423/200000)⟩, ⟨146, true, (5837/20000)⟩, ⟨678, true, (6219/62500)⟩, ⟨59, true, (10839/100000)⟩, ⟨389, true, (6599/62500)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (387641662253077/3937562500000000)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 29, 31, 32, 35, 36, 37, 49, 58, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [9, 30, 74, 71, 47], ⟨79, true, (113211/1000000)⟩⟩, ⟨.polynomial 58, [76, 5, 75, 69, 39], ⟨36, true, (109973/1000000)⟩⟩, ⟨.polynomial 59, [82, 33, 76, 69, 37], ⟨38, true, (49377/500000)⟩⟩, ⟨.polynomial 4, [0, 63, 77, 64, 51], ⟨389, true, (105671/1000000)⟩⟩, ⟨.polynomial 5, [2, 5, 78, 62, 50], ⟨369, true, (15859/100000)⟩⟩, ⟨.polynomial 6, [67, 60, 66, 63, 22], ⟨138, true, (57853/500000)⟩⟩, ⟨.polynomial 7, [20, 59, 36, 69, 50], ⟨359, true, (113879/1000000)⟩⟩, ⟨.polynomial 60, [20, 60, 37, 61, 51], ⟨589, true, (109963/1000000)⟩⟩]
def state10 : List Endpoint := [⟨589, true, (109963/1000000)⟩, ⟨359, true, (113879/1000000)⟩, ⟨138, true, (57853/500000)⟩, ⟨369, true, (15859/100000)⟩, ⟨389, true, (105671/1000000)⟩, ⟨38, true, (49377/500000)⟩, ⟨36, true, (109973/1000000)⟩, ⟨79, true, (113211/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [5, 62, 21, 69, 50], ⟨358, true, (49787/500000)⟩⟩, ⟨.polynomial 62, [16, 1, 21, 63, 50], ⟨489, true, (123363/1000000)⟩⟩, ⟨.polynomial 63, [79, 2, 22, 61, 42], ⟨59, true, (109081/1000000)⟩⟩, ⟨.polynomial 64, [67, 0, 60, 25, 6, 82, 31], ⟨379, true, (79469/500000)⟩⟩, ⟨.polynomial 65, [41, 1, 37, 83, 61, 25, 32], ⟨789, true, (42227/250000)⟩⟩, ⟨.polynomial 13, [79, 81, 41, 89, 78, 18, 55], ⟨126, true, (2318/15625)⟩⟩, ⟨.polynomial 15, [76, 82, 42, 11, 72, 21, 54], ⟨346, true, (71459/500000)⟩⟩, ⟨.polynomial 16, [74, 83, 42, 12, 73, 28, 55], ⟨356, true, (92021/500000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (92021/500000)⟩, ⟨346, true, (71459/500000)⟩, ⟨126, true, (2318/15625)⟩, ⟨789, true, (42227/250000)⟩, ⟨379, true, (79469/500000)⟩, ⟨59, true, (109081/1000000)⟩, ⟨489, true, (123363/1000000)⟩, ⟨358, true, (49787/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [74, 28, 16, 13, 17, 84, 56], ⟨369, true, (171991/1000000)⟩⟩, ⟨.polynomial 22, [23, 11, 85, 76, 30, 75, 63], ⟨568, true, (1389/6250)⟩⟩, ⟨.polynomial 23, [97, 1, 83, 92, 95, 78, 53], ⟨46, true, (76127/500000)⟩⟩, ⟨.polynomial 66, [29, 43, 20, 90, 88, 41, 64], ⟨157, true, (106099/1000000)⟩⟩, ⟨.polynomial 25, [17, 20, 16, 39, 32, 78, 65], ⟨168, true, (134393/1000000)⟩⟩, ⟨.polynomial 26, [35, 70, 14, 39, 10, 77, 66], ⟨567, true, (53079/500000)⟩⟩, ⟨.polynomial 27, [19, 71, 18, 40, 34, 78, 67], ⟨678, true, (103653/1000000)⟩⟩, ⟨.polynomial 67, [26, 72, 83, 46, 87, 79, 58], ⟨467, true, (28941/250000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (28941/250000)⟩, ⟨678, true, (103653/1000000)⟩, ⟨567, true, (53079/500000)⟩, ⟨168, true, (134393/1000000)⟩, ⟨157, true, (106099/1000000)⟩, ⟨46, true, (76127/500000)⟩, ⟨568, true, (1389/6250)⟩, ⟨369, true, (171991/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [22, 43, 82], ⟨13, true, (45749/125000)⟩⟩, ⟨.polynomial 32, [23, 43, 81], ⟨37, true, (323869/1000000)⟩⟩, ⟨.polynomial 35, [7, 94, 52], ⟨48, true, (395163/1000000)⟩⟩, ⟨.polynomial 36, [98, 45, 5], ⟨56, true, (160027/500000)⟩⟩, ⟨.polynomial 37, [69, 96, 10], ⟨56, false, (112251/200000)⟩⟩, ⟨.polynomial 38, [47, 28, 78], ⟨69, true, (327107/1000000)⟩⟩, ⟨.polynomial 42, [82, 6, 80], ⟨146, true, (75441/250000)⟩⟩, ⟨.polynomial 43, [11, 9, 81], ⟨156, true, (305257/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (305257/1000000)⟩, ⟨146, true, (75441/250000)⟩, ⟨69, true, (327107/1000000)⟩, ⟨56, false, (112251/200000)⟩, ⟨56, true, (160027/500000)⟩, ⟨48, true, (395163/1000000)⟩, ⟨37, true, (323869/1000000)⟩, ⟨13, true, (45749/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [79, 54, 103, 6, 29, 73], ⟨78, false, (137469/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [80, 55, 104, 7, 107, 22], ⟨79, true, (56971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [45, 90, 52, 32, 42, 97, 55], ⟨456, true, (79293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [46, 91, 53, 33, 47, 31, 22], ⟨689, true, (54153/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 19, 6, 34, 9, 97, 26], ⟨468, true, (31779/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [82, 20, 7, 35, 50, 28, 29], ⟨568, true, (225501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [81, 90, 108, 110, 115, 103, 24], ⟨267, true, (24959/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 17, 57, 110, 108, 90, 39], ⟨179, true, (128823/1000000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (128823/1000000)⟩, ⟨267, true, (24959/250000)⟩, ⟨568, true, (225501/1000000)⟩, ⟨468, true, (31779/200000)⟩, ⟨689, true, (54153/250000)⟩, ⟨456, true, (79293/500000)⟩, ⟨79, true, (56971/500000)⟩, ⟨78, false, (137469/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨179, true, (128823/1000000)⟩, ⟨267, true, (24959/250000)⟩, ⟨568, true, (225501/1000000)⟩, ⟨468, true, (31779/200000)⟩, ⟨689, true, (54153/250000)⟩, ⟨456, true, (79293/500000)⟩, ⟨79, true, (56971/500000)⟩, ⟨78, false, (137469/250000)⟩, ⟨156, true, (305257/1000000)⟩, ⟨146, true, (75441/250000)⟩, ⟨69, true, (327107/1000000)⟩, ⟨56, true, (160027/500000)⟩, ⟨37, true, (323869/1000000)⟩, ⟨13, true, (45749/125000)⟩, ⟨678, true, (103653/1000000)⟩, ⟨567, true, (53079/500000)⟩, ⟨168, true, (134393/1000000)⟩, ⟨46, true, (76127/500000)⟩, ⟨369, true, (171991/1000000)⟩, ⟨356, true, (92021/500000)⟩, ⟨346, true, (71459/500000)⟩, ⟨379, true, (79469/500000)⟩, ⟨59, true, (109081/1000000)⟩, ⟨358, true, (49787/500000)⟩, ⟨589, true, (109963/1000000)⟩, ⟨359, true, (113879/1000000)⟩, ⟨389, true, (105671/1000000)⟩, ⟨38, true, (49377/500000)⟩, ⟨237, true, (39763/125000)⟩, ⟨45, true, (32113/100000)⟩, ⟨58, true, (707469/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨347, true, (52031/250000)⟩, ⟨27, true, (25723/250000)⟩, ⟨67, true, (1889/15625)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 21, 23, 24, 25, 28, 29, 31, 32, 33, 36, 37, 42, 48, 53, 54, 55, 56, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [44, 2, 71, 11, 50, 23], ⟨356, false, (427081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [45, 3, 72, 12, 49, 26, 27], ⟨369, false, (393121/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [44, 54, 8, 36, 33, 21, 27], ⟨357, true, (227769/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [45, 55, 9, 37, 32, 8, 59], ⟨457, true, (363/2500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [46, 56, 10, 38, 34, 6, 28], ⟨578, true, (14689/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 19, 76, 39, 87, 33, 75], ⟨236, true, (131071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [47, 10, 16, 77, 33, 83], ⟨36, true, (110491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [48, 11, 17, 78, 51, 29], ⟨56, false, (555309/1000000)⟩⟩]
def state15 : List Endpoint := [⟨56, false, (555309/1000000)⟩, ⟨36, true, (110491/1000000)⟩, ⟨236, true, (131071/1000000)⟩, ⟨578, true, (14689/62500)⟩, ⟨457, true, (363/2500)⟩, ⟨357, true, (227769/1000000)⟩, ⟨369, false, (393121/1000000)⟩, ⟨356, false, (427081/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 28, 76, 2, 88, 21, 84], ⟨16, true, (84203/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 29, 77, 3, 42, 21, 84], ⟨67, true, (63837/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 65, 70, 42, 35, 66, 64], ⟨579, true, (19043/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [47, 63, 11, 64, 76, 31, 74], ⟨347, true, (107821/500000)⟩⟩, ⟨.polynomial 44, [71, 27], ⟨35, true, (88251/125000)⟩⟩, ⟨.polynomial 45, [28, 27], ⟨58, true, (716661/1000000)⟩⟩, ⟨.polynomial 46, [28, 66], ⟨89, true, (703503/1000000)⟩⟩, ⟨.polynomial 47, [65, 89, 12], ⟨37, false, (277863/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, false, (277863/500000)⟩, ⟨89, true, (703503/1000000)⟩, ⟨58, true, (716661/1000000)⟩, ⟨35, true, (88251/125000)⟩, ⟨347, true, (107821/500000)⟩, ⟨579, true, (19043/200000)⟩, ⟨67, true, (63837/500000)⟩, ⟨16, true, (84203/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [9, 7, 77], ⟨13, true, (371897/1000000)⟩⟩, ⟨.polynomial 50, [92, 91, 13], ⟨45, true, (207/625)⟩⟩, ⟨.polynomial 51, [35, 89, 21], ⟨48, true, (404149/1000000)⟩⟩, ⟨.polynomial 52, [93, 9, 34], ⟨56, true, (20427/62500)⟩⟩, ⟨.polynomial 53, [11, 91, 36], ⟨18, true, (395799/1000000)⟩⟩, ⟨.polynomial 54, [11, 27, 73], ⟨69, true, (41827/125000)⟩⟩, ⟨.polynomial 68, [12, 93, 36], ⟨78, true, (324327/1000000)⟩⟩, ⟨.polynomial 0, [17, 91, 43], ⟨234, true, (366989/1000000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (366989/1000000)⟩, ⟨78, true, (324327/1000000)⟩, ⟨69, true, (41827/125000)⟩, ⟨18, true, (395799/1000000)⟩, ⟨56, true, (20427/62500)⟩, ⟨48, true, (404149/1000000)⟩, ⟨45, true, (207/625)⟩, ⟨13, true, (371897/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [18, 25, 83], ⟨237, true, (323907/1000000)⟩⟩, ⟨.polynomial 56, [85, 46, 25], ⟨139, true, (380761/1000000)⟩⟩, ⟨.polynomial 57, [79, 26, 78], ⟨169, true, (314823/1000000)⟩⟩, ⟨.polynomial 1, [14, 98, 54, 7, 71], ⟨36, true, (55867/500000)⟩⟩, ⟨.polynomial 69, [102, 13, 50, 5, 72], ⟨79, true, (115007/1000000)⟩⟩, ⟨.polynomial 70, [111, 52, 16, 99, 68], ⟨38, true, (19899/200000)⟩⟩, ⟨.polynomial 4, [0, 93, 107, 94, 81], ⟨389, true, (52941/500000)⟩⟩, ⟨.polynomial 71, [93, 89, 54, 92, 30], ⟨138, true, (62861/500000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (62861/500000)⟩, ⟨389, true, (52941/500000)⟩, ⟨38, true, (19899/200000)⟩, ⟨79, true, (115007/1000000)⟩, ⟨36, true, (55867/500000)⟩, ⟨169, true, (314823/1000000)⟩, ⟨139, true, (380761/1000000)⟩, ⟨237, true, (323907/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [19, 88, 54, 98, 79], ⟨359, true, (57341/500000)⟩⟩, ⟨.polynomial 60, [19, 89, 55, 90, 80], ⟨589, true, (22259/200000)⟩⟩, ⟨.polynomial 72, [6, 7, 12, 95, 32], ⟨16, true, (168639/1000000)⟩⟩, ⟨.polynomial 61, [5, 92, 21, 99, 80], ⟨358, true, (100801/1000000)⟩⟩, ⟨.polynomial 62, [17, 2, 21, 93, 80], ⟨489, true, (62981/500000)⟩⟩, ⟨.polynomial 63, [109, 3, 22, 91, 72], ⟨59, true, (5491/50000)⟩⟩, ⟨.polynomial 64, [97, 0, 90, 25, 56, 112, 30], ⟨379, true, (82717/500000)⟩⟩, ⟨.polynomial 65, [53, 1, 43, 113, 91, 25, 31], ⟨789, true, (88399/500000)⟩⟩]
def state19 : List Endpoint := [⟨789, true, (88399/500000)⟩, ⟨379, true, (82717/500000)⟩, ⟨59, true, (5491/50000)⟩, ⟨489, true, (62981/500000)⟩, ⟨358, true, (100801/1000000)⟩, ⟨16, true, (168639/1000000)⟩, ⟨589, true, (22259/200000)⟩, ⟨359, true, (57341/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨789, true, (88399/500000)⟩, ⟨379, true, (82717/500000)⟩, ⟨59, true, (5491/50000)⟩, ⟨489, true, (62981/500000)⟩, ⟨358, true, (100801/1000000)⟩, ⟨16, true, (168639/1000000)⟩, ⟨589, true, (22259/200000)⟩, ⟨359, true, (57341/500000)⟩, ⟨138, true, (62861/500000)⟩, ⟨389, true, (52941/500000)⟩, ⟨38, true, (19899/200000)⟩, ⟨79, true, (115007/1000000)⟩, ⟨36, true, (55867/500000)⟩, ⟨169, true, (314823/1000000)⟩, ⟨139, true, (380761/1000000)⟩, ⟨237, true, (323907/1000000)⟩, ⟨234, true, (366989/1000000)⟩, ⟨69, true, (41827/125000)⟩, ⟨18, true, (395799/1000000)⟩, ⟨56, true, (20427/62500)⟩, ⟨48, true, (404149/1000000)⟩, ⟨45, true, (207/625)⟩, ⟨13, true, (371897/1000000)⟩, ⟨37, false, (277863/500000)⟩, ⟨89, true, (703503/1000000)⟩, ⟨58, true, (716661/1000000)⟩, ⟨35, true, (88251/125000)⟩, ⟨347, true, (107821/500000)⟩, ⟨579, true, (19043/200000)⟩, ⟨67, true, (63837/500000)⟩, ⟨578, true, (14689/62500)⟩, ⟨457, true, (363/2500)⟩, ⟨357, true, (227769/1000000)⟩, ⟨267, true, (24959/250000)⟩, ⟨468, true, (31779/200000)⟩, ⟨156, true, (305257/1000000)⟩, ⟨146, true, (75441/250000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 37, 41, 43, 48, 49, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 13, [72, 74, 36, 81, 71, 18, 48], ⟨126, true, (151303/1000000)⟩⟩, ⟨.polynomial 15, [69, 75, 37, 11, 65, 21, 47], ⟨346, true, (36509/250000)⟩⟩, ⟨.polynomial 16, [67, 76, 37, 12, 66, 27, 48], ⟨356, true, (187857/1000000)⟩⟩, ⟨.polynomial 17, [67, 27, 16, 13, 17, 77, 49], ⟨369, true, (175513/1000000)⟩⟩, ⟨.polynomial 73, [68, 28, 65, 79, 12, 21, 55], ⟨168, true, (17297/125000)⟩⟩, ⟨.polynomial 22, [24, 13, 79, 70, 30, 69, 57], ⟨568, true, (28821/125000)⟩⟩, ⟨.polynomial 23, [90, 2, 77, 86, 88, 72, 47], ⟨46, true, (153017/1000000)⟩⟩, ⟨.polynomial 66, [29, 35, 21, 84, 82, 39, 58], ⟨157, true, (21923/200000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (21923/200000)⟩, ⟨46, true, (153017/1000000)⟩, ⟨568, true, (28821/125000)⟩, ⟨168, true, (17297/125000)⟩, ⟨369, true, (175513/1000000)⟩, ⟨356, true, (187857/1000000)⟩, ⟨346, true, (36509/250000)⟩, ⟨126, true, (151303/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [34, 63, 15, 37, 10, 70, 59], ⟨567, true, (337/3125)⟩⟩, ⟨.polynomial 27, [19, 64, 18, 38, 33, 71, 60], ⟨678, true, (2627/25000)⟩⟩, ⟨.polynomial 67, [26, 65, 76, 43, 80, 72, 51], ⟨467, true, (14763/125000)⟩⟩, ⟨.polynomial 31, [23, 16, 75], ⟨13, true, (373373/1000000)⟩⟩, ⟨.polynomial 32, [24, 41, 74], ⟨37, true, (41551/125000)⟩⟩, ⟨.polynomial 35, [6, 87, 47], ⟨48, true, (25307/62500)⟩⟩, ⟨.polynomial 36, [91, 43, 5], ⟨56, true, (164257/500000)⟩⟩, ⟨.polynomial 37, [62, 89, 9], ⟨56, false, (552927/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, false, (552927/1000000)⟩, ⟨56, true, (164257/500000)⟩, ⟨48, true, (25307/62500)⟩, ⟨37, true, (41551/125000)⟩, ⟨13, true, (373373/1000000)⟩, ⟨467, true, (14763/125000)⟩, ⟨678, true, (2627/25000)⟩, ⟨567, true, (337/3125)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 74, [45, 90, 6], ⟨78, true, (162877/500000)⟩⟩, ⟨.polynomial 38, [46, 28, 72], ⟨69, true, (335681/1000000)⟩⟩, ⟨.polynomial 42, [76, 7, 74], ⟨146, true, (38013/125000)⟩⟩, ⟨.polynomial 43, [11, 10, 75], ⟨156, true, (62091/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 52, 97, 7, 30, 67], ⟨78, false, (545169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [44, 83, 50, 33, 42, 90, 52], ⟨456, true, (1301/8000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [45, 84, 51, 34, 46, 31, 22], ⟨689, true, (220151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 19, 5, 35, 9, 90, 26], ⟨468, true, (40653/250000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (40653/250000)⟩, ⟨689, true, (220151/1000000)⟩, ⟨456, true, (1301/8000)⟩, ⟨78, false, (545169/1000000)⟩, ⟨156, true, (62091/200000)⟩, ⟨146, true, (38013/125000)⟩, ⟨69, true, (335681/1000000)⟩, ⟨78, true, (162877/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [75, 20, 6, 36, 49, 28, 30], ⟨568, true, (230981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [74, 83, 101, 103, 107, 96, 24], ⟨267, true, (501/5000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 17, 55, 103, 101, 83, 39], ⟨179, true, (130309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [74, 2, 101, 12, 53, 37], ⟨36, true, (112201/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [75, 3, 102, 13, 81, 32], ⟨356, false, (1043/2500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [76, 4, 103, 14, 80, 36, 38], ⟨369, false, (76767/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [77, 60, 13, 107, 32, 54], ⟨79, true, (5773/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [76, 86, 0, 60, 57, 28, 38], ⟨357, true, (57529/250000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (57529/250000)⟩, ⟨79, true, (5773/50000)⟩, ⟨369, false, (76767/200000)⟩, ⟨356, false, (1043/2500)⟩, ⟨36, true, (112201/1000000)⟩, ⟨179, true, (130309/1000000)⟩, ⟨267, true, (501/5000)⟩, ⟨568, true, (230981/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨357, true, (57529/250000)⟩, ⟨79, true, (5773/50000)⟩, ⟨369, false, (76767/200000)⟩, ⟨356, false, (1043/2500)⟩, ⟨36, true, (112201/1000000)⟩, ⟨179, true, (130309/1000000)⟩, ⟨267, true, (501/5000)⟩, ⟨568, true, (230981/1000000)⟩, ⟨468, true, (40653/250000)⟩, ⟨689, true, (220151/1000000)⟩, ⟨456, true, (1301/8000)⟩, ⟨78, false, (545169/1000000)⟩, ⟨156, true, (62091/200000)⟩, ⟨146, true, (38013/125000)⟩, ⟨69, true, (335681/1000000)⟩, ⟨37, true, (41551/125000)⟩, ⟨13, true, (373373/1000000)⟩, ⟨678, true, (2627/25000)⟩, ⟨567, true, (337/3125)⟩, ⟨46, true, (153017/1000000)⟩, ⟨168, true, (17297/125000)⟩, ⟨369, true, (175513/1000000)⟩, ⟨346, true, (36509/250000)⟩, ⟨379, true, (82717/500000)⟩, ⟨59, true, (5491/50000)⟩, ⟨358, true, (100801/1000000)⟩, ⟨589, true, (22259/200000)⟩, ⟨359, true, (57341/500000)⟩, ⟨38, true, (19899/200000)⟩, ⟨237, true, (323907/1000000)⟩, ⟨45, true, (207/625)⟩, ⟨58, true, (716661/1000000)⟩, ⟨347, true, (107821/500000)⟩, ⟨67, true, (63837/500000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 22, 23, 25, 27, 28, 30, 33, 34, 36, 38, 39, 42, 47, 53, 57, 59, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [42, 52, 1, 33, 30, 10, 56], ⟨457, true, (73967/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [43, 53, 2, 34, 32, 8, 27], ⟨578, true, (59719/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 19, 73, 35, 84, 31, 72], ⟨236, true, (13239/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [44, 12, 17, 74, 47, 27], ⟨56, false, (551691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 26, 72, 1, 84, 20, 80], ⟨16, true, (84909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 27, 73, 2, 39, 20, 80], ⟨67, true, (32231/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 61, 66, 38, 33, 62, 60], ⟨579, true, (953/10000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [43, 59, 12, 60, 72, 29, 70], ⟨347, true, (43529/200000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (43529/200000)⟩, ⟨579, true, (953/10000)⟩, ⟨67, true, (32231/250000)⟩, ⟨16, true, (84909/500000)⟩, ⟨56, false, (551691/1000000)⟩, ⟨236, true, (13239/100000)⟩, ⟨578, true, (59719/250000)⟩, ⟨457, true, (73967/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [67, 26], ⟨35, true, (70769/100000)⟩⟩, ⟨.polynomial 45, [27, 26], ⟨58, true, (71977/100000)⟩⟩, ⟨.polynomial 46, [27, 62], ⟨89, true, (70493/100000)⟩⟩, ⟨.polynomial 47, [61, 85, 11], ⟨37, false, (553379/1000000)⟩⟩, ⟨.polynomial 48, [16, 7, 73], ⟨13, true, (375019/1000000)⟩⟩, ⟨.polynomial 50, [88, 87, 12], ⟨45, true, (166967/500000)⟩⟩, ⟨.polynomial 51, [33, 85, 22], ⟨48, true, (408629/1000000)⟩⟩, ⟨.polynomial 52, [89, 9, 33], ⟨56, true, (82441/250000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (82441/250000)⟩, ⟨48, true, (408629/1000000)⟩, ⟨45, true, (166967/500000)⟩, ⟨13, true, (375019/1000000)⟩, ⟨37, false, (553379/1000000)⟩, ⟨89, true, (70493/100000)⟩, ⟨58, true, (71977/100000)⟩, ⟨35, true, (70769/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [11, 87, 36], ⟨18, true, (200597/500000)⟩⟩, ⟨.polynomial 54, [11, 18, 69], ⟨69, true, (42173/125000)⟩⟩, ⟨.polynomial 68, [12, 89, 35], ⟨78, true, (81751/250000)⟩⟩, ⟨.polynomial 0, [16, 87, 41], ⟨234, true, (185713/500000)⟩⟩, ⟨.polynomial 55, [17, 26, 79], ⟨237, true, (32559/100000)⟩⟩, ⟨.polynomial 56, [81, 44, 26], ⟨139, true, (388743/1000000)⟩⟩, ⟨.polynomial 57, [75, 27, 74], ⟨169, true, (316309/1000000)⟩⟩, ⟨.polynomial 1, [14, 94, 51, 7, 67], ⟨36, true, (56261/500000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (56261/500000)⟩, ⟨169, true, (316309/1000000)⟩, ⟨139, true, (388743/1000000)⟩, ⟨237, true, (32559/100000)⟩, ⟨234, true, (185713/500000)⟩, ⟨78, true, (81751/250000)⟩, ⟨69, true, (42173/125000)⟩, ⟨18, true, (200597/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [98, 13, 48, 5, 68], ⟨79, true, (14471/125000)⟩⟩, ⟨.polynomial 70, [107, 50, 16, 95, 64], ⟨38, true, (19971/200000)⟩⟩, ⟨.polynomial 4, [0, 89, 103, 90, 77], ⟨389, true, (21197/200000)⟩⟩, ⟨.polynomial 71, [89, 85, 52, 88, 30], ⟨138, true, (128973/1000000)⟩⟩, ⟨.polynomial 7, [19, 84, 52, 94, 75], ⟨359, true, (115041/1000000)⟩⟩, ⟨.polynomial 60, [19, 85, 53, 86, 76], ⟨589, true, (55907/500000)⟩⟩, ⟨.polynomial 72, [6, 7, 12, 91, 32], ⟨16, true, (174471/1000000)⟩⟩, ⟨.polynomial 61, [5, 88, 21, 95, 76], ⟨358, true, (10123/100000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (10123/100000)⟩, ⟨16, true, (174471/1000000)⟩, ⟨589, true, (55907/500000)⟩, ⟨359, true, (115041/1000000)⟩, ⟨138, true, (128973/1000000)⟩, ⟨389, true, (21197/200000)⟩, ⟨38, true, (19971/200000)⟩, ⟨79, true, (14471/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [17, 2, 21, 89, 76], ⟨489, true, (31731/250000)⟩⟩, ⟨.polynomial 63, [105, 3, 22, 87, 68], ⟨59, true, (55041/500000)⟩⟩, ⟨.polynomial 64, [93, 0, 86, 25, 55, 108, 30], ⟨379, true, (2093/12500)⟩⟩, ⟨.polynomial 65, [52, 1, 44, 109, 87, 25, 31], ⟨789, true, (44853/250000)⟩⟩, ⟨.polynomial 13, [105, 107, 49, 114, 104, 19, 81], ⟨126, true, (76149/500000)⟩⟩, ⟨.polynomial 15, [102, 108, 50, 11, 98, 22, 80], ⟨346, true, (36761/250000)⟩⟩, ⟨.polynomial 16, [100, 109, 50, 12, 99, 28, 81], ⟨356, true, (47269/250000)⟩⟩, ⟨.polynomial 17, [100, 28, 16, 13, 17, 110, 82], ⟨369, true, (177023/1000000)⟩⟩]
def state28 : List Endpoint := [⟨369, true, (177023/1000000)⟩, ⟨356, true, (47269/250000)⟩, ⟨346, true, (36761/250000)⟩, ⟨126, true, (76149/500000)⟩, ⟨789, true, (44853/250000)⟩, ⟨379, true, (2093/12500)⟩, ⟨59, true, (55041/500000)⟩, ⟨489, true, (31731/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨369, true, (177023/1000000)⟩, ⟨356, true, (47269/250000)⟩, ⟨346, true, (36761/250000)⟩, ⟨126, true, (76149/500000)⟩, ⟨789, true, (44853/250000)⟩, ⟨379, true, (2093/12500)⟩, ⟨59, true, (55041/500000)⟩, ⟨489, true, (31731/250000)⟩, ⟨358, true, (10123/100000)⟩, ⟨16, true, (174471/1000000)⟩, ⟨589, true, (55907/500000)⟩, ⟨359, true, (115041/1000000)⟩, ⟨138, true, (128973/1000000)⟩, ⟨389, true, (21197/200000)⟩, ⟨38, true, (19971/200000)⟩, ⟨79, true, (14471/125000)⟩, ⟨36, true, (56261/500000)⟩, ⟨169, true, (316309/1000000)⟩, ⟨139, true, (388743/1000000)⟩, ⟨237, true, (32559/100000)⟩, ⟨234, true, (185713/500000)⟩, ⟨69, true, (42173/125000)⟩, ⟨56, true, (82441/250000)⟩, ⟨48, true, (408629/1000000)⟩, ⟨45, true, (166967/500000)⟩, ⟨13, true, (375019/1000000)⟩, ⟨37, false, (553379/1000000)⟩, ⟨89, true, (70493/100000)⟩, ⟨58, true, (71977/100000)⟩, ⟨35, true, (70769/100000)⟩, ⟨347, true, (43529/200000)⟩, ⟨579, true, (953/10000)⟩, ⟨67, true, (32231/250000)⟩, ⟨578, true, (59719/250000)⟩, ⟨457, true, (73967/500000)⟩, ⟨357, true, (57529/250000)⟩, ⟨267, true, (501/5000)⟩, ⟨468, true, (40653/250000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 46, 48, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [65, 27, 62, 76, 12, 21, 52], ⟨168, true, (28051/200000)⟩⟩, ⟨.polynomial 22, [23, 13, 76, 67, 29, 66, 54], ⟨568, true, (233189/1000000)⟩⟩, ⟨.polynomial 23, [86, 2, 74, 82, 84, 69, 44], ⟨46, true, (30669/200000)⟩⟩, ⟨.polynomial 66, [28, 34, 21, 81, 79, 38, 55], ⟨157, true, (6947/62500)⟩⟩, ⟨.polynomial 26, [33, 60, 15, 36, 10, 67, 56], ⟨567, true, (54141/500000)⟩⟩, ⟨.polynomial 27, [19, 61, 18, 37, 32, 68, 57], ⟨678, true, (26363/250000)⟩⟩, ⟨.polynomial 67, [26, 62, 73, 42, 77, 69, 48], ⟨467, true, (59383/500000)⟩⟩, ⟨.polynomial 75, [31, 11, 68, 22, 30, 38, 55], ⟨479, true, (125067/1000000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (125067/1000000)⟩, ⟨467, true, (59383/500000)⟩, ⟨678, true, (26363/250000)⟩, ⟨567, true, (54141/500000)⟩, ⟨157, true, (6947/62500)⟩, ⟨46, true, (30669/200000)⟩, ⟨568, true, (233189/1000000)⟩, ⟨168, true, (28051/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 32, [24, 40, 71], ⟨37, true, (167223/500000)⟩⟩, ⟨.polynomial 35, [6, 84, 46], ⟨48, true, (408957/1000000)⟩⟩, ⟨.polynomial 36, [88, 42, 5], ⟨56, true, (165103/500000)⟩⟩, ⟨.polynomial 37, [59, 86, 9], ⟨56, false, (275153/500000)⟩⟩, ⟨.polynomial 76, [21, 87, 11], ⟨18, true, (203863/500000)⟩⟩, ⟨.polynomial 74, [45, 88, 7], ⟨78, true, (20461/62500)⟩⟩, ⟨.polynomial 38, [46, 29, 70], ⟨69, true, (84423/250000)⟩⟩, ⟨.polynomial 42, [74, 8, 72], ⟨146, true, (152383/500000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (152383/500000)⟩, ⟨69, true, (84423/250000)⟩, ⟨78, true, (20461/62500)⟩, ⟨18, true, (203863/500000)⟩, ⟨56, false, (275153/500000)⟩, ⟨56, true, (165103/500000)⟩, ⟨48, true, (408957/1000000)⟩, ⟨37, true, (167223/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [12, 11, 73], ⟨156, true, (156217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [71, 52, 95, 8, 31, 65], ⟨78, false, (542783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [44, 81, 50, 34, 42, 88, 52], ⟨456, true, (163837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [45, 82, 51, 35, 46, 32, 23], ⟨689, true, (221573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 20, 5, 36, 10, 88, 27], ⟨468, true, (82093/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [71, 80, 98, 100, 103, 93, 24], ⟨267, true, (100323/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 17, 54, 100, 98, 80, 39], ⟨179, true, (65369/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 21, 98, 12, 52, 37], ⟨36, true, (28177/250000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (28177/250000)⟩, ⟨179, true, (65369/500000)⟩, ⟨267, true, (100323/1000000)⟩, ⟨468, true, (82093/500000)⟩, ⟨689, true, (221573/1000000)⟩, ⟨456, true, (163837/1000000)⟩, ⟨78, false, (542783/1000000)⟩, ⟨156, true, (156217/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [72, 22, 99, 13, 78, 32], ⟨356, false, (25947/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [73, 23, 100, 14, 77, 36, 38], ⟨369, false, (190967/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [74, 59, 12, 104, 32, 53], ⟨79, true, (14489/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [73, 83, 0, 59, 56, 28, 38], ⟨357, true, (230941/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [74, 84, 1, 60, 52, 9, 88], ⟨457, true, (148709/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [75, 85, 2, 61, 57, 27, 39], ⟨578, true, (7509/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 24, 105, 62, 115, 49, 104], ⟨236, true, (132851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [76, 11, 16, 106, 79, 37], ⟨56, false, (550241/1000000)⟩⟩]
def state32 : List Endpoint := [⟨56, false, (550241/1000000)⟩, ⟨236, true, (132851/1000000)⟩, ⟨578, true, (7509/31250)⟩, ⟨457, true, (148709/1000000)⟩, ⟨357, true, (230941/1000000)⟩, ⟨79, true, (14489/125000)⟩, ⟨369, false, (190967/500000)⟩, ⟨356, false, (25947/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨56, false, (550241/1000000)⟩, ⟨236, true, (132851/1000000)⟩, ⟨578, true, (7509/31250)⟩, ⟨457, true, (148709/1000000)⟩, ⟨357, true, (230941/1000000)⟩, ⟨79, true, (14489/125000)⟩, ⟨369, false, (190967/500000)⟩, ⟨356, false, (25947/62500)⟩, ⟨36, true, (28177/250000)⟩, ⟨179, true, (65369/500000)⟩, ⟨267, true, (100323/1000000)⟩, ⟨468, true, (82093/500000)⟩, ⟨689, true, (221573/1000000)⟩, ⟨156, true, (156217/500000)⟩, ⟨146, true, (152383/500000)⟩, ⟨18, true, (203863/500000)⟩, ⟨37, true, (167223/500000)⟩, ⟨479, true, (125067/1000000)⟩, ⟨678, true, (26363/250000)⟩, ⟨567, true, (54141/500000)⟩, ⟨46, true, (30669/200000)⟩, ⟨369, true, (177023/1000000)⟩, ⟨346, true, (36761/250000)⟩, ⟨379, true, (2093/12500)⟩, ⟨59, true, (55041/500000)⟩, ⟨358, true, (10123/100000)⟩, ⟨16, true, (174471/1000000)⟩, ⟨359, true, (115041/1000000)⟩, ⟨38, true, (19971/200000)⟩, ⟨347, true, (43529/200000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 23, 24, 26, 27, 29, 32, 34, 37, 38, 40, 41, 43, 46, 62, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [36, 22, 61, 1, 30, 16, 68], ⟨67, true, (64613/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 50, 55, 30, 28, 51, 49], ⟨579, true, (47669/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [34, 48, 11, 49, 61, 24, 59], ⟨347, true, (54573/250000)⟩⟩, ⟨.polynomial 44, [56, 22], ⟨35, true, (177033/250000)⟩⟩, ⟨.polynomial 45, [23, 22], ⟨58, true, (90073/125000)⟩⟩, ⟨.polynomial 46, [23, 51], ⟨89, true, (352651/500000)⟩⟩, ⟨.polynomial 77, [14, 26, 28], ⟨34, true, (413097/1000000)⟩⟩, ⟨.polynomial 47, [51, 74, 11], ⟨37, false, (276277/500000)⟩⟩]
def state33 : List Endpoint := [⟨37, false, (276277/500000)⟩, ⟨34, true, (413097/1000000)⟩, ⟨89, true, (352651/500000)⟩, ⟨58, true, (90073/125000)⟩, ⟨35, true, (177033/250000)⟩, ⟨347, true, (54573/250000)⟩, ⟨579, true, (47669/500000)⟩, ⟨67, true, (64613/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [16, 34, 63], ⟨13, true, (380179/1000000)⟩⟩, ⟨.polynomial 50, [77, 76, 12], ⟨45, true, (334709/1000000)⟩⟩, ⟨.polynomial 51, [30, 74, 21], ⟨48, true, (410531/1000000)⟩⟩, ⟨.polynomial 78, [79, 16, 28], ⟨49, true, (333979/1000000)⟩⟩, ⟨.polynomial 52, [79, 11, 31], ⟨56, true, (82627/250000)⟩⟩, ⟨.polynomial 54, [12, 18, 59], ⟨69, true, (169069/500000)⟩⟩, ⟨.polynomial 68, [13, 78, 32], ⟨78, true, (163839/500000)⟩⟩, ⟨.polynomial 55, [16, 25, 68], ⟨237, true, (163087/500000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (163087/500000)⟩, ⟨78, true, (163839/500000)⟩, ⟨69, true, (169069/500000)⟩, ⟨56, true, (82627/250000)⟩, ⟨49, true, (333979/1000000)⟩, ⟨48, true, (410531/1000000)⟩, ⟨45, true, (334709/1000000)⟩, ⟨13, true, (380179/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 56, [70, 39, 25], ⟨139, true, (195589/500000)⟩⟩, ⟨.polynomial 57, [64, 26, 63], ⟨169, true, (158369/500000)⟩⟩, ⟨.polynomial 1, [14, 82, 46, 5, 56], ⟨36, true, (112789/1000000)⟩⟩, ⟨.polynomial 69, [86, 13, 43, 4, 57], ⟨79, true, (115989/1000000)⟩⟩, ⟨.polynomial 70, [94, 45, 16, 83, 55], ⟨38, true, (49981/500000)⟩⟩, ⟨.polynomial 4, [0, 78, 90, 79, 66], ⟨389, true, (21203/200000)⟩⟩, ⟨.polynomial 71, [78, 74, 47, 77, 29], ⟨138, true, (25941/200000)⟩⟩, ⟨.polynomial 7, [19, 73, 47, 83, 64], ⟨359, true, (115147/1000000)⟩⟩]
def state35 : List Endpoint := [⟨359, true, (115147/1000000)⟩, ⟨138, true, (25941/200000)⟩, ⟨389, true, (21203/200000)⟩, ⟨38, true, (49981/500000)⟩, ⟨79, true, (115989/1000000)⟩, ⟨36, true, (112789/1000000)⟩, ⟨169, true, (158369/500000)⟩, ⟨139, true, (195589/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [19, 74, 48, 75, 65], ⟨589, true, (111959/1000000)⟩⟩, ⟨.polynomial 72, [6, 7, 11, 80, 31], ⟨16, true, (175871/1000000)⟩⟩, ⟨.polynomial 61, [5, 77, 21, 84, 65], ⟨358, true, (101343/1000000)⟩⟩, ⟨.polynomial 62, [16, 2, 21, 78, 65], ⟨489, true, (63637/500000)⟩⟩, ⟨.polynomial 63, [93, 3, 22, 76, 59], ⟨59, true, (13769/125000)⟩⟩, ⟨.polynomial 64, [82, 0, 75, 25, 50, 96, 29], ⟨379, true, (168223/1000000)⟩⟩, ⟨.polynomial 65, [48, 1, 42, 97, 76, 25, 30], ⟨789, true, (3607/20000)⟩⟩, ⟨.polynomial 13, [93, 95, 45, 101, 92, 46, 70], ⟨126, true, (76599/500000)⟩⟩]
def state36 : List Endpoint := [⟨126, true, (76599/500000)⟩, ⟨789, true, (3607/20000)⟩, ⟨379, true, (168223/1000000)⟩, ⟨59, true, (13769/125000)⟩, ⟨489, true, (63637/500000)⟩, ⟨358, true, (101343/1000000)⟩, ⟨16, true, (175871/1000000)⟩, ⟨589, true, (111959/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [91, 96, 46, 11, 87, 21, 69], ⟨346, true, (14741/100000)⟩⟩, ⟨.polynomial 16, [89, 97, 46, 12, 88, 28, 70], ⟨356, true, (189483/1000000)⟩⟩, ⟨.polynomial 17, [89, 28, 16, 13, 17, 98, 71], ⟨369, true, (2773/15625)⟩⟩, ⟨.polynomial 73, [90, 29, 87, 100, 12, 21, 77], ⟨168, true, (140707/1000000)⟩⟩, ⟨.polynomial 22, [23, 13, 100, 92, 31, 91, 79], ⟨568, true, (46763/200000)⟩⟩, ⟨.polynomial 23, [110, 2, 98, 106, 108, 94, 71], ⟨46, true, (76721/500000)⟩⟩, ⟨.polynomial 66, [29, 36, 21, 105, 103, 42, 80], ⟨157, true, (28029/250000)⟩⟩, ⟨.polynomial 79, [32, 85, 96, 38, 27, 92, 81], ⟨467, true, (23851/200000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (23851/200000)⟩, ⟨157, true, (28029/250000)⟩, ⟨46, true, (76721/500000)⟩, ⟨568, true, (46763/200000)⟩, ⟨168, true, (140707/1000000)⟩, ⟨369, true, (2773/15625)⟩, ⟨356, true, (189483/1000000)⟩, ⟨346, true, (14741/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨467, true, (23851/200000)⟩, ⟨157, true, (28029/250000)⟩, ⟨46, true, (76721/500000)⟩, ⟨568, true, (46763/200000)⟩, ⟨168, true, (140707/1000000)⟩, ⟨369, true, (2773/15625)⟩, ⟨356, true, (189483/1000000)⟩, ⟨346, true, (14741/100000)⟩, ⟨126, true, (76599/500000)⟩, ⟨789, true, (3607/20000)⟩, ⟨379, true, (168223/1000000)⟩, ⟨59, true, (13769/125000)⟩, ⟨489, true, (63637/500000)⟩, ⟨358, true, (101343/1000000)⟩, ⟨16, true, (175871/1000000)⟩, ⟨589, true, (111959/1000000)⟩, ⟨359, true, (115147/1000000)⟩, ⟨389, true, (21203/200000)⟩, ⟨38, true, (49981/500000)⟩, ⟨79, true, (115989/1000000)⟩, ⟨36, true, (112789/1000000)⟩, ⟨169, true, (158369/500000)⟩, ⟨237, true, (163087/500000)⟩, ⟨48, true, (410531/1000000)⟩, ⟨45, true, (334709/1000000)⟩, ⟨37, false, (276277/500000)⟩, ⟨89, true, (352651/500000)⟩, ⟨58, true, (90073/125000)⟩, ⟨35, true, (177033/250000)⟩, ⟨347, true, (54573/250000)⟩, ⟨579, true, (47669/500000)⟩, ⟨67, true, (64613/500000)⟩, ⟨578, true, (7509/31250)⟩, ⟨457, true, (148709/1000000)⟩, ⟨357, true, (230941/1000000)⟩, ⟨468, true, (82093/500000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 29, 30, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 26, [28, 52, 16, 31, 11, 59, 48], ⟨567, true, (27099/250000)⟩⟩, ⟨.polynomial 27, [19, 53, 18, 32, 27, 60, 49], ⟨678, true, (105547/1000000)⟩⟩, ⟨.polynomial 75, [26, 11, 59, 21, 25, 32, 46], ⟨479, true, (125831/1000000)⟩⟩, ⟨.polynomial 32, [23, 34, 62], ⟨37, true, (67003/200000)⟩⟩, ⟨.polynomial 80, [24, 52, 9], ⟨69, false, (549069/1000000)⟩⟩, ⟨.polynomial 35, [7, 75, 40], ⟨48, true, (102657/250000)⟩⟩, ⟨.polynomial 36, [79, 37, 5], ⟨56, true, (165311/500000)⟩⟩, ⟨.polynomial 37, [51, 77, 10], ⟨56, false, (6871/12500)⟩⟩]
def state38 : List Endpoint := [⟨56, false, (6871/12500)⟩, ⟨56, true, (165311/500000)⟩, ⟨48, true, (102657/250000)⟩, ⟨69, false, (549069/1000000)⟩, ⟨37, true, (67003/200000)⟩, ⟨479, true, (125831/1000000)⟩, ⟨678, true, (105547/1000000)⟩, ⟨567, true, (27099/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 76, [22, 78, 12], ⟨18, true, (204789/500000)⟩⟩, ⟨.polynomial 74, [40, 79, 7], ⟨78, true, (327773/1000000)⟩⟩, ⟨.polynomial 38, [41, 29, 62], ⟨69, true, (67643/200000)⟩⟩, ⟨.polynomial 42, [66, 11, 64], ⟨146, true, (61051/200000)⟩⟩, ⟨.polynomial 43, [13, 11, 65], ⟨156, true, (39189/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 47, 86, 9, 31, 57], ⟨78, false, (541947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [39, 73, 45, 34, 38, 80, 47], ⟨456, true, (164197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [40, 74, 46, 35, 42, 28, 47], ⟨568, true, (29241/125000)⟩⟩]
def state39 : List Endpoint := [⟨568, true, (29241/125000)⟩, ⟨456, true, (164197/1000000)⟩, ⟨78, false, (541947/1000000)⟩, ⟨156, true, (39189/125000)⟩, ⟨146, true, (61051/200000)⟩, ⟨69, true, (67643/200000)⟩, ⟨78, true, (327773/1000000)⟩, ⟨18, true, (204789/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [41, 75, 47, 36, 42, 33, 25], ⟨689, true, (111027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [65, 22, 6, 37, 11, 81, 29], ⟨468, true, (82383/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 73, 90, 92, 95, 85, 26], ⟨267, true, (50217/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 18, 50, 92, 90, 73, 40], ⟨179, true, (65427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [64, 4, 90, 13, 48, 38], ⟨36, true, (56421/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 5, 91, 14, 65], ⟨56, false, (549567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [66, 6, 92, 15, 72, 35], ⟨356, false, (82929/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [67, 7, 93, 16, 71, 39, 40], ⟨369, false, (381463/1000000)⟩⟩]
def state40 : List Endpoint := [⟨369, false, (381463/1000000)⟩, ⟨356, false, (82929/200000)⟩, ⟨56, false, (549567/1000000)⟩, ⟨36, true, (56421/500000)⟩, ⟨179, true, (65427/500000)⟩, ⟨267, true, (50217/500000)⟩, ⟨468, true, (82383/500000)⟩, ⟨689, true, (111027/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [68, 56, 14, 97, 35, 50], ⟨79, true, (29007/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [20, 77, 0, 56, 53, 31, 41], ⟨357, true, (231293/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [21, 78, 1, 57, 50, 11, 82], ⟨457, true, (29797/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [22, 79, 2, 58, 21, 9, 39], ⟨478, true, (18319/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [23, 80, 3, 59, 55, 12, 43], ⟨578, true, (12041/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 27, 99, 60, 109, 51, 98], ⟨236, true, (133013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 37, 97, 0, 66, 26, 104], ⟨67, true, (4041/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 86, 91, 60, 47, 87, 85], ⟨579, true, (95349/1000000)⟩⟩]
def state41 : List Endpoint := [⟨579, true, (95349/1000000)⟩, ⟨67, true, (4041/31250)⟩, ⟨236, true, (133013/1000000)⟩, ⟨578, true, (12041/50000)⟩, ⟨478, true, (18319/100000)⟩, ⟨457, true, (29797/200000)⟩, ⟨357, true, (231293/1000000)⟩, ⟨79, true, (29007/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨579, true, (95349/1000000)⟩, ⟨67, true, (4041/31250)⟩, ⟨236, true, (133013/1000000)⟩, ⟨578, true, (12041/50000)⟩, ⟨478, true, (18319/100000)⟩, ⟨457, true, (29797/200000)⟩, ⟨357, true, (231293/1000000)⟩, ⟨79, true, (29007/250000)⟩, ⟨369, false, (381463/1000000)⟩, ⟨356, false, (82929/200000)⟩, ⟨56, false, (549567/1000000)⟩, ⟨36, true, (56421/500000)⟩, ⟨179, true, (65427/500000)⟩, ⟨267, true, (50217/500000)⟩, ⟨468, true, (82383/500000)⟩, ⟨689, true, (111027/500000)⟩, ⟨156, true, (39189/125000)⟩, ⟨146, true, (61051/200000)⟩, ⟨18, true, (204789/500000)⟩, ⟨479, true, (125831/1000000)⟩, ⟨678, true, (105547/1000000)⟩, ⟨567, true, (27099/250000)⟩, ⟨46, true, (76721/500000)⟩, ⟨369, true, (2773/15625)⟩, ⟨346, true, (14741/100000)⟩, ⟨379, true, (168223/1000000)⟩, ⟨59, true, (13769/125000)⟩, ⟨358, true, (101343/1000000)⟩, ⟨16, true, (175871/1000000)⟩, ⟨38, true, (49981/500000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 23, 29, 30, 31, 34, 37, 39, 42, 43, 45, 46, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [32, 46, 12, 47, 59, 24, 57], ⟨347, true, (218527/1000000)⟩⟩, ⟨.polynomial 44, [54, 22], ⟨35, true, (354123/500000)⟩⟩, ⟨.polynomial 45, [23, 22], ⟨58, true, (720793/1000000)⟩⟩, ⟨.polynomial 46, [23, 49], ⟨89, true, (705397/1000000)⟩⟩, ⟨.polynomial 77, [15, 26, 28], ⟨34, true, (206847/500000)⟩⟩, ⟨.polynomial 47, [49, 72, 11], ⟨37, false, (276101/500000)⟩⟩, ⟨.polynomial 48, [17, 34, 61], ⟨13, true, (381713/1000000)⟩⟩, ⟨.polynomial 50, [75, 74, 12], ⟨45, true, (66997/200000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (66997/200000)⟩, ⟨13, true, (381713/1000000)⟩, ⟨37, false, (276101/500000)⟩, ⟨34, true, (206847/500000)⟩, ⟨89, true, (705397/1000000)⟩, ⟨58, true, (720793/1000000)⟩, ⟨35, true, (354123/500000)⟩, ⟨347, true, (218527/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [30, 72, 22], ⟨48, true, (51401/125000)⟩⟩, ⟨.polynomial 78, [77, 16, 28], ⟨49, true, (334859/1000000)⟩⟩, ⟨.polynomial 52, [77, 11, 31], ⟨56, true, (82677/250000)⟩⟩, ⟨.polynomial 54, [12, 18, 57], ⟨69, true, (16917/50000)⟩⟩, ⟨.polynomial 68, [13, 76, 32], ⟨78, true, (327859/1000000)⟩⟩, ⟨.polynomial 55, [15, 26, 66], ⟨237, true, (326447/1000000)⟩⟩, ⟨.polynomial 56, [68, 39, 26], ⟨139, true, (392077/1000000)⟩⟩, ⟨.polynomial 57, [62, 27, 61], ⟨169, true, (158427/500000)⟩⟩]
def state43 : List Endpoint := [⟨169, true, (158427/500000)⟩, ⟨139, true, (392077/1000000)⟩, ⟨237, true, (326447/1000000)⟩, ⟨78, true, (327859/1000000)⟩, ⟨69, true, (16917/50000)⟩, ⟨56, true, (82677/250000)⟩, ⟨49, true, (334859/1000000)⟩, ⟨48, true, (51401/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 1, [14, 80, 45, 5, 54], ⟨36, true, (3527/31250)⟩⟩, ⟨.polynomial 69, [84, 13, 43, 4, 55], ⟨79, true, (7253/62500)⟩⟩, ⟨.polynomial 70, [92, 45, 16, 81, 53], ⟨38, true, (9999/100000)⟩⟩, ⟨.polynomial 4, [0, 76, 88, 77, 64], ⟨389, true, (106023/1000000)⟩⟩, ⟨.polynomial 71, [76, 72, 47, 75, 29], ⟨138, true, (129889/1000000)⟩⟩, ⟨.polynomial 7, [19, 71, 47, 81, 62], ⟨359, true, (4607/40000)⟩⟩, ⟨.polynomial 60, [19, 72, 48, 73, 63], ⟨589, true, (27999/250000)⟩⟩, ⟨.polynomial 72, [6, 7, 11, 78, 31], ⟨16, true, (88117/500000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (88117/500000)⟩, ⟨589, true, (27999/250000)⟩, ⟨359, true, (4607/40000)⟩, ⟨138, true, (129889/1000000)⟩, ⟨389, true, (106023/1000000)⟩, ⟨38, true, (9999/100000)⟩, ⟨79, true, (7253/62500)⟩, ⟨36, true, (3527/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [5, 75, 21, 82, 63], ⟨358, true, (101373/1000000)⟩⟩, ⟨.polynomial 62, [16, 2, 21, 76, 63], ⟨489, true, (31847/250000)⟩⟩, ⟨.polynomial 63, [91, 3, 22, 74, 57], ⟨59, true, (11017/100000)⟩⟩, ⟨.polynomial 64, [80, 0, 73, 25, 50, 94, 37], ⟨379, true, (10533/62500)⟩⟩, ⟨.polynomial 65, [48, 1, 43, 95, 74, 25, 38], ⟨789, true, (180711/1000000)⟩⟩, ⟨.polynomial 13, [91, 93, 46, 99, 90, 47, 68], ⟨126, true, (19187/125000)⟩⟩, ⟨.polynomial 15, [89, 94, 47, 11, 85, 21, 67], ⟨346, true, (14757/100000)⟩⟩, ⟨.polynomial 16, [87, 95, 47, 12, 86, 28, 68], ⟨356, true, (5927/31250)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (5927/31250)⟩, ⟨346, true, (14757/100000)⟩, ⟨126, true, (19187/125000)⟩, ⟨789, true, (180711/1000000)⟩, ⟨379, true, (10533/62500)⟩, ⟨59, true, (11017/100000)⟩, ⟨489, true, (31847/250000)⟩, ⟨358, true, (101373/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 17, [87, 28, 16, 13, 17, 96, 69], ⟨369, true, (88811/500000)⟩⟩, ⟨.polynomial 73, [88, 29, 85, 98, 12, 21, 75], ⟨168, true, (140823/1000000)⟩⟩, ⟨.polynomial 22, [23, 13, 98, 90, 31, 89, 77], ⟨568, true, (29247/125000)⟩⟩, ⟨.polynomial 23, [108, 2, 96, 104, 106, 92, 69], ⟨46, true, (76737/500000)⟩⟩, ⟨.polynomial 66, [29, 36, 21, 103, 101, 42, 78], ⟨157, true, (56217/500000)⟩⟩, ⟨.polynomial 79, [32, 83, 94, 38, 27, 90, 79], ⟨467, true, (119443/1000000)⟩⟩, ⟨.polynomial 26, [36, 84, 16, 39, 11, 91, 80], ⟨567, true, (108427/1000000)⟩⟩, ⟨.polynomial 27, [20, 85, 19, 40, 35, 92, 81], ⟨678, true, (105573/1000000)⟩⟩]
def state46 : List Endpoint := [⟨678, true, (105573/1000000)⟩, ⟨567, true, (108427/1000000)⟩, ⟨467, true, (119443/1000000)⟩, ⟨157, true, (56217/500000)⟩, ⟨46, true, (76737/500000)⟩, ⟨568, true, (29247/125000)⟩, ⟨168, true, (140823/1000000)⟩, ⟨369, true, (88811/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨678, true, (105573/1000000)⟩, ⟨567, true, (108427/1000000)⟩, ⟨467, true, (119443/1000000)⟩, ⟨157, true, (56217/500000)⟩, ⟨46, true, (76737/500000)⟩, ⟨568, true, (29247/125000)⟩, ⟨168, true, (140823/1000000)⟩, ⟨369, true, (88811/500000)⟩, ⟨356, true, (5927/31250)⟩, ⟨346, true, (14757/100000)⟩, ⟨126, true, (19187/125000)⟩, ⟨789, true, (180711/1000000)⟩, ⟨379, true, (10533/62500)⟩, ⟨59, true, (11017/100000)⟩, ⟨489, true, (31847/250000)⟩, ⟨358, true, (101373/1000000)⟩, ⟨16, true, (88117/500000)⟩, ⟨589, true, (27999/250000)⟩, ⟨359, true, (4607/40000)⟩, ⟨389, true, (106023/1000000)⟩, ⟨38, true, (9999/100000)⟩, ⟨79, true, (7253/62500)⟩, ⟨36, true, (3527/31250)⟩, ⟨169, true, (158427/500000)⟩, ⟨237, true, (326447/1000000)⟩, ⟨48, true, (51401/125000)⟩, ⟨45, true, (66997/200000)⟩, ⟨37, false, (276101/500000)⟩, ⟨89, true, (705397/1000000)⟩, ⟨58, true, (720793/1000000)⟩, ⟨35, true, (354123/500000)⟩, ⟨347, true, (218527/1000000)⟩, ⟨579, true, (95349/1000000)⟩, ⟨67, true, (4041/31250)⟩, ⟨578, true, (12041/50000)⟩, ⟨478, true, (18319/100000)⟩, ⟨457, true, (29797/200000)⟩, ⟨357, true, (231293/1000000)⟩, ⟨468, true, (82383/500000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 31, 32, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 75, [26, 11, 59, 21, 25, 32, 47], ⟨479, true, (126111/1000000)⟩⟩, ⟨.polynomial 32, [23, 34, 62], ⟨37, true, (41897/125000)⟩⟩, ⟨.polynomial 80, [24, 53, 9], ⟨69, false, (137211/250000)⟩⟩, ⟨.polynomial 35, [7, 75, 41], ⟨48, true, (10281/25000)⟩⟩, ⟨.polynomial 36, [79, 37, 5], ⟨56, true, (330739/1000000)⟩⟩, ⟨.polynomial 37, [52, 77, 10], ⟨56, false, (549519/1000000)⟩⟩, ⟨.polynomial 76, [22, 78, 12], ⟨18, true, (410057/1000000)⟩⟩, ⟨.polynomial 74, [40, 79, 7], ⟨78, true, (65577/200000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (65577/200000)⟩, ⟨18, true, (410057/1000000)⟩, ⟨56, false, (549519/1000000)⟩, ⟨56, true, (330739/1000000)⟩, ⟨48, true, (10281/25000)⟩, ⟨69, false, (137211/250000)⟩, ⟨37, true, (41897/125000)⟩, ⟨479, true, (126111/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [65, 10, 63], ⟨146, true, (305443/1000000)⟩⟩, ⟨.polynomial 43, [12, 10, 64], ⟨156, true, (313861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [62, 47, 85, 8, 30, 57], ⟨78, false, (67699/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [38, 72, 44, 33, 37, 79, 47], ⟨456, true, (16433/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [39, 73, 45, 34, 8, 78, 47], ⟨468, true, (16503/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [40, 74, 46, 35, 42, 28, 47], ⟨568, true, (46839/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [41, 75, 47, 36, 42, 33, 25], ⟨689, true, (27779/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 72, 89, 91, 94, 84, 25], ⟨267, true, (100471/1000000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (100471/1000000)⟩, ⟨689, true, (27779/125000)⟩, ⟨568, true, (46839/200000)⟩, ⟨468, true, (16503/100000)⟩, ⟨456, true, (16433/100000)⟩, ⟨78, false, (67699/125000)⟩, ⟨156, true, (313861/1000000)⟩, ⟨146, true, (305443/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 17, 49, 91, 89, 72, 39], ⟨179, true, (32721/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [64, 3, 89, 12, 47, 37], ⟨36, true, (56439/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 4, 90, 13, 65], ⟨56, false, (5493/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [66, 5, 91, 14, 71, 34], ⟨356, false, (414503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [67, 6, 92, 15, 71, 38, 39], ⟨369, false, (38133/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [68, 55, 13, 96, 34, 49], ⟨79, true, (58029/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [19, 76, 0, 55, 52, 30, 40], ⟨357, true, (11571/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [20, 77, 1, 56, 49, 11, 81], ⟨457, true, (149087/1000000)⟩⟩]
def state49 : List Endpoint := [⟨457, true, (149087/1000000)⟩, ⟨357, true, (11571/50000)⟩, ⟨79, true, (58029/500000)⟩, ⟨369, false, (38133/100000)⟩, ⟨356, false, (414503/1000000)⟩, ⟨56, false, (5493/10000)⟩, ⟨36, true, (56439/500000)⟩, ⟨179, true, (32721/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [21, 78, 2, 57, 20, 11, 38], ⟨478, true, (36689/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [22, 79, 3, 58, 54, 11, 42], ⟨578, true, (120497/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 26, 98, 59, 108, 50, 97], ⟨236, true, (66543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 36, 96, 0, 66, 25, 103], ⟨67, true, (129337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 85, 90, 59, 46, 86, 84], ⟨579, true, (11919/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [70, 83, 12, 84, 96, 38, 94], ⟨347, true, (21863/100000)⟩⟩, ⟨.polynomial 44, [91, 31], ⟨35, true, (708277/1000000)⟩⟩, ⟨.polynomial 45, [32, 31], ⟨58, true, (14417/20000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (14417/20000)⟩, ⟨35, true, (708277/1000000)⟩, ⟨347, true, (21863/100000)⟩, ⟨579, true, (11919/125000)⟩, ⟨67, true, (129337/1000000)⟩, ⟨236, true, (66543/500000)⟩, ⟨578, true, (120497/500000)⟩, ⟨478, true, (36689/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨58, true, (14417/20000)⟩, ⟨35, true, (708277/1000000)⟩, ⟨347, true, (21863/100000)⟩, ⟨579, true, (11919/125000)⟩, ⟨67, true, (129337/1000000)⟩, ⟨236, true, (66543/500000)⟩, ⟨578, true, (120497/500000)⟩, ⟨478, true, (36689/200000)⟩, ⟨457, true, (149087/1000000)⟩, ⟨357, true, (11571/50000)⟩, ⟨79, true, (58029/500000)⟩, ⟨369, false, (38133/100000)⟩, ⟨356, false, (414503/1000000)⟩, ⟨56, false, (5493/10000)⟩, ⟨36, true, (56439/500000)⟩, ⟨179, true, (32721/250000)⟩, ⟨267, true, (100471/1000000)⟩, ⟨689, true, (27779/125000)⟩, ⟨468, true, (16503/100000)⟩, ⟨156, true, (313861/1000000)⟩, ⟨146, true, (305443/1000000)⟩, ⟨18, true, (410057/1000000)⟩, ⟨479, true, (126111/1000000)⟩, ⟨678, true, (105573/1000000)⟩, ⟨567, true, (108427/1000000)⟩, ⟨46, true, (76737/500000)⟩, ⟨369, true, (88811/500000)⟩, ⟨346, true, (14757/100000)⟩, ⟨379, true, (10533/62500)⟩, ⟨59, true, (11017/100000)⟩, ⟨358, true, (101373/1000000)⟩, ⟨16, true, (88117/500000)⟩, ⟨38, true, (9999/100000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 25, 31, 32, 33, 36, 39, 41, 44, 45, 47, 48, 52, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [23, 47], ⟨89, true, (705423/1000000)⟩⟩, ⟨.polynomial 77, [15, 26, 28], ⟨34, true, (206961/500000)⟩⟩, ⟨.polynomial 47, [47, 70, 11], ⟨37, false, (22083/40000)⟩⟩, ⟨.polynomial 48, [17, 34, 59], ⟨13, true, (11941/31250)⟩⟩, ⟨.polynomial 50, [73, 72, 12], ⟨45, true, (335087/1000000)⟩⟩, ⟨.polynomial 51, [30, 70, 23], ⟨48, true, (25719/62500)⟩⟩, ⟨.polynomial 78, [75, 16, 28], ⟨49, true, (335169/1000000)⟩⟩, ⟨.polynomial 52, [75, 11, 31], ⟨56, true, (82691/250000)⟩⟩]
def state51 : List Endpoint := [⟨56, true, (82691/250000)⟩, ⟨49, true, (335169/1000000)⟩, ⟨48, true, (25719/62500)⟩, ⟨45, true, (335087/1000000)⟩, ⟨13, true, (11941/31250)⟩, ⟨37, false, (22083/40000)⟩, ⟨34, true, (206961/500000)⟩, ⟨89, true, (705423/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [12, 18, 55], ⟨69, true, (67679/200000)⟩⟩, ⟨.polynomial 68, [13, 74, 32], ⟨78, true, (32791/100000)⟩⟩, ⟨.polynomial 55, [15, 26, 64], ⟨237, true, (326557/1000000)⟩⟩, ⟨.polynomial 56, [66, 39, 26], ⟨139, true, (98103/250000)⟩⟩, ⟨.polynomial 57, [60, 27, 59], ⟨169, true, (79221/250000)⟩⟩, ⟨.polynomial 1, [14, 78, 45, 5, 53], ⟨36, true, (28221/250000)⟩⟩, ⟨.polynomial 69, [82, 13, 43, 4, 54], ⟨79, true, (3627/31250)⟩⟩, ⟨.polynomial 70, [90, 45, 16, 79, 52], ⟨38, true, (49999/500000)⟩⟩]
def state52 : List Endpoint := [⟨38, true, (49999/500000)⟩, ⟨79, true, (3627/31250)⟩, ⟨36, true, (28221/250000)⟩, ⟨169, true, (79221/250000)⟩, ⟨139, true, (98103/250000)⟩, ⟨237, true, (326557/1000000)⟩, ⟨78, true, (32791/100000)⟩, ⟨69, true, (67679/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [0, 74, 86, 75, 62], ⟨389, true, (4241/40000)⟩⟩, ⟨.polynomial 71, [74, 70, 47, 73, 29], ⟨138, true, (6497/50000)⟩⟩, ⟨.polynomial 7, [19, 69, 47, 79, 61], ⟨359, true, (115183/1000000)⟩⟩, ⟨.polynomial 60, [19, 70, 48, 71, 62], ⟨589, true, (112007/1000000)⟩⟩, ⟨.polynomial 72, [6, 7, 11, 76, 31], ⟨16, true, (35267/200000)⟩⟩, ⟨.polynomial 61, [5, 73, 21, 80, 62], ⟨358, true, (101381/1000000)⟩⟩, ⟨.polynomial 62, [16, 2, 21, 74, 62], ⟨489, true, (63717/500000)⟩⟩, ⟨.polynomial 63, [89, 3, 22, 72, 57], ⟨59, true, (4407/40000)⟩⟩]
def state53 : List Endpoint := [⟨59, true, (4407/40000)⟩, ⟨489, true, (63717/500000)⟩, ⟨358, true, (101381/1000000)⟩, ⟨16, true, (35267/200000)⟩, ⟨589, true, (112007/1000000)⟩, ⟨359, true, (115183/1000000)⟩, ⟨138, true, (6497/50000)⟩, ⟨389, true, (4241/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [78, 0, 71, 25, 50, 92, 37], ⟨379, true, (168641/1000000)⟩⟩, ⟨.polynomial 65, [48, 1, 42, 93, 72, 25, 38], ⟨789, true, (45211/250000)⟩⟩, ⟨.polynomial 13, [89, 91, 46, 97, 88, 47, 67], ⟨126, true, (153581/1000000)⟩⟩, ⟨.polynomial 15, [87, 92, 47, 11, 83, 21, 66], ⟨346, true, (29527/200000)⟩⟩, ⟨.polynomial 16, [85, 93, 47, 12, 84, 28, 67], ⟨356, true, (4743/25000)⟩⟩, ⟨.polynomial 17, [85, 28, 16, 13, 17, 94, 68], ⟨369, true, (88837/500000)⟩⟩, ⟨.polynomial 73, [86, 29, 83, 96, 12, 21, 74], ⟨168, true, (28171/200000)⟩⟩, ⟨.polynomial 23, [105, 1, 93, 101, 103, 89, 67], ⟨46, true, (76743/500000)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (76743/500000)⟩, ⟨168, true, (28171/200000)⟩, ⟨369, true, (88837/500000)⟩, ⟨356, true, (4743/25000)⟩, ⟨346, true, (29527/200000)⟩, ⟨126, true, (153581/1000000)⟩, ⟨789, true, (45211/250000)⟩, ⟨379, true, (168641/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [28, 35, 20, 100, 98, 41, 76], ⟨157, true, (28133/250000)⟩⟩, ⟨.polynomial 79, [31, 80, 91, 37, 26, 87, 77], ⟨467, true, (119509/1000000)⟩⟩, ⟨.polynomial 26, [35, 81, 15, 38, 10, 88, 78], ⟨567, true, (21687/200000)⟩⟩, ⟨.polynomial 27, [19, 82, 18, 39, 34, 89, 79], ⟨678, true, (5279/50000)⟩⟩, ⟨.polynomial 75, [31, 10, 88, 21, 30, 39, 76], ⟨479, true, (63109/500000)⟩⟩, ⟨.polynomial 32, [23, 41, 91], ⟨37, true, (335221/1000000)⟩⟩, ⟨.polynomial 80, [24, 82, 8], ⟨69, false, (137193/250000)⟩⟩, ⟨.polynomial 35, [7, 104, 57], ⟨48, true, (102879/250000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (102879/250000)⟩, ⟨69, false, (137193/250000)⟩, ⟨37, true, (335221/1000000)⟩, ⟨479, true, (63109/500000)⟩, ⟨678, true, (5279/50000)⟩, ⟨567, true, (21687/200000)⟩, ⟨467, true, (119509/1000000)⟩, ⟨157, true, (28133/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨48, true, (102879/250000)⟩, ⟨69, false, (137193/250000)⟩, ⟨37, true, (335221/1000000)⟩, ⟨479, true, (63109/500000)⟩, ⟨678, true, (5279/50000)⟩, ⟨567, true, (21687/200000)⟩, ⟨467, true, (119509/1000000)⟩, ⟨157, true, (28133/250000)⟩, ⟨46, true, (76743/500000)⟩, ⟨168, true, (28171/200000)⟩, ⟨369, true, (88837/500000)⟩, ⟨356, true, (4743/25000)⟩, ⟨346, true, (29527/200000)⟩, ⟨126, true, (153581/1000000)⟩, ⟨789, true, (45211/250000)⟩, ⟨379, true, (168641/1000000)⟩, ⟨59, true, (4407/40000)⟩, ⟨489, true, (63717/500000)⟩, ⟨358, true, (101381/1000000)⟩, ⟨16, true, (35267/200000)⟩, ⟨589, true, (112007/1000000)⟩, ⟨359, true, (115183/1000000)⟩, ⟨389, true, (4241/40000)⟩, ⟨38, true, (49999/500000)⟩, ⟨36, true, (28221/250000)⟩, ⟨169, true, (79221/250000)⟩, ⟨237, true, (326557/1000000)⟩, ⟨45, true, (335087/1000000)⟩, ⟨37, false, (22083/40000)⟩, ⟨89, true, (705423/1000000)⟩, ⟨58, true, (14417/20000)⟩, ⟨35, true, (708277/1000000)⟩, ⟨347, true, (21863/100000)⟩, ⟨67, true, (129337/1000000)⟩, ⟨578, true, (120497/500000)⟩, ⟨478, true, (36689/200000)⟩, ⟨457, true, (149087/1000000)⟩, ⟨357, true, (11571/50000)⟩, ⟨56, false, (5493/10000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 35, 37, 39, 40, 41, 42, 44, 46, 47, 48, 49, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 36, [74, 33, 5], ⟨56, true, (82693/250000)⟩⟩, ⟨.polynomial 76, [20, 72, 10], ⟨18, true, (41019/100000)⟩⟩, ⟨.polynomial 74, [35, 73, 6], ⟨78, true, (327917/1000000)⟩⟩, ⟨.polynomial 42, [59, 9, 57], ⟨146, true, (305509/1000000)⟩⟩, ⟨.polynomial 43, [11, 9, 58], ⟨156, true, (313967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [56, 42, 79, 7, 28, 51], ⟨78, false, (67683/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [34, 66, 39, 30, 33, 73, 42], ⟨456, true, (82189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 67, 40, 31, 7, 72, 42], ⟨468, true, (165149/1000000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (165149/1000000)⟩, ⟨456, true, (82189/500000)⟩, ⟨78, false, (67683/125000)⟩, ⟨156, true, (313967/1000000)⟩, ⟨146, true, (305509/1000000)⟩, ⟨78, true, (327917/1000000)⟩, ⟨18, true, (41019/100000)⟩, ⟨56, true, (82693/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 68, 41, 32, 38, 26, 42], ⟨568, true, (5857/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [37, 69, 42, 33, 38, 31, 23], ⟨689, true, (44459/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 66, 83, 85, 88, 78, 23], ⟨267, true, (50241/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [49, 16, 44, 85, 83, 66, 36], ⟨179, true, (16363/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [58, 3, 83, 11, 43, 35], ⟨36, true, (14111/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [59, 4, 84, 12, 59], ⟨56, false, (109843/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [60, 5, 85, 13, 65, 32], ⟨356, false, (414463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [61, 6, 86, 14, 65, 36, 37], ⟨369, false, (381293/1000000)⟩⟩]
def state57 : List Endpoint := [⟨369, false, (381293/1000000)⟩, ⟨356, false, (414463/1000000)⟩, ⟨56, false, (109843/200000)⟩, ⟨36, true, (14111/125000)⟩, ⟨179, true, (16363/125000)⟩, ⟨267, true, (50241/500000)⟩, ⟨689, true, (44459/200000)⟩, ⟨568, true, (5857/25000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [62, 50, 13, 90, 32, 45], ⟨79, true, (116067/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [18, 70, 0, 50, 48, 28, 38], ⟨357, true, (231459/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [19, 71, 1, 51, 45, 11, 75], ⟨457, true, (74561/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [20, 72, 2, 52, 19, 11, 36], ⟨478, true, (91777/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [21, 73, 3, 53, 50, 11, 40], ⟨578, true, (30131/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 25, 92, 54, 102, 47, 91], ⟨236, true, (66557/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 34, 90, 0, 61, 24, 97], ⟨67, true, (2021/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 79, 84, 55, 44, 80, 78], ⟨579, true, (95353/1000000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (95353/1000000)⟩, ⟨67, true, (2021/15625)⟩, ⟨236, true, (66557/500000)⟩, ⟨578, true, (30131/125000)⟩, ⟨478, true, (91777/500000)⟩, ⟨457, true, (74561/500000)⟩, ⟨357, true, (231459/1000000)⟩, ⟨79, true, (116067/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨579, true, (95353/1000000)⟩, ⟨67, true, (2021/15625)⟩, ⟨236, true, (66557/500000)⟩, ⟨578, true, (30131/125000)⟩, ⟨478, true, (91777/500000)⟩, ⟨457, true, (74561/500000)⟩, ⟨357, true, (231459/1000000)⟩, ⟨79, true, (116067/1000000)⟩, ⟨369, false, (381293/1000000)⟩, ⟨356, false, (414463/1000000)⟩, ⟨56, false, (109843/200000)⟩, ⟨36, true, (14111/125000)⟩, ⟨179, true, (16363/125000)⟩, ⟨267, true, (50241/500000)⟩, ⟨689, true, (44459/200000)⟩, ⟨468, true, (165149/1000000)⟩, ⟨156, true, (313967/1000000)⟩, ⟨146, true, (305509/1000000)⟩, ⟨18, true, (41019/100000)⟩, ⟨479, true, (63109/500000)⟩, ⟨678, true, (5279/50000)⟩, ⟨567, true, (21687/200000)⟩, ⟨46, true, (76743/500000)⟩, ⟨369, true, (88837/500000)⟩, ⟨346, true, (29527/200000)⟩, ⟨379, true, (168641/1000000)⟩, ⟨59, true, (4407/40000)⟩, ⟨358, true, (101381/1000000)⟩, ⟨16, true, (35267/200000)⟩, ⟨38, true, (49999/500000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 22, 27, 28, 29, 32, 34, 36, 39, 40, 42, 43, 47, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 44, [50, 21], ⟨35, true, (141657/200000)⟩⟩, ⟨.polynomial 45, [22, 21], ⟨58, true, (144173/200000)⟩⟩, ⟨.polynomial 46, [22, 45], ⟨89, true, (70543/100000)⟩⟩, ⟨.polynomial 77, [14, 25, 27], ⟨34, true, (414009/1000000)⟩⟩, ⟨.polynomial 47, [45, 68, 10], ⟨37, false, (138009/250000)⟩⟩, ⟨.polynomial 48, [16, 33, 57], ⟨13, true, (382223/1000000)⟩⟩, ⟨.polynomial 50, [71, 70, 11], ⟨45, true, (167561/500000)⟩⟩, ⟨.polynomial 51, [29, 68, 22], ⟨48, true, (82327/200000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (82327/200000)⟩, ⟨45, true, (167561/500000)⟩, ⟨13, true, (382223/1000000)⟩, ⟨37, false, (138009/250000)⟩, ⟨34, true, (414009/1000000)⟩, ⟨89, true, (70543/100000)⟩, ⟨58, true, (144173/200000)⟩, ⟨35, true, (141657/200000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 78, [73, 15, 27], ⟨49, true, (67057/200000)⟩⟩, ⟨.polynomial 52, [73, 10, 30], ⟨56, true, (330779/1000000)⟩⟩, ⟨.polynomial 54, [11, 17, 53], ⟨69, true, (338411/1000000)⟩⟩, ⟨.polynomial 68, [12, 72, 31], ⟨78, true, (81981/250000)⟩⟩, ⟨.polynomial 55, [14, 25, 62], ⟨237, true, (81649/250000)⟩⟩, ⟨.polynomial 56, [64, 38, 25], ⟨139, true, (78509/200000)⟩⟩, ⟨.polynomial 57, [58, 26, 57], ⟨169, true, (39613/125000)⟩⟩, ⟨.polynomial 1, [14, 76, 44, 5, 51], ⟨36, true, (11289/100000)⟩⟩]
def state60 : List Endpoint := [⟨36, true, (11289/100000)⟩, ⟨169, true, (39613/125000)⟩, ⟨139, true, (78509/200000)⟩, ⟨237, true, (81649/250000)⟩, ⟨78, true, (81981/250000)⟩, ⟨69, true, (338411/1000000)⟩, ⟨56, true, (330779/1000000)⟩, ⟨49, true, (67057/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [80, 13, 42, 4, 52], ⟨79, true, (116069/1000000)⟩⟩, ⟨.polynomial 70, [88, 44, 16, 77, 50], ⟨38, true, (1/10)⟩⟩, ⟨.polynomial 4, [0, 72, 84, 73, 60], ⟨389, true, (53013/500000)⟩⟩, ⟨.polynomial 71, [72, 68, 46, 71, 28], ⟨138, true, (64977/500000)⟩⟩, ⟨.polynomial 7, [19, 67, 46, 77, 59], ⟨359, true, (23037/200000)⟩⟩, ⟨.polynomial 60, [19, 68, 47, 69, 60], ⟨589, true, (112009/1000000)⟩⟩, ⟨.polynomial 72, [6, 7, 11, 74, 30], ⟨16, true, (176367/1000000)⟩⟩, ⟨.polynomial 61, [5, 71, 21, 78, 60], ⟨358, true, (101383/1000000)⟩⟩]
def state61 : List Endpoint := [⟨358, true, (101383/1000000)⟩, ⟨16, true, (176367/1000000)⟩, ⟨589, true, (112009/1000000)⟩, ⟨359, true, (23037/200000)⟩, ⟨138, true, (64977/500000)⟩, ⟨389, true, (53013/500000)⟩, ⟨38, true, (1/10)⟩, ⟨79, true, (116069/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [16, 2, 21, 72, 60], ⟨489, true, (127453/1000000)⟩⟩, ⟨.polynomial 63, [87, 3, 22, 70, 56], ⟨59, true, (3443/31250)⟩⟩, ⟨.polynomial 64, [76, 0, 69, 25, 49, 90, 36], ⟨379, true, (84339/500000)⟩⟩, ⟨.polynomial 65, [47, 1, 41, 91, 70, 25, 37], ⟨789, true, (180887/1000000)⟩⟩, ⟨.polynomial 13, [87, 89, 45, 95, 86, 46, 65], ⟨126, true, (153607/1000000)⟩⟩, ⟨.polynomial 15, [85, 90, 46, 11, 81, 21, 64], ⟨346, true, (7383/50000)⟩⟩, ⟨.polynomial 16, [83, 91, 46, 12, 82, 28, 65], ⟨356, true, (189737/1000000)⟩⟩, ⟨.polynomial 17, [83, 28, 16, 13, 17, 92, 66], ⟨369, true, (88847/500000)⟩⟩]
def state62 : List Endpoint := [⟨369, true, (88847/500000)⟩, ⟨356, true, (189737/1000000)⟩, ⟨346, true, (7383/50000)⟩, ⟨126, true, (153607/1000000)⟩, ⟨789, true, (180887/1000000)⟩, ⟨379, true, (84339/500000)⟩, ⟨59, true, (3443/31250)⟩, ⟨489, true, (127453/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 73, [84, 29, 81, 94, 12, 21, 72], ⟨168, true, (2201/15625)⟩⟩, ⟨.polynomial 23, [103, 1, 91, 99, 101, 87, 65], ⟨46, true, (15349/100000)⟩⟩, ⟨.polynomial 66, [28, 34, 20, 98, 96, 40, 74], ⟨157, true, (28141/250000)⟩⟩, ⟨.polynomial 79, [31, 78, 89, 36, 26, 85, 75], ⟨467, true, (59767/500000)⟩⟩, ⟨.polynomial 26, [35, 79, 15, 37, 10, 86, 76], ⟨567, true, (54219/500000)⟩⟩, ⟨.polynomial 27, [19, 80, 18, 38, 34, 87, 77], ⟨678, true, (52791/500000)⟩⟩, ⟨.polynomial 75, [31, 10, 86, 21, 30, 38, 74], ⟨479, true, (126257/1000000)⟩⟩, ⟨.polynomial 32, [23, 40, 89], ⟨37, true, (167617/500000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (167617/500000)⟩, ⟨479, true, (126257/1000000)⟩, ⟨678, true, (52791/500000)⟩, ⟨567, true, (54219/500000)⟩, ⟨467, true, (59767/500000)⟩, ⟨157, true, (28141/250000)⟩, ⟨46, true, (15349/100000)⟩, ⟨168, true, (2201/15625)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨37, true, (167617/500000)⟩, ⟨479, true, (126257/1000000)⟩, ⟨678, true, (52791/500000)⟩, ⟨567, true, (54219/500000)⟩, ⟨467, true, (59767/500000)⟩, ⟨157, true, (28141/250000)⟩, ⟨46, true, (15349/100000)⟩, ⟨168, true, (2201/15625)⟩, ⟨369, true, (88847/500000)⟩, ⟨356, true, (189737/1000000)⟩, ⟨346, true, (7383/50000)⟩, ⟨126, true, (153607/1000000)⟩, ⟨379, true, (84339/500000)⟩, ⟨59, true, (3443/31250)⟩, ⟨489, true, (127453/1000000)⟩, ⟨358, true, (101383/1000000)⟩, ⟨16, true, (176367/1000000)⟩, ⟨589, true, (112009/1000000)⟩, ⟨359, true, (23037/200000)⟩, ⟨389, true, (53013/500000)⟩, ⟨38, true, (1/10)⟩, ⟨79, true, (116069/1000000)⟩, ⟨36, true, (11289/100000)⟩, ⟨169, true, (39613/125000)⟩, ⟨237, true, (81649/250000)⟩, ⟨45, true, (167561/500000)⟩, ⟨37, false, (138009/250000)⟩, ⟨58, true, (144173/200000)⟩, ⟨35, true, (141657/200000)⟩, ⟨579, true, (95353/1000000)⟩, ⟨67, true, (2021/15625)⟩, ⟨578, true, (30131/125000)⟩, ⟨478, true, (91777/500000)⟩, ⟨457, true, (74561/500000)⟩, ⟨357, true, (231459/1000000)⟩, ⟨56, false, (109843/200000)⟩, ⟨468, true, (165149/1000000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 50, 55, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 80, [22, 46, 8], ⟨69, false, (274373/500000)⟩⟩, ⟨.polynomial 35, [7, 67, 37], ⟨48, true, (411639/1000000)⟩⟩, ⟨.polynomial 81, [72, 23, 3], ⟨49, true, (167663/500000)⟩⟩, ⟨.polynomial 36, [72, 33, 6], ⟨56, true, (165391/500000)⟩⟩, ⟨.polynomial 76, [20, 70, 11], ⟨18, true, (410231/1000000)⟩⟩, ⟨.polynomial 42, [57, 9, 55], ⟨146, true, (152767/500000)⟩⟩, ⟨.polynomial 43, [11, 9, 56], ⟨156, true, (157001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [54, 41, 76, 7, 27, 49], ⟨78, false, (21657/40000)⟩⟩]
def state64 : List Endpoint := [⟨78, false, (21657/40000)⟩, ⟨156, true, (157001/500000)⟩, ⟨146, true, (152767/500000)⟩, ⟨18, true, (410231/1000000)⟩, ⟨56, true, (165391/500000)⟩, ⟨49, true, (167663/500000)⟩, ⟨48, true, (411639/1000000)⟩, ⟨69, false, (274373/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [34, 63, 38, 30, 33, 70, 41], ⟨456, true, (82197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 64, 39, 31, 7, 69, 41], ⟨468, true, (82599/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 65, 40, 32, 37, 25, 41], ⟨568, true, (117153/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 63, 79, 81, 84, 74, 22], ⟨267, true, (20097/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [47, 15, 42, 81, 79, 63, 35], ⟨179, true, (65457/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [55, 2, 79, 9, 41, 33], ⟨36, true, (112891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [56, 3, 80, 10, 56], ⟨56, false, (549189/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [14, 64, 36, 45, 43, 24, 33], ⟨357, true, (23147/100000)⟩⟩]
def state65 : List Endpoint := [⟨357, true, (23147/100000)⟩, ⟨56, false, (549189/1000000)⟩, ⟨36, true, (112891/1000000)⟩, ⟨179, true, (65457/500000)⟩, ⟨267, true, (20097/200000)⟩, ⟨568, true, (117153/500000)⟩, ⟨468, true, (82599/500000)⟩, ⟨456, true, (82197/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [15, 65, 37, 46, 41, 7, 69], ⟨457, true, (29827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [16, 66, 38, 47, 15, 7, 31], ⟨478, true, (183599/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [17, 67, 39, 48, 45, 7, 35], ⟨578, true, (30133/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 21, 85, 49, 95, 43, 84], ⟨236, true, (33281/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 30, 83, 0, 57, 20, 90], ⟨67, true, (64673/500000)⟩⟩, ⟨.polynomial 44, [76, 24], ⟨35, true, (11067/15625)⟩⟩, ⟨.polynomial 45, [25, 24], ⟨58, true, (72087/100000)⟩⟩, ⟨.polynomial 46, [25, 72], ⟨89, true, (88179/125000)⟩⟩]
def state66 : List Endpoint := [⟨89, true, (88179/125000)⟩, ⟨58, true, (72087/100000)⟩, ⟨35, true, (11067/15625)⟩, ⟨67, true, (64673/500000)⟩, ⟨236, true, (33281/250000)⟩, ⟨578, true, (30133/125000)⟩, ⟨478, true, (183599/1000000)⟩, ⟨457, true, (29827/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 77, [10, 30, 34], ⟨34, true, (414041/1000000)⟩⟩, ⟨.polynomial 47, [72, 94, 9], ⟨37, false, (22081/40000)⟩⟩, ⟨.polynomial 48, [12, 42, 83], ⟨13, true, (191129/500000)⟩⟩, ⟨.polynomial 50, [97, 96, 10], ⟨45, true, (67027/200000)⟩⟩, ⟨.polynomial 51, [34, 94, 18], ⟨48, true, (51461/125000)⟩⟩, ⟨.polynomial 52, [98, 8, 32], ⟨56, true, (10337/31250)⟩⟩, ⟨.polynomial 68, [9, 96, 32], ⟨78, true, (40991/125000)⟩⟩, ⟨.polynomial 55, [11, 19, 86], ⟨237, true, (326609/1000000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (326609/1000000)⟩, ⟨78, true, (40991/125000)⟩, ⟨56, true, (10337/31250)⟩, ⟨48, true, (51461/125000)⟩, ⟨45, true, (67027/200000)⟩, ⟨13, true, (191129/500000)⟩, ⟨37, false, (22081/40000)⟩, ⟨34, true, (414041/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨237, true, (326609/1000000)⟩, ⟨78, true, (40991/125000)⟩, ⟨56, true, (10337/31250)⟩, ⟨48, true, (51461/125000)⟩, ⟨45, true, (67027/200000)⟩, ⟨13, true, (191129/500000)⟩, ⟨37, false, (22081/40000)⟩, ⟨34, true, (414041/1000000)⟩, ⟨89, true, (88179/125000)⟩, ⟨58, true, (72087/100000)⟩, ⟨35, true, (11067/15625)⟩, ⟨67, true, (64673/500000)⟩, ⟨578, true, (30133/125000)⟩, ⟨478, true, (183599/1000000)⟩, ⟨457, true, (29827/200000)⟩, ⟨357, true, (23147/100000)⟩, ⟨56, false, (549189/1000000)⟩, ⟨179, true, (65457/500000)⟩, ⟨468, true, (82599/500000)⟩, ⟨156, true, (157001/500000)⟩, ⟨146, true, (152767/500000)⟩, ⟨18, true, (410231/1000000)⟩, ⟨49, true, (167663/500000)⟩, ⟨567, true, (54219/500000)⟩, ⟨379, true, (84339/500000)⟩, ⟨59, true, (3443/31250)⟩, ⟨358, true, (101383/1000000)⟩, ⟨359, true, (23037/200000)⟩, ⟨389, true, (53013/500000)⟩, ⟨38, true, (1/10)⟩, ⟨579, true, (95353/1000000)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨28, true, (26584267/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 22, 25, 26, 27, 29, 35, 44, 45, 47, 50, 51, 52, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 56, [50, 24, 17], ⟨139, true, (24537/62500)⟩⟩, ⟨.polynomial 57, [45, 18, 44], ⟨169, true, (158457/500000)⟩⟩, ⟨.polynomial 1, [12, 62, 31, 4, 38], ⟨36, true, (28223/250000)⟩⟩, ⟨.polynomial 69, [66, 11, 28, 4, 39], ⟨79, true, (11607/100000)⟩⟩, ⟨.polynomial 60, [13, 51, 29, 52, 43], ⟨589, true, (11201/100000)⟩⟩, ⟨.polynomial 13, [63, 65, 25, 71, 62, 26, 42], ⟨126, true, (9601/62500)⟩⟩, ⟨.polynomial 15, [61, 66, 26, 35, 57, 9, 41], ⟨346, true, (14767/100000)⟩⟩, ⟨.polynomial 16, [59, 67, 26, 36, 58, 16, 42], ⟨356, true, (94871/500000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (94871/500000)⟩, ⟨346, true, (14767/100000)⟩, ⟨126, true, (9601/62500)⟩, ⟨589, true, (11201/100000)⟩, ⟨79, true, (11607/100000)⟩, ⟨36, true, (28223/250000)⟩, ⟨169, true, (158457/500000)⟩, ⟨139, true, (24537/62500)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 17, [59, 16, 6, 37, 7, 68, 43], ⟨369, true, (88851/500000)⟩⟩, ⟨.polynomial 23, [78, 0, 66, 74, 76, 62, 42], ⟨46, true, (38373/250000)⟩⟩, ⟨.polynomial 66, [15, 40, 9, 73, 71, 25, 50], ⟨157, true, (56287/500000)⟩⟩, ⟨.polynomial 79, [18, 54, 64, 22, 33, 60, 51], ⟨467, true, (59771/500000)⟩⟩, ⟨.polynomial 27, [41, 55, 40, 23, 20, 61, 52], ⟨678, true, (105583/1000000)⟩⟩, ⟨.polynomial 32, [10, 24, 62], ⟨37, true, (167619/500000)⟩⟩, ⟨.polynomial 80, [11, 54, 5], ⟨69, false, (8574/15625)⟩⟩, ⟨.polynomial 35, [5, 75, 33], ⟨48, true, (41169/100000)⟩⟩]
def state69 : List Endpoint := [⟨48, true, (41169/100000)⟩, ⟨69, false, (8574/15625)⟩, ⟨37, true, (167619/500000)⟩, ⟨678, true, (105583/1000000)⟩, ⟨467, true, (59771/500000)⟩, ⟨157, true, (56287/500000)⟩, ⟨46, true, (38373/250000)⟩, ⟨369, true, (88851/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 42, [62, 4, 60], ⟨146, true, (152771/500000)⟩⟩, ⟨.polynomial 43, [6, 40, 61], ⟨156, true, (78503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 33, 81, 4, 47, 54], ⟨78, false, (270707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [25, 68, 30, 16, 23, 75, 33], ⟨456, true, (411/2500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 69, 31, 17, 4, 74, 33], ⟨468, true, (165217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [27, 70, 32, 18, 30, 47, 33], ⟨568, true, (234313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 68, 84, 86, 89, 79, 16], ⟨267, true, (50243/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 46, 34, 86, 84, 68, 21], ⟨179, true, (130917/1000000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (130917/1000000)⟩, ⟨267, true, (50243/500000)⟩, ⟨568, true, (234313/1000000)⟩, ⟨468, true, (165217/1000000)⟩, ⟨456, true, (411/2500)⟩, ⟨78, false, (270707/500000)⟩, ⟨156, true, (78503/250000)⟩, ⟨146, true, (152771/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨179, true, (130917/1000000)⟩, ⟨267, true, (50243/500000)⟩, ⟨568, true, (234313/1000000)⟩, ⟨468, true, (165217/1000000)⟩, ⟨456, true, (411/2500)⟩, ⟨78, false, (270707/500000)⟩, ⟨156, true, (78503/250000)⟩, ⟨146, true, (152771/500000)⟩, ⟨69, false, (8574/15625)⟩, ⟨37, true, (167619/500000)⟩, ⟨678, true, (105583/1000000)⟩, ⟨46, true, (38373/250000)⟩, ⟨356, true, (94871/500000)⟩, ⟨346, true, (14767/100000)⟩, ⟨589, true, (11201/100000)⟩, ⟨79, true, (11607/100000)⟩, ⟨36, true, (28223/250000)⟩, ⟨237, true, (326609/1000000)⟩, ⟨56, true, (10337/31250)⟩, ⟨45, true, (67027/200000)⟩, ⟨58, true, (72087/100000)⟩, ⟨35, true, (11067/15625)⟩, ⟨67, true, (64673/500000)⟩, ⟨567, true, (54219/500000)⟩, ⟨359, true, (23037/200000)⟩, ⟨389, true, (53013/500000)⟩, ⟨38, true, (1/10)⟩, ⟨27, true, (25723/250000)⟩, ⟨189, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 17, 19, 20, 21, 24, 26, 28, 33, 34, 35, 47, 51, 52, 53, 55, 56, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 91, 92, 94] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [31, 2, 49, 18, 33, 24, 25], ⟨369, false, (2383/6250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [9, 37, 16, 23, 22, 13, 25], ⟨357, true, (115737/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 38, 17, 24, 21, 6, 41], ⟨457, true, (149139/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 39, 18, 25, 23, 5, 17], ⟨578, true, (241069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 14, 53, 26, 60, 21, 52], ⟨236, true, (133127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 18, 52, 0, 32, 14, 57], ⟨67, true, (129347/1000000)⟩⟩, ⟨.polynomial 45, [29, 16], ⟨58, true, (720871/1000000)⟩⟩, ⟨.polynomial 46, [17, 43], ⟨89, true, (705433/1000000)⟩⟩]
def state71 : List Endpoint := [⟨89, true, (705433/1000000)⟩, ⟨58, true, (720871/1000000)⟩, ⟨67, true, (129347/1000000)⟩, ⟨236, true, (133127/1000000)⟩, ⟨578, true, (241069/1000000)⟩, ⟨457, true, (149139/1000000)⟩, ⟨357, true, (115737/500000)⟩, ⟨369, false, (2383/6250)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 47, [42, 59, 6], ⟨37, false, (552021/1000000)⟩⟩, ⟨.polynomial 49, [25, 3, 50], ⟨37, true, (335239/1000000)⟩⟩, ⟨.polynomial 50, [62, 61, 7], ⟨45, true, (335139/1000000)⟩⟩, ⟨.polynomial 51, [22, 60, 14], ⟨48, true, (411709/1000000)⟩⟩, ⟨.polynomial 54, [6, 27, 48], ⟨69, true, (338417/1000000)⟩⟩, ⟨.polynomial 68, [7, 62, 23], ⟨78, true, (32793/100000)⟩⟩, ⟨.polynomial 55, [9, 15, 55], ⟨237, true, (326613/1000000)⟩⟩, ⟨.polynomial 57, [52, 15, 51], ⟨169, true, (316917/1000000)⟩⟩]
def state72 : List Endpoint := [⟨169, true, (316917/1000000)⟩, ⟨237, true, (326613/1000000)⟩, ⟨78, true, (32793/100000)⟩, ⟨69, true, (338417/1000000)⟩, ⟨48, true, (411709/1000000)⟩, ⟨45, true, (335139/1000000)⟩, ⟨37, true, (335239/1000000)⟩, ⟨37, false, (552021/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 72, [32, 0, 3, 58, 15], ⟨16, true, (8819/50000)⟩⟩, ⟨.polynomial 61, [43, 57, 10, 61, 49], ⟨358, true, (12673/125000)⟩⟩, ⟨.polynomial 63, [68, 32, 10, 56, 46], ⟨59, true, (110177/1000000)⟩⟩, ⟨.polynomial 15, [64, 68, 26, 45, 61, 7, 49], ⟨346, true, (73837/500000)⟩⟩, ⟨.polynomial 16, [63, 69, 26, 46, 62, 13, 50], ⟨356, true, (11859/62500)⟩⟩, ⟨.polynomial 82, [67, 75, 10, 16, 42, 68, 56], ⟨256, true, (18321/125000)⟩⟩, ⟨.polynomial 26, [43, 58, 46, 16, 3, 63, 55], ⟨567, true, (108439/1000000)⟩⟩, ⟨.polynomial 31, [39, 6, 65], ⟨13, true, (5973/15625)⟩⟩]
def state73 : List Endpoint := [⟨13, true, (5973/15625)⟩, ⟨567, true, (108439/1000000)⟩, ⟨256, true, (18321/125000)⟩, ⟨356, true, (11859/62500)⟩, ⟨346, true, (73837/500000)⟩, ⟨59, true, (110177/1000000)⟩, ⟨358, true, (12673/125000)⟩, ⟨16, true, (8819/50000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨13, true, (5973/15625)⟩, ⟨567, true, (108439/1000000)⟩, ⟨256, true, (18321/125000)⟩, ⟨356, true, (11859/62500)⟩, ⟨346, true, (73837/500000)⟩, ⟨59, true, (110177/1000000)⟩, ⟨358, true, (12673/125000)⟩, ⟨169, true, (316917/1000000)⟩, ⟨237, true, (326613/1000000)⟩, ⟨78, true, (32793/100000)⟩, ⟨48, true, (411709/1000000)⟩, ⟨37, true, (335239/1000000)⟩, ⟨37, false, (552021/1000000)⟩, ⟨89, true, (705433/1000000)⟩, ⟨58, true, (720871/1000000)⟩, ⟨67, true, (129347/1000000)⟩, ⟨236, true, (133127/1000000)⟩, ⟨578, true, (241069/1000000)⟩, ⟨357, true, (115737/500000)⟩, ⟨678, true, (105583/1000000)⟩, ⟨36, true, (28223/250000)⟩, ⟨38, true, (1/10)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 34, 40, 50, 55, 58, 60, 62, 65, 66, 68, 71, 72, 73, 75, 77, 79, 80] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 36, [32, 15, 1], ⟨56, true, (165393/500000)⟩⟩, ⟨.polynomial 39, [17, 30, 5], ⟨234, true, (373801/1000000)⟩⟩, ⟨.polynomial 40, [18, 4, 5], ⟨235, true, (469439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [26, 21, 35, 14, 24, 25], ⟨78, false, (54141/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 30, 19, 24, 18, 10, 21], ⟨568, true, (58579/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [27, 0, 36, 4, 28, 11], ⟨356, false, (414447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [28, 23, 15, 38, 11, 19], ⟨79, true, (116071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [29, 24, 16, 39, 30, 13], ⟨357, false, (444807/1000000)⟩⟩]
def state74 : List Endpoint := [⟨357, false, (444807/1000000)⟩, ⟨79, true, (116071/1000000)⟩, ⟨356, false, (414447/1000000)⟩, ⟨568, true, (58579/250000)⟩, ⟨78, false, (54141/100000)⟩, ⟨235, true, (469439/1000000)⟩, ⟨234, true, (373801/1000000)⟩, ⟨56, true, (165393/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 27, 39, 23, 43, 16, 38], ⟨236, true, (16641/125000)⟩⟩]
def state75 : List Endpoint := [⟨236, true, (16641/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-5973/15625),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-411709/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-373801/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-469439/1000000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-16641/125000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-316917/1000000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-326613/1000000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-335239/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-32793/100000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-116071/1000000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (137522529/100000000)
end CoordinateRelation18
def factor18 : Polynomial := [((414447/1000000),[4, 13]), ((96077829/100000000),[2, 13]), ((-414447/1000000),[12]), ((-96077829/100000000),[2]), ((-137522529/100000000),[6, 13]), ((137522529/100000000),[6]), ((137522529/100000000),[7, 12]), ((-137522529/100000000),[4, 7])]
def factor19 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-720871/1000000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((444807/1000000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (5973/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((5973/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (411709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((411709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (373801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((373801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (469439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((469439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (16641/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((16641/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (316917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((316917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (326613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((326613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (335239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((335239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (32793/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((32793/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (116071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((116071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (5629/10000) (3049/10000) (137522529/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (5629/10000) (316917/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (316917/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (414447/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((414447/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨58, true, (720871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((720871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (444807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((444807/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62203/500000),(62583/200000)), ((519/4000),(124229/500000)), ((148081/200000),(27303/31250)), ((336617/500000),(841169/1000000)), ((336617/500000),(27303/31250)), ((336617/500000),(841169/1000000)), ((28407/62500),(34121/62500)), ((54237/250000),(301367/1000000)), ((137847/500000),(445731/1000000)), ((463959/1000000),(79953/125000)), ((439909/500000),1), ((62203/500000),(156593/500000)), ((288171/1000000),(31657/55000)), ((52801/62500),1)]

def box0 : Box := [((31/251),(440357/1000000)), ((31/251),(25441/62500)), ((355343/500000),(220/251)), ((267607/500000),(220/251)), ((111239/250000),(220/251)), ((559643/1000000),(220/251)), ((2229/8000),(314743/500000)), ((176799/1000000),(245319/500000)), ((31/251),(54989/100000)), ((77583/200000),(156699/200000)), ((857557/1000000),1), ((31/251),(232393/500000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(440357/1000000)⟩, ⟨0,5,true,(559643/1000000)⟩, ⟨1,3,true,(267607/500000)⟩, ⟨1,11,false,(232393/500000)⟩, ⟨2,1,false,(225011/500000)⟩, ⟨3,1,false,(25441/62500)⟩, ⟨4,7,true,(176799/1000000)⟩, ⟨5,7,false,(245319/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(440357/1000000)), ((31/251),(998/3125)), ((355343/500000),(220/251)), ((601519/1000000),(220/251)), ((111239/250000),(220/251)), ((559643/1000000),(220/251)), ((89223/200000),(593591/1000000)), ((43301/200000),(245319/500000)), ((155837/1000000),(118749/250000)), ((86751/200000),(156699/200000)), ((857557/1000000),1), ((31/251),(232393/500000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup1 : List Cut := [⟨6,6,false,(593591/1000000)⟩, ⟨7,9,true,(86751/200000)⟩, ⟨8,8,false,(118749/250000)⟩, ⟨9,8,true,(155837/1000000)⟩, ⟨10,7,true,(43301/200000)⟩, ⟨11,1,false,(998/3125)⟩, ⟨11,3,true,(601519/1000000)⟩, ⟨11,6,true,(89223/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(440357/1000000)), ((31/251),(998/3125)), ((355343/500000),(220/251)), ((601519/1000000),(220/251)), ((601519/1000000),(220/251)), ((601519/1000000),(220/251)), ((89223/200000),(593591/1000000)), ((43301/200000),(301367/1000000)), ((89317/500000),(118749/250000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(232393/500000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(363981/1000000)⟩, ⟨12,9,true,(439051/1000000)⟩, ⟨13,9,true,(90287/200000)⟩, ⟨14,8,true,(89317/500000)⟩, ⟨15,5,true,(601519/1000000)⟩, ⟨16,9,true,(115879/250000)⟩, ⟨17,4,true,(601519/1000000)⟩, ⟨18,7,false,(301367/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(440357/1000000)), ((31/251),(998/3125)), ((733371/1000000),(220/251)), ((601519/1000000),(220/251)), ((601519/1000000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(301367/1000000)), ((191069/1000000),(56361/125000)), ((115879/250000),(705247/1000000)), ((857557/1000000),1), ((31/251),(382223/1000000)), ((208777/1000000),(31657/55000)), ((52137/62500),1)]
def cutGroup3 : List Cut := [⟨19,11,false,(382223/1000000)⟩, ⟨5,12,true,(208777/1000000)⟩, ⟨6,2,true,(733371/1000000)⟩, ⟨6,5,true,(328507/500000)⟩, ⟨6,6,false,(110777/200000)⟩, ⟨8,8,false,(56361/125000)⟩, ⟨9,8,true,(191069/1000000)⟩, ⟨9,9,false,(705247/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(319527/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(10759/12500)), ((601519/1000000),(220/251)), ((328507/500000),(10759/12500)), ((89223/200000),(110777/200000)), ((43301/200000),(301367/1000000)), ((42683/200000),(56361/125000)), ((115879/250000),(705247/1000000)), ((857557/1000000),1), ((31/251),(313729/1000000)), ((208777/1000000),(31657/55000)), ((52137/62500),1)]
def cutGroup4 : List Cut := [⟨10,0,false,(319527/1000000)⟩, ⟨10,11,false,(313729/1000000)⟩, ⟨11,1,false,(266629/1000000)⟩, ⟨11,3,true,(328507/500000)⟩, ⟨20,8,true,(7823/40000)⟩, ⟨14,8,true,(42683/200000)⟩, ⟨21,3,false,(10759/12500)⟩, ⟨22,5,false,(10759/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123943/1000000),(319527/1000000)), ((5049/40000),(266629/1000000)), ((733371/1000000),(873773/1000000)), ((328507/500000),(10759/12500)), ((328507/500000),(220/251)), ((328507/500000),(10759/12500)), ((89223/200000),(110777/200000)), ((43301/200000),(301367/1000000)), ((42683/200000),(56361/125000)), ((115879/250000),(705247/1000000)), ((439909/500000),1), ((24791/200000),(313729/1000000)), ((208777/1000000),(31657/55000)), ((417171/500000),1)]
def cutGroup5 : List Cut := [⟨23,1,true,(2523/20000)⟩, ⟨17,4,true,(328507/500000)⟩, ⟨24,0,true,(123943/1000000)⟩, ⟨25,1,true,(5049/40000)⟩, ⟨26,13,true,(417171/500000)⟩, ⟨27,11,true,(24791/200000)⟩, ⟨28,2,false,(873773/1000000)⟩, ⟨28,10,true,(439909/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123943/1000000),(319527/1000000)), ((5049/40000),(266629/1000000)), ((148081/200000),(873773/1000000)), ((328507/500000),(10759/12500)), ((328507/500000),(220/251)), ((659817/1000000),(10759/12500)), ((89223/200000),(34121/62500)), ((43301/200000),(301367/1000000)), ((137847/500000),(445731/1000000)), ((115879/250000),(79953/125000)), ((439909/500000),1), ((24791/200000),(313729/1000000)), ((288171/1000000),(31657/55000)), ((52801/62500),1)]
def cutGroup6 : List Cut := [⟨29,13,true,(52801/62500)⟩, ⟨5,12,true,(288171/1000000)⟩, ⟨6,2,true,(148081/200000)⟩, ⟨6,5,true,(659817/1000000)⟩, ⟨6,6,false,(34121/62500)⟩, ⟨8,8,false,(445731/1000000)⟩, ⟨9,8,true,(137847/500000)⟩, ⟨9,9,false,(79953/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123943/1000000),(62583/200000)), ((5049/40000),(124229/500000)), ((148081/200000),(873773/1000000)), ((336617/500000),(10759/12500)), ((328507/500000),(873773/1000000)), ((336617/500000),(10759/12500)), ((28407/62500),(34121/62500)), ((54237/250000),(301367/1000000)), ((137847/500000),(445731/1000000)), ((115879/250000),(79953/125000)), ((439909/500000),1), ((24791/200000),(156593/500000)), ((288171/1000000),(31657/55000)), ((52801/62500),1)]
def cutGroup7 : List Cut := [⟨10,0,false,(62583/200000)⟩, ⟨10,7,true,(54237/250000)⟩, ⟨10,11,false,(156593/500000)⟩, ⟨11,1,false,(124229/500000)⟩, ⟨11,3,true,(336617/500000)⟩, ⟨11,6,true,(28407/62500)⟩, ⟨15,5,true,(336617/500000)⟩, ⟨30,4,false,(873773/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62203/500000),(62583/200000)), ((519/4000),(124229/500000)), ((148081/200000),(27303/31250)), ((336617/500000),(841169/1000000)), ((328507/500000),(27303/31250)), ((336617/500000),(841169/1000000)), ((28407/62500),(34121/62500)), ((54237/250000),(301367/1000000)), ((137847/500000),(445731/1000000)), ((463959/1000000),(79953/125000)), ((439909/500000),1), ((62203/500000),(156593/500000)), ((288171/1000000),(31657/55000)), ((52801/62500),1)]
def cutGroup8 : List Cut := [⟨31,0,true,(62203/500000)⟩, ⟨32,11,true,(62203/500000)⟩, ⟨33,2,false,(27303/31250)⟩, ⟨34,4,false,(27303/31250)⟩, ⟨21,3,false,(841169/1000000)⟩, ⟨22,5,false,(841169/1000000)⟩, ⟨23,1,true,(519/4000)⟩, ⟨16,9,true,(463959/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,4,true,(336617/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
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
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  exact coordinate_bounds p hbox hs hstate75


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-19810252083/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-62034350343/275000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-132770436891/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-137966897961/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-8813949827/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((15956676711/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-8095530967/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-1509867847/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-115571006231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-174225877243/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-31463727037/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-371867/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-79322978209/343750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-963168596473/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-114693593933/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-115350080513/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-13775158599/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-135833486853/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-986678953/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb20 := (Bracket.fact (7,9,0) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht19 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨169, false, (613252501047/1375000000000)⟩, ⟨568, false, (14560549847/31250000000)⟩, ⟨156, false, (39505684477/62500000000)⟩, ⟨145, false, (163383/500000)⟩, ⟨139, false, (462684335381/687500000000)⟩, ⟨356, false, (26199/62500)⟩, ⟨135, false, (27303/31250)⟩, ⟨346, false, (24416777729/62500000000)⟩, ⟨134, false, (841169/1000000)⟩, ⟨126, false, (97296282421/250000000000)⟩, ⟨248, false, (2495052003/4000000000)⟩, ⟨123, false, (312892156437/500000000000)⟩, ⟨235, false, (371973/500000)⟩, ⟨234, false, (312892156437/500000000000)⟩, ⟨89, false, (437797/500000)⟩, ⟨78, false, (257609/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨18, false, (716763/1000000)⟩, ⟨16, false, (24456670323/62500000000)⟩, ⟨58, false, (437797/500000)⟩, ⟨56, false, (28684401287/62500000000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨14, false, (716763/1000000)⟩, ⟨39, false, (575168554879/687500000000)⟩, ⟨13, false, (19569780189/31250000000)⟩, ⟨35, false, (27303/31250)⟩, ⟨34, false, (3025189089/3906250000)⟩, ⟨25, false, (44410434877/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (24759923989/50000000000)⟩, ⟨156, true, (39887257607/100000000000)⟩, ⟨469, true, (79322978209/343750000000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (371867/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (113491039219/1000000000000)⟩, ⟨456, true, (8768661937/62500000000)⟩, ⟨145, true, (158831/1000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (683902837101/1000000000000)⟩, ⟨349, true, (211340417163/687500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (318825992321/1000000000000)⟩, ⟨134, true, (336617/500000)⟩, ⟨345, true, (3947/31250)⟩, ⟨126, true, (9631251241/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (61955238407/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (336617/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (26681729439/250000000000)⟩, ⟨235, true, (491947/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (103833486549/1000000000000)⟩, ⟨16, true, (10235581833/62500000000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (121289500823/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (27363659527/250000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143877237307/200000000000)⟩, ⟨34, true, (26538049767/50000000000)⟩, ⟨28, true, (27363659527/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (613252501047/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((613252501047/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (14560549847/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((14560549847/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (39505684477/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((39505684477/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (163383/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((163383/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (462684335381/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((462684335381/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (26199/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((26199/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (27303/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((27303/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (24416777729/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((24416777729/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (841169/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((841169/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (97296282421/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((97296282421/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (2495052003/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((2495052003/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (312892156437/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((312892156437/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (371973/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((371973/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (312892156437/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((312892156437/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (437797/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((437797/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (257609/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((257609/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (225675182651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((225675182651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (716763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((716763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (24456670323/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((24456670323/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437797/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437797/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (28684401287/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((28684401287/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (716763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((716763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (716763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((716763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (575168554879/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((575168554879/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (19569780189/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((19569780189/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (27303/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((27303/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3025189089/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3025189089/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (44410434877/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((44410434877/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (24759923989/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-24759923989/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (39887257607/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-39887257607/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (79322978209/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-79322978209/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (371867/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-371867/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (113491039219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-113491039219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (8768661937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-8768661937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (158831/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-158831/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (683902837101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-683902837101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (211340417163/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-211340417163/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (318825992321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-318825992321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (336617/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-336617/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (3947/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-3947/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (9631251241/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-9631251241/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (61955238407/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-61955238407/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (336617/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-336617/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (26681729439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-26681729439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (491947/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-491947/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,9) false (103833486549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 true
              [(-1,[5, 12]), (1,[0, 12])] ((-103833486549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (10235581833/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10235581833/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (121289500823/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-121289500823/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (27363659527/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-27363659527/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (143877237307/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-143877237307/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (26538049767/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-26538049767/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (27363659527/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-27363659527/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (-1,[679, 15]), (1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 4 5 7
def clause : Clause := [[(-1,[45, 679]), (1,[457, 69]), (-1,[57, 469]), (-1,[47, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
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
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,5,1,7,8⟩
def clause : Clause := [[(-1,[15, 78]), (-1,[57, 18]), (1,[58, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(-1,[36, 679]), (1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (1,[689, 37]), (-1,[89, 367]), (-1,[69, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 0 5 7 9
def clause : Clause := [[(-1,[57, 689]), (-1,[579, 68]), (1,[79, 568]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(1,[356, 678]), (-1,[367, 568]), (-1,[368, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,3,7,8,9⟩
def clause : Clause := [[(-1,[367, 689]), (-1,[368, 679]), (1,[369, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,0,3,5,6⟩
def clause : Clause := [[(1,[38, 568]), (-1,[58, 368]), (1,[68, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨8,3,5,6,7⟩
def clause : Clause := [[(-1,[358, 678]), (-1,[368, 578]), (1,[378, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 6 3 5 7 9
def clause : Clause := [[(1,[357, 69]), (-1,[579, 36]), (-1,[379, 56]), (-1,[359, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    signed_clause hs C77.terms (by
      have h := p.upper_area.1
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 66, 47], ⟨13, true, (349769/1000000)⟩⟩, ⟨.polynomial 1, [73, 70, 41], ⟨45, true, (299491/1000000)⟩⟩, ⟨.polynomial 2, [68, 66, 32], ⟨18, true, (349769/1000000)⟩⟩, ⟨.polynomial 3, [86, 1, 85, 81, 28], ⟨24, true, (25171/125000)⟩⟩, ⟨.polynomial 4, [81, 68, 78, 74, 23], ⟨36, true, (22257/200000)⟩⟩, ⟨.polynomial 5, [80, 72, 78, 74, 30], ⟨79, true, (10357/100000)⟩⟩, ⟨.polynomial 6, [84, 53, 1, 58, 30], ⟨346, true, (198459/1000000)⟩⟩, ⟨.polynomial 7, [81, 56, 80, 57, 33], ⟨389, true, (25357/200000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (25357/200000)⟩, ⟨346, true, (198459/1000000)⟩, ⟨79, true, (10357/100000)⟩, ⟨36, true, (22257/200000)⟩, ⟨24, true, (25171/125000)⟩, ⟨18, true, (349769/1000000)⟩, ⟨45, true, (299491/1000000)⟩, ⟨13, true, (349769/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 53, 81, 55, 32], ⟨369, true, (152643/1000000)⟩⟩, ⟨.polynomial 9, [61, 52, 59, 56, 16], ⟨138, true, (45601/250000)⟩⟩, ⟨.polynomial 10, [81, 65, 79, 66, 37], ⟨157, true, (154591/1000000)⟩⟩, ⟨.polynomial 11, [9, 43, 82, 49, 14], ⟨59, true, (154277/1000000)⟩⟩, ⟨.polynomial 12, [65, 44, 60, 50, 15], ⟨359, true, (23059/100000)⟩⟩, ⟨.polynomial 13, [54, 45, 51, 47, 16], ⟨569, true, (38363/250000)⟩⟩, ⟨.polynomial 14, [53, 46, 52, 47, 17], ⟨589, true, (33481/200000)⟩⟩, ⟨.polynomial 15, [62, 83, 58, 86, 5, 85, 40], ⟨168, true, (157941/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (157941/1000000)⟩, ⟨589, true, (33481/200000)⟩, ⟨569, true, (38363/250000)⟩, ⟨359, true, (23059/100000)⟩, ⟨59, true, (154277/1000000)⟩, ⟨157, true, (154591/1000000)⟩, ⟨138, true, (45601/250000)⟩, ⟨369, true, (152643/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 4, 44, 93, 7, 85, 36], ⟨379, true, (103983/500000)⟩⟩, ⟨.polynomial 17, [48, 5, 45, 88, 46, 86, 37], ⟨179, true, (17119/125000)⟩⟩, ⟨.polynomial 18, [76, 82, 55, 97, 75, 15, 27], ⟨48, true, (349041/1000000)⟩⟩, ⟨.polynomial 19, [67, 83, 53, 93, 66, 87, 36], ⟨356, true, (239693/1000000)⟩⟩, ⟨.polynomial 19, [68, 84, 54, 94, 67, 88, 25], ⟨18, true, (102463/250000)⟩⟩, ⟨.polynomial 20, [65, 83, 49, 95, 4, 85, 36], ⟨369, true, (182567/1000000)⟩⟩, ⟨.polynomial 21, [6, 18, 86, 80, 1, 79, 32], ⟨16, true, (21247/100000)⟩⟩, ⟨.polynomial 21, [7, 19, 87, 81, 2, 80, 41], ⟨248, true, (5292/15625)⟩⟩]
def state2 : List Endpoint := [⟨248, true, (5292/15625)⟩, ⟨16, true, (21247/100000)⟩, ⟨369, true, (182567/1000000)⟩, ⟨18, true, (102463/250000)⟩, ⟨356, true, (239693/1000000)⟩, ⟨48, true, (349041/1000000)⟩, ⟨179, true, (17119/125000)⟩, ⟨379, true, (103983/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [71, 0, 67, 82, 14, 81, 37], ⟨168, true, (44373/250000)⟩⟩, ⟨.polynomial 23, [21, 72, 82, 24, 105, 77, 36], ⟨46, true, (90979/500000)⟩⟩, ⟨.polynomial 24, [0, 16, 90, 78, 7, 73, 50], ⟨468, true, (102407/500000)⟩⟩, ⟨.polynomial 25, [97, 17, 91, 75, 95, 74, 51], ⟨568, true, (285893/1000000)⟩⟩, ⟨.polynomial 25, [98, 18, 92, 76, 96, 75, 29], ⟨13, true, (48031/125000)⟩⟩, ⟨.polynomial 26, [57, 0, 23, 76, 92, 75, 33], ⟨67, true, (21193/200000)⟩⟩, ⟨.polynomial 27, [112, 74, 85, 25, 99, 90, 35], ⟨27, true, (55133/500000)⟩⟩, ⟨.polynomial 28, [105, 59, 23, 1, 93, 75, 54], ⟨678, true, (105373/1000000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (105373/1000000)⟩, ⟨27, true, (55133/500000)⟩, ⟨67, true, (21193/200000)⟩, ⟨13, true, (48031/125000)⟩, ⟨568, true, (285893/1000000)⟩, ⟨468, true, (102407/500000)⟩, ⟨46, true, (90979/500000)⟩, ⟨168, true, (44373/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨678, true, (105373/1000000)⟩, ⟨27, true, (55133/500000)⟩, ⟨67, true, (21193/200000)⟩, ⟨568, true, (285893/1000000)⟩, ⟨468, true, (102407/500000)⟩, ⟨46, true, (90979/500000)⟩, ⟨168, true, (44373/250000)⟩, ⟨16, true, (21247/100000)⟩, ⟨369, true, (182567/1000000)⟩, ⟨356, true, (239693/1000000)⟩, ⟨179, true, (17119/125000)⟩, ⟨379, true, (103983/500000)⟩, ⟨589, true, (33481/200000)⟩, ⟨569, true, (38363/250000)⟩, ⟨359, true, (23059/100000)⟩, ⟨59, true, (154277/1000000)⟩, ⟨157, true, (154591/1000000)⟩, ⟨138, true, (45601/250000)⟩, ⟨389, true, (25357/200000)⟩, ⟨346, true, (198459/1000000)⟩, ⟨36, true, (22257/200000)⟩, ⟨45, true, (299491/1000000)⟩, ⟨169, false, (613252501047/1375000000000)⟩, ⟨156, false, (39505684477/62500000000)⟩, ⟨145, false, (163383/500000)⟩, ⟨139, false, (462684335381/687500000000)⟩, ⟨135, false, (27303/31250)⟩, ⟨134, false, (841169/1000000)⟩, ⟨248, false, (2495052003/4000000000)⟩, ⟨123, false, (312892156437/500000000000)⟩, ⟨235, false, (371973/500000)⟩, ⟨234, false, (312892156437/500000000000)⟩, ⟨89, false, (437797/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨58, false, (437797/500000)⟩, ⟨56, false, (28684401287/62500000000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨14, false, (716763/1000000)⟩, ⟨13, false, (19569780189/31250000000)⟩, ⟨35, false, (27303/31250)⟩, ⟨34, false, (3025189089/3906250000)⟩, ⟨25, false, (44410434877/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (79322978209/343750000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (158831/1000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (683902837101/1000000000000)⟩, ⟨349, true, (211340417163/687500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (318825992321/1000000000000)⟩, ⟨134, true, (336617/500000)⟩, ⟨345, true, (3947/31250)⟩, ⟨126, true, (9631251241/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (336617/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (26681729439/250000000000)⟩, ⟨235, true, (491947/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (103833486549/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (121289500823/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (27363659527/250000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (143877237307/200000000000)⟩, ⟨34, true, (26538049767/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 30, 32, 34, 35, 36, 38, 40, 42, 43, 44, 45, 46, 48, 51, 52, 53, 54, 56, 57, 58, 59, 60, 63, 64, 67, 68, 70, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 96, 97, 101, 103, 104, 105, 106, 107, 109, 110, 112, 113, 115] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [54, 42, 44, 51, 14, 43, 25], ⟨567, true, (139223/1000000)⟩⟩, ⟨.polynomial 30, [76, 43, 70, 9, 75, 14, 34], ⟨357, true, (280701/1000000)⟩⟩, ⟨.polynomial 31, [23, 44, 71, 47, 73, 15, 35], ⟨457, true, (1127/8000)⟩⟩, ⟨.polynomial 32, [4, 72, 64], ⟨25, true, (148133/500000)⟩⟩, ⟨.polynomial 33, [24, 11, 57], ⟨13, true, (83351/200000)⟩⟩, ⟨.polynomial 34, [25, 7, 56], ⟨37, true, (1241/4000)⟩⟩, ⟨.polynomial 35, [77, 75, 3], ⟨45, true, (523/1600)⟩⟩, ⟨.polynomial 36, [12, 74, 11], ⟨48, true, (119943/250000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (119943/250000)⟩, ⟨45, true, (523/1600)⟩, ⟨37, true, (1241/4000)⟩, ⟨13, true, (83351/200000)⟩, ⟨25, true, (148133/500000)⟩, ⟨457, true, (1127/8000)⟩, ⟨357, true, (280701/1000000)⟩, ⟨567, true, (139223/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [77, 10, 7], ⟨56, true, (84547/250000)⟩⟩, ⟨.polynomial 38, [0, 76, 12], ⟨58, true, (717081/1000000)⟩⟩, ⟨.polynomial 39, [17, 77, 16], ⟨18, true, (241481/500000)⟩⟩, ⟨.polynomial 40, [76, 73, 30], ⟨234, true, (79637/200000)⟩⟩, ⟨.polynomial 41, [55, 22, 54], ⟨169, true, (40369/125000)⟩⟩, ⟨.polynomial 42, [1], ⟨123, true, (79637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [55, 75, 83, 15, 93, 53], ⟨37, false, (4883/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [54, 13, 84, 9, 94, 11], ⟨27, true, (115103/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (115103/1000000)⟩, ⟨37, false, (4883/10000)⟩, ⟨123, true, (79637/200000)⟩, ⟨169, true, (40369/125000)⟩, ⟨234, true, (79637/200000)⟩, ⟨18, true, (241481/500000)⟩, ⟨58, true, (717081/1000000)⟩, ⟨56, true, (84547/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [55, 14, 85, 10, 11, 86], ⟨17, true, (130501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [56, 15, 86, 11, 89, 32], ⟨79, true, (8041/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 69, 20, 38, 11, 77, 15], ⟨456, true, (10489/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 65, 2, 90, 96, 81, 79], ⟨267, true, (52963/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [55, 19, 22, 89, 88, 64, 7], ⟨179, true, (71441/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [55, 24, 88, 12, 96, 94], ⟨36, true, (29671/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 25, 89, 13, 101, 88, 86], ⟨236, true, (135373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [56, 65, 5, 25, 98, 32, 37], ⟨357, true, (3339/10000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (3339/10000)⟩, ⟨236, true, (135373/1000000)⟩, ⟨36, true, (29671/250000)⟩, ⟨179, true, (71441/500000)⟩, ⟨267, true, (52963/500000)⟩, ⟨456, true, (10489/62500)⟩, ⟨79, true, (8041/62500)⟩, ⟨17, true, (130501/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 66, 6, 26, 17, 5, 71], ⟨457, true, (162517/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [58, 67, 7, 27, 15, 28, 37], ⟨578, true, (314439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 45, 88, 3, 22, 101, 19], ⟨56, true, (45721/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 46, 89, 4, 11, 21, 98], ⟨67, true, (26459/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [59, 47, 90, 5, 14, 91], ⟨126, true, (204813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 48, 91, 6, 90, 5, 4], ⟨567, true, (143839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [59, 83, 1, 7, 18, 88], ⟨346, true, (204813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 77, 83, 88, 45, 78, 75], ⟨579, true, (27053/250000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (27053/250000)⟩, ⟨346, true, (204813/1000000)⟩, ⟨567, true, (143839/1000000)⟩, ⟨126, true, (204813/1000000)⟩, ⟨67, true, (26459/200000)⟩, ⟨56, true, (45721/125000)⟩, ⟨578, true, (314439/1000000)⟩, ⟨457, true, (162517/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (27053/250000)⟩, ⟨346, true, (204813/1000000)⟩, ⟨567, true, (143839/1000000)⟩, ⟨67, true, (26459/200000)⟩, ⟨56, true, (45721/125000)⟩, ⟨578, true, (314439/1000000)⟩, ⟨457, true, (162517/1000000)⟩, ⟨357, true, (3339/10000)⟩, ⟨236, true, (135373/1000000)⟩, ⟨36, true, (29671/250000)⟩, ⟨179, true, (71441/500000)⟩, ⟨267, true, (52963/500000)⟩, ⟨456, true, (10489/62500)⟩, ⟨79, true, (8041/62500)⟩, ⟨18, true, (241481/500000)⟩, ⟨48, true, (119943/250000)⟩, ⟨25, true, (148133/500000)⟩, ⟨678, true, (105373/1000000)⟩, ⟨16, true, (21247/100000)⟩, ⟨379, true, (103983/500000)⟩, ⟨359, true, (23059/100000)⟩, ⟨59, true, (154277/1000000)⟩, ⟨157, true, (154591/1000000)⟩, ⟨138, true, (45601/250000)⟩, ⟨389, true, (25357/200000)⟩, ⟨169, false, (613252501047/1375000000000)⟩, ⟨156, false, (39505684477/62500000000)⟩, ⟨145, false, (163383/500000)⟩, ⟨139, false, (462684335381/687500000000)⟩, ⟨135, false, (27303/31250)⟩, ⟨248, false, (2495052003/4000000000)⟩, ⟨123, false, (312892156437/500000000000)⟩, ⟨235, false, (371973/500000)⟩, ⟨234, false, (312892156437/500000000000)⟩, ⟨89, false, (437797/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨58, false, (437797/500000)⟩, ⟨56, false, (28684401287/62500000000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨13, false, (19569780189/31250000000)⟩, ⟨35, false, (27303/31250)⟩, ⟨34, false, (3025189089/3906250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (158831/1000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (683902837101/1000000000000)⟩, ⟨349, true, (211340417163/687500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (336617/500000)⟩, ⟨345, true, (3947/31250)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (121289500823/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (27363659527/250000000000)⟩, ⟨34, true, (26538049767/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 24, 28, 32, 39, 43, 46, 47, 48, 49, 50, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 96, 99, 101, 102, 103, 104, 105, 108, 109, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [26, 43, 2, 22, 16, 69, 68], ⟨27, true, (61453/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [26, 43, 11, 44, 57, 2, 55], ⟨347, true, (8097/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [27, 44, 12, 45, 25, 51, 26], ⟨378, true, (118687/1000000)⟩⟩, ⟨.polynomial 43, [53, 5], ⟨35, true, (743689/1000000)⟩⟩, ⟨.polynomial 44, [6, 21], ⟨58, true, (378031/500000)⟩⟩, ⟨.polynomial 45, [22, 47], ⟨89, true, (705223/1000000)⟩⟩, ⟨.polynomial 46, [5, 68, 64], ⟨25, true, (154453/500000)⟩⟩, ⟨.polynomial 47, [47, 16, 11], ⟨356, false, (97311/250000)⟩⟩]
def state8 : List Endpoint := [⟨356, false, (97311/250000)⟩, ⟨25, true, (154453/500000)⟩, ⟨89, true, (705223/1000000)⟩, ⟨58, true, (378031/500000)⟩, ⟨35, true, (743689/1000000)⟩, ⟨378, true, (118687/1000000)⟩, ⟨347, true, (8097/25000)⟩, ⟨27, true, (61453/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [48, 70, 15], ⟨37, false, (111699/250000)⟩⟩, ⟨.polynomial 0, [18, 27, 61], ⟨13, true, (212077/500000)⟩⟩, ⟨.polynomial 49, [19, 13, 60], ⟨37, true, (343979/1000000)⟩⟩, ⟨.polynomial 1, [75, 73, 17], ⟨45, true, (348517/1000000)⟩⟩, ⟨.polynomial 50, [74, 15, 14], ⟨56, true, (184567/500000)⟩⟩, ⟨.polynomial 50, [50, 75, 15], ⟨67, false, (6941/31250)⟩⟩, ⟨.polynomial 51, [50, 1, 75], ⟨568, false, (20673/50000)⟩⟩, ⟨.polynomial 52, [51, 77, 20], ⟨78, false, (93631/200000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (93631/200000)⟩, ⟨568, false, (20673/50000)⟩, ⟨67, false, (6941/31250)⟩, ⟨56, true, (184567/500000)⟩, ⟨45, true, (348517/1000000)⟩, ⟨37, true, (343979/1000000)⟩, ⟨13, true, (212077/500000)⟩, ⟨37, false, (111699/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [19, 29, 58], ⟨69, true, (353951/1000000)⟩⟩, ⟨.polynomial 53, [52, 20, 59], ⟨79, false, (28257/125000)⟩⟩, ⟨.polynomial 54, [21, 79, 35], ⟨78, true, (82667/250000)⟩⟩, ⟨.polynomial 55, [27, 30, 69], ⟨237, true, (334299/1000000)⟩⟩, ⟨.polynomial 56, [71, 39, 30], ⟨139, true, (55481/125000)⟩⟩, ⟨.polynomial 3, [91, 9, 14, 88, 61], ⟨24, true, (112377/500000)⟩⟩, ⟨.polynomial 4, [18, 83, 88, 9, 58], ⟨36, true, (125133/1000000)⟩⟩, ⟨.polynomial 5, [12, 44, 88, 85, 63], ⟨79, true, (33653/250000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (33653/250000)⟩, ⟨36, true, (125133/1000000)⟩, ⟨24, true, (112377/500000)⟩, ⟨139, true, (55481/125000)⟩, ⟨237, true, (334299/1000000)⟩, ⟨78, true, (82667/250000)⟩, ⟨79, false, (28257/125000)⟩, ⟨69, true, (353951/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [87, 5, 86, 38, 60], ⟨17, true, (142907/1000000)⟩⟩, ⟨.polynomial 58, [21, 80, 91, 82, 66], ⟨358, true, (107157/1000000)⟩⟩, ⟨.polynomial 6, [93, 78, 3, 82, 65], ⟨346, true, (106673/500000)⟩⟩, ⟨.polynomial 59, [23, 77, 4, 34, 18], ⟨356, true, (31039/125000)⟩⟩, ⟨.polynomial 60, [81, 77, 2, 80, 20], ⟨138, true, (189003/1000000)⟩⟩, ⟨.polynomial 11, [17, 73, 92, 75, 56], ⟨59, true, (16823/100000)⟩⟩, ⟨.polynomial 61, [86, 74, 9, 78, 59], ⟨149, true, (152349/1000000)⟩⟩, ⟨.polynomial 62, [18, 80, 92, 3, 16], ⟨36, true, (69441/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (69441/500000)⟩, ⟨149, true, (152349/1000000)⟩, ⟨59, true, (16823/100000)⟩, ⟨138, true, (189003/1000000)⟩, ⟨356, true, (31039/125000)⟩, ⟨346, true, (106673/500000)⟩, ⟨358, true, (107157/1000000)⟩, ⟨17, true, (142907/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨36, true, (69441/500000)⟩, ⟨149, true, (152349/1000000)⟩, ⟨59, true, (16823/100000)⟩, ⟨138, true, (189003/1000000)⟩, ⟨346, true, (106673/500000)⟩, ⟨17, true, (142907/1000000)⟩, ⟨79, true, (33653/250000)⟩, ⟨24, true, (112377/500000)⟩, ⟨237, true, (334299/1000000)⟩, ⟨79, false, (28257/125000)⟩, ⟨69, true, (353951/1000000)⟩, ⟨78, false, (93631/200000)⟩, ⟨568, false, (20673/50000)⟩, ⟨67, false, (6941/31250)⟩, ⟨56, true, (184567/500000)⟩, ⟨45, true, (348517/1000000)⟩, ⟨13, true, (212077/500000)⟩, ⟨37, false, (111699/250000)⟩, ⟨356, false, (97311/250000)⟩, ⟨25, true, (154453/500000)⟩, ⟨89, true, (705223/1000000)⟩, ⟨58, true, (378031/500000)⟩, ⟨35, true, (743689/1000000)⟩, ⟨378, true, (118687/1000000)⟩, ⟨347, true, (8097/25000)⟩, ⟨579, true, (27053/250000)⟩, ⟨567, true, (143839/1000000)⟩, ⟨457, true, (162517/1000000)⟩, ⟨357, true, (3339/10000)⟩, ⟨236, true, (135373/1000000)⟩, ⟨456, true, (10489/62500)⟩, ⟨48, true, (119943/250000)⟩, ⟨359, true, (23059/100000)⟩, ⟨145, false, (163383/500000)⟩, ⟨139, false, (462684335381/687500000000)⟩, ⟨248, false, (2495052003/4000000000)⟩, ⟨123, false, (312892156437/500000000000)⟩, ⟨235, false, (371973/500000)⟩, ⟨234, false, (312892156437/500000000000)⟩, ⟨89, false, (437797/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨58, false, (437797/500000)⟩, ⟨56, false, (28684401287/62500000000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨13, false, (19569780189/31250000000)⟩, ⟨35, false, (27303/31250)⟩, ⟨34, false, (3025189089/3906250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (683902837101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (336617/500000)⟩, ⟨345, true, (3947/31250)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (27363659527/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 7, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 38, 39, 40, 44, 47, 52, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 100, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [0, 47, 10, 54, 13], ⟨369, true, (12897/62500)⟩⟩, ⟨.polynomial 64, [68, 53, 22, 59, 44], ⟨358, true, (1123/10000)⟩⟩, ⟨.polynomial 16, [56, 4, 49, 24, 1, 67, 44], ⟨379, true, (113301/500000)⟩⟩, ⟨.polynomial 65, [52, 69, 4, 68, 54, 8, 12], ⟨145, true, (159729/1000000)⟩⟩, ⟨.polynomial 66, [30, 71, 58, 25, 32, 68, 15], ⟨356, true, (31269/125000)⟩⟩, ⟨.polynomial 23, [12, 61, 67, 21, 73, 64, 41], ⟨46, true, (24561/125000)⟩⟩, ⟨.polynomial 24, [0, 9, 70, 65, 37, 62, 50], ⟨468, true, (230531/1000000)⟩⟩, ⟨.polynomial 25, [21, 10, 71, 64, 28, 63, 51], ⟨568, true, (325253/1000000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (325253/1000000)⟩, ⟨468, true, (230531/1000000)⟩, ⟨46, true, (24561/125000)⟩, ⟨356, true, (31269/125000)⟩, ⟨145, true, (159729/1000000)⟩, ⟨379, true, (113301/500000)⟩, ⟨358, true, (1123/10000)⟩, ⟨369, true, (12897/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [22, 11, 72, 65, 29, 64, 20], ⟨13, true, (492633/1000000)⟩⟩, ⟨.polynomial 26, [56, 0, 15, 65, 19, 64, 43], ⟨67, true, (135589/1000000)⟩⟩, ⟨.polynomial 27, [29, 64, 71, 10, 75, 39, 28], ⟨27, true, (139331/1000000)⟩⟩, ⟨.polynomial 67, [25, 34, 75, 39, 32, 65, 23], ⟨37, true, (351129/1000000)⟩⟩, ⟨.polynomial 68, [76, 9, 32, 66, 22, 35, 29], ⟨689, true, (287981/1000000)⟩⟩, ⟨.polynomial 69, [82, 43, 35, 75, 32, 17, 50], ⟨46, true, (101267/500000)⟩⟩, ⟨.polynomial 70, [12, 4, 35, 68, 81, 40, 59], ⟨678, true, (57963/500000)⟩⟩, ⟨.polynomial 71, [84, 0, 23, 79, 4, 68, 32], ⟨268, true, (24543/200000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (24543/200000)⟩, ⟨678, true, (57963/500000)⟩, ⟨46, true, (101267/500000)⟩, ⟨689, true, (287981/1000000)⟩, ⟨37, true, (351129/1000000)⟩, ⟨27, true, (139331/1000000)⟩, ⟨67, true, (135589/1000000)⟩, ⟨13, true, (492633/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [81, 3, 41, 80, 18, 1, 28], ⟨79, true, (34071/250000)⟩⟩, ⟨.polynomial 32, [6, 82, 78], ⟨25, true, (325331/1000000)⟩⟩, ⟨.polynomial 73, [18, 4, 22], ⟨34, true, (277381/500000)⟩⟩, ⟨.polynomial 74, [64, 10, 76], ⟨15, true, (302839/1000000)⟩⟩, ⟨.polynomial 75, [8, 85, 48], ⟨35, true, (778029/1000000)⟩⟩, ⟨.polynomial 34, [21, 11, 75], ⟨37, true, (367471/1000000)⟩⟩, ⟨.polynomial 76, [0, 5, 19], ⟨39, true, (730357/1000000)⟩⟩, ⟨.polynomial 36, [9, 87, 16], ⟨48, true, (105213/200000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (105213/200000)⟩, ⟨39, true, (730357/1000000)⟩, ⟨37, true, (367471/1000000)⟩, ⟨35, true, (778029/1000000)⟩, ⟨15, true, (302839/1000000)⟩, ⟨34, true, (277381/500000)⟩, ⟨25, true, (325331/1000000)⟩, ⟨79, true, (34071/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨48, true, (105213/200000)⟩, ⟨39, true, (730357/1000000)⟩, ⟨37, true, (367471/1000000)⟩, ⟨35, true, (778029/1000000)⟩, ⟨15, true, (302839/1000000)⟩, ⟨34, true, (277381/500000)⟩, ⟨25, true, (325331/1000000)⟩, ⟨268, true, (24543/200000)⟩, ⟨678, true, (57963/500000)⟩, ⟨67, true, (135589/1000000)⟩, ⟨13, true, (492633/1000000)⟩, ⟨568, true, (325253/1000000)⟩, ⟨356, true, (31269/125000)⟩, ⟨145, true, (159729/1000000)⟩, ⟨358, true, (1123/10000)⟩, ⟨36, true, (69441/500000)⟩, ⟨59, true, (16823/100000)⟩, ⟨237, true, (334299/1000000)⟩, ⟨45, true, (348517/1000000)⟩, ⟨37, false, (111699/250000)⟩, ⟨347, true, (8097/25000)⟩, ⟨567, true, (143839/1000000)⟩, ⟨457, true, (162517/1000000)⟩, ⟨357, true, (3339/10000)⟩, ⟨359, true, (23059/100000)⟩, ⟨145, false, (163383/500000)⟩, ⟨248, false, (2495052003/4000000000)⟩, ⟨235, false, (371973/500000)⟩, ⟨234, false, (312892156437/500000000000)⟩, ⟨89, false, (437797/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨58, false, (437797/500000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨13, false, (19569780189/31250000000)⟩, ⟨35, false, (27303/31250)⟩, ⟨34, false, (3025189089/3906250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (683902837101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (336617/500000)⟩, ⟨345, true, (3947/31250)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (27363659527/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 15, 16, 19, 20, 22, 24, 26, 32, 39, 41, 48, 50, 51, 52, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [54, 9, 21], ⟨56, true, (93107/250000)⟩⟩, ⟨.polynomial 38, [0, 54, 12], ⟨58, true, (790681/1000000)⟩⟩, ⟨.polynomial 77, [15], ⟨134, false, (840271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [37, 15, 2, 18, 13, 7], ⟨16, true, (64533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [38, 27, 58, 6, 61, 10], ⟨27, true, (146731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [39, 28, 59, 7, 61, 36], ⟨78, false, (109029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [40, 29, 60, 8, 7, 22], ⟨79, true, (74249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [41, 30, 61, 9, 7, 54, 48], ⟨478, true, (32313/125000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (32313/125000)⟩, ⟨79, true, (74249/500000)⟩, ⟨78, false, (109029/250000)⟩, ⟨27, true, (146731/1000000)⟩, ⟨16, true, (64533/250000)⟩, ⟨134, false, (840271/1000000)⟩, ⟨58, true, (790681/1000000)⟩, ⟨56, true, (93107/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [42, 31, 62, 10, 12, 54], ⟨157, true, (188533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [42, 54, 5, 24, 14, 57], ⟨346, true, (231691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [43, 55, 6, 25, 13, 56], ⟨356, true, (133607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [30, 54, 20, 26, 29, 60, 33], ⟨456, true, (183813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [31, 55, 21, 27, 12, 59, 4], ⟨468, true, (234587/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [43, 49, 6, 22, 16, 2, 37], ⟨357, true, (177719/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 50, 7, 23, 32, 2, 54], ⟨457, true, (175527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 23, 68, 24, 72, 32, 67], ⟨236, true, (18057/125000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (18057/125000)⟩, ⟨457, true, (175527/1000000)⟩, ⟨357, true, (177719/500000)⟩, ⟨468, true, (234587/1000000)⟩, ⟨456, true, (183813/1000000)⟩, ⟨356, true, (133607/500000)⟩, ⟨346, true, (231691/1000000)⟩, ⟨157, true, (188533/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 6, 67, 0, 11, 18, 71], ⟨67, true, (153683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 7, 68, 1, 67, 3, 2], ⟨567, true, (37763/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [44, 5, 25, 69, 24, 36, 16], ⟨56, true, (399273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 58, 63, 39, 43, 59, 57], ⟨579, true, (27057/250000)⟩⟩, ⟨.polynomial 47, [54, 35, 1], ⟨356, false, (335541/1000000)⟩⟩, ⟨.polynomial 48, [23, 75, 7], ⟨35, true, (815909/1000000)⟩⟩, ⟨.polynomial 48, [56, 76, 8], ⟨37, false, (212629/500000)⟩⟩, ⟨.polynomial 49, [0, 6, 66], ⟨36, false, (7143/40000)⟩⟩]
def state17 : List Endpoint := [⟨36, false, (7143/40000)⟩, ⟨37, false, (212629/500000)⟩, ⟨35, true, (815909/1000000)⟩, ⟨356, false, (335541/1000000)⟩, ⟨579, true, (27057/250000)⟩, ⟨56, true, (399273/1000000)⟩, ⟨567, true, (37763/250000)⟩, ⟨67, true, (153683/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, false, (7143/40000)⟩, ⟨37, false, (212629/500000)⟩, ⟨35, true, (815909/1000000)⟩, ⟨356, false, (335541/1000000)⟩, ⟨579, true, (27057/250000)⟩, ⟨56, true, (399273/1000000)⟩, ⟨567, true, (37763/250000)⟩, ⟨67, true, (153683/1000000)⟩, ⟨457, true, (175527/1000000)⟩, ⟨357, true, (177719/500000)⟩, ⟨456, true, (183813/1000000)⟩, ⟨157, true, (188533/1000000)⟩, ⟨79, true, (74249/500000)⟩, ⟨15, true, (302839/1000000)⟩, ⟨678, true, (57963/500000)⟩, ⟨568, true, (325253/1000000)⟩, ⟨358, true, (1123/10000)⟩, ⟨36, true, (69441/500000)⟩, ⟨145, false, (163383/500000)⟩, ⟨235, false, (371973/500000)⟩, ⟨89, false, (437797/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨58, false, (437797/500000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨35, false, (27303/31250)⟩, ⟨34, false, (3025189089/3906250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (683902837101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3947/31250)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 15, 17, 28, 32, 35, 38, 39, 49, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 70, 71, 73, 76, 77, 78, 79, 81] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [1, 17, 32], ⟨67, false, (6043/31250)⟩⟩, ⟨.polynomial 1, [40, 39, 9], ⟨45, true, (361527/1000000)⟩⟩, ⟨.polynomial 51, [7, 39, 17], ⟨58, true, (408763/500000)⟩⟩, ⟨.polynomial 51, [25, 8, 40], ⟨568, false, (383321/1000000)⟩⟩, ⟨.polynomial 53, [11, 16, 30], ⟨69, true, (395181/1000000)⟩⟩, ⟨.polynomial 54, [12, 42, 19], ⟨78, true, (362609/1000000)⟩⟩, ⟨.polynomial 78, [17, 12, 33], ⟨156, true, (86517/200000)⟩⟩, ⟨.polynomial 79, [47, 23, 9, 43, 26], ⟨38, true, (58017/500000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (58017/500000)⟩, ⟨156, true, (86517/200000)⟩, ⟨78, true, (362609/1000000)⟩, ⟨69, true, (395181/1000000)⟩, ⟨568, false, (383321/1000000)⟩, ⟨58, true, (408763/500000)⟩, ⟨45, true, (361527/1000000)⟩, ⟨67, false, (6043/31250)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [10, 42, 0, 43, 33], ⟨358, true, (58451/500000)⟩⟩, ⟨.polynomial 59, [11, 41, 26, 18, 10], ⟨356, true, (294511/1000000)⟩⟩, ⟨.polynomial 80, [12, 40, 8, 1, 32], ⟨345, true, (8433/62500)⟩⟩, ⟨.polynomial 81, [35, 7, 8, 1, 16], ⟨358, false, (29471/125000)⟩⟩, ⟨.polynomial 11, [10, 40, 25, 41, 30], ⟨59, true, (189083/1000000)⟩⟩, ⟨.polynomial 12, [2, 41, 46, 42, 31], ⟨359, true, (46609/200000)⟩⟩, ⟨.polynomial 13, [24, 42, 43, 7, 32], ⟨569, true, (175431/1000000)⟩⟩, ⟨.polynomial 82, [32, 21, 20, 47, 18], ⟨67, true, (34637/200000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (34637/200000)⟩, ⟨569, true, (175431/1000000)⟩, ⟨359, true, (46609/200000)⟩, ⟨59, true, (189083/1000000)⟩, ⟨358, false, (29471/125000)⟩, ⟨345, true, (8433/62500)⟩, ⟨356, true, (294511/1000000)⟩, ⟨358, true, (58451/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 82, [33, 22, 21, 48, 15], ⟨356, true, (150253/500000)⟩⟩, ⟨.polynomial 62, [22, 48, 54, 0, 13], ⟨36, true, (169777/1000000)⟩⟩, ⟨.polynomial 62, [23, 49, 55, 1, 18], ⟨568, true, (364437/1000000)⟩⟩, ⟨.polynomial 62, [19, 15, 24, 50, 2], ⟨68, false, (52111/500000)⟩⟩, ⟨.polynomial 83, [4, 51, 57, 52, 20], ⟨678, true, (69313/500000)⟩⟩, ⟨.polynomial 63, [3, 47, 16, 53, 20], ⟨369, true, (33963/125000)⟩⟩, ⟨.polynomial 84, [59, 0, 17, 53, 22], ⟨689, true, (173653/500000)⟩⟩, ⟨.polynomial 85, [28, 2, 60, 29, 19], ⟨67, true, (90521/500000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (90521/500000)⟩, ⟨689, true, (173653/500000)⟩, ⟨369, true, (33963/125000)⟩, ⟨678, true, (69313/500000)⟩, ⟨68, false, (52111/500000)⟩, ⟨568, true, (364437/1000000)⟩, ⟨36, true, (169777/1000000)⟩, ⟨356, true, (150253/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨67, true, (90521/500000)⟩, ⟨689, true, (173653/500000)⟩, ⟨678, true, (69313/500000)⟩, ⟨68, false, (52111/500000)⟩, ⟨568, true, (364437/1000000)⟩, ⟨36, true, (169777/1000000)⟩, ⟨569, true, (175431/1000000)⟩, ⟨359, true, (46609/200000)⟩, ⟨59, true, (189083/1000000)⟩, ⟨358, false, (29471/125000)⟩, ⟨38, true, (58017/500000)⟩, ⟨78, true, (362609/1000000)⟩, ⟨568, false, (383321/1000000)⟩, ⟨58, true, (408763/500000)⟩, ⟨67, false, (6043/31250)⟩, ⟨37, false, (212629/500000)⟩, ⟨35, true, (815909/1000000)⟩, ⟨356, false, (335541/1000000)⟩, ⟨579, true, (27057/250000)⟩, ⟨56, true, (399273/1000000)⟩, ⟨567, true, (37763/250000)⟩, ⟨89, false, (437797/500000)⟩, ⟨69, false, (225675182651/500000000000)⟩, ⟨48, false, (716763/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 16, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 44, 45, 47, 50, 54, 55, 56, 58, 61, 62] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 85, [14, 12, 29, 20, 2], ⟨56, false, (433377/1000000)⟩⟩, ⟨.polynomial 85, [15, 13, 30, 21, 20], ⟨678, false, (150467/1000000)⟩⟩, ⟨.polynomial 86, [21, 26, 2, 8, 24], ⟨567, true, (152637/1000000)⟩⟩, ⟨.polynomial 87, [30, 7, 29, 0, 20], ⟨678, true, (71657/500000)⟩⟩, ⟨.polynomial 88, [31, 5, 30, 28, 2], ⟨369, true, (136071/500000)⟩⟩, ⟨.polynomial 89, [35, 1, 16, 2, 19], ⟨578, true, (355141/1000000)⟩⟩, ⟨.polynomial 64, [16, 31, 19, 34, 29], ⟨358, true, (121129/1000000)⟩⟩, ⟨.polynomial 90, [20, 33, 10, 16, 19], ⟨38, true, (134241/1000000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (134241/1000000)⟩, ⟨358, true, (121129/1000000)⟩, ⟨578, true, (355141/1000000)⟩, ⟨369, true, (136071/500000)⟩, ⟨678, true, (71657/500000)⟩, ⟨567, true, (152637/1000000)⟩, ⟨678, false, (150467/1000000)⟩, ⟨56, false, (433377/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 91, [1, 4, 34, 2, 20], ⟨378, true, (2629/20000)⟩⟩, ⟨.polynomial 16, [36, 17, 33, 25, 4, 39, 8], ⟨379, true, (17129/62500)⟩⟩, ⟨.polynomial 92, [28, 15, 0, 29, 17, 10, 32], ⟨357, true, (376629/1000000)⟩⟩, ⟨.polynomial 66, [8, 3, 38, 24, 0, 40, 28], ⟨78, true, (392043/1000000)⟩⟩, ⟨.polynomial 93, [30, 4, 2, 25, 19, 0, 33], ⟨357, true, (188413/500000)⟩⟩, ⟨.polynomial 67, [25, 28, 42, 0, 26, 40, 4], ⟨56, false, (197549/500000)⟩⟩]
def state22 : List Endpoint := [⟨56, false, (197549/500000)⟩, ⟨357, true, (188413/500000)⟩, ⟨78, true, (392043/1000000)⟩, ⟨357, true, (376629/1000000)⟩, ⟨379, true, (17129/62500)⟩, ⟨378, true, (2629/20000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  exact false_of_endpoints (index := areaIndex (0,5,6))
    (l := 33) (u := 0) (low := (399273/1000000)) (high := (197549/500000))
    hstate22 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmpmm
