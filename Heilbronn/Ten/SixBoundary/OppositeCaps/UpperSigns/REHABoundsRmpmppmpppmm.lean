module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmppmpppm

/-! The scalar contradiction of the RE/HA route BoundsRmpmppmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmpppmm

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-21508705348229/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21182919501/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-23788832531/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-278466111/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-46632614754033/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1440858990659/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2205811036611/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-11043143377/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7555467496341/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-190331/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((487599790359/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-766399183869/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1694211600191/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-154429888569/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨158, false, (5138891553/6300100000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (568502746333/1004000000000)⟩, ⟨136, false, (3520347608111/6275000000000)⟩, ⟨358, false, (68181/200000)⟩, ⟨357, false, (33131449/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (10445107553/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (7428720007/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨25, false, (83382670937027/125500000000000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨23, false, (40166091/125500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2275863125003/5020000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5646889661/31500500000)⟩, ⟨36, true, (21508705348229/125500000000000)⟩, ⟨35, true, (131819/200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (293745987/3150050000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2389683639/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (5138891553/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((5138891553/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (568502746333/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((568502746333/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (3520347608111/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((3520347608111/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (68181/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((68181/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (10445107553/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((10445107553/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (7428720007/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((7428720007/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25853610339/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25853610339/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (83382670937027/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((83382670937027/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (82102696437027/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((82102696437027/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (40166091/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((40166091/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2275863125003/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2275863125003/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5646889661/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5646889661/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (21508705348229/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-21508705348229/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (131819/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-131819/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (293745987/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-293745987/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2389683639/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2389683639/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 2 3 4 5 1
def clause : Clause := [[(-1,[345, 12]), (1,[145, 23]), (-1,[135, 24]), (1,[134, 25])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    signed_clause hs C70.terms (by
      have h := p.upper_area.2
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 71, 58], ⟨24, true, (279251/1000000)⟩⟩, ⟨.polynomial 1, [7, 46, 44], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [82, 72, 80, 77, 24], ⟨13, true, (131309/1000000)⟩⟩, ⟨.polynomial 3, [78, 74, 77, 76, 24], ⟨56, true, (112117/1000000)⟩⟩, ⟨.polynomial 4, [3, 56, 82, 60, 15], ⟨29, true, (51633/500000)⟩⟩, ⟨.polynomial 5, [64, 55, 62, 57, 15], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [81, 49, 3, 51, 12], ⟨36, true, (223731/1000000)⟩⟩, ⟨.polynomial 7, [56, 50, 55, 52, 13], ⟨346, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (2259/20000)⟩, ⟨36, true, (223731/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (51633/500000)⟩, ⟨56, true, (112117/1000000)⟩, ⟨13, true, (131309/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨24, true, (279251/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 66, 79, 67, 31], ⟨146, true, (138319/1000000)⟩⟩, ⟨.polynomial 9, [87, 42, 74, 68, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [56, 1, 53, 48, 17], ⟨156, true, (148833/1000000)⟩⟩, ⟨.polynomial 11, [59, 42, 52, 49, 17], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [60, 40, 54, 3, 15], ⟨147, true, (5519/40000)⟩⟩, ⟨.polynomial 13, [59, 41, 55, 2, 16], ⟨157, true, (69859/500000)⟩⟩, ⟨.polynomial 14, [68, 57, 67, 59, 12], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [6, 95, 58, 14, 7, 93, 22], ⟨26, true, (2311/20000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (2311/20000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (69859/500000)⟩, ⟨147, true, (5519/40000)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (148833/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (138319/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 95, 66, 91, 77, 85, 30], ⟨237, true, (2483/15625)⟩⟩, ⟨.polynomial 17, [60, 86, 45, 92, 59, 13, 33], ⟨367, true, (73993/500000)⟩⟩, ⟨.polynomial 18, [78, 85, 56, 2, 73, 89, 29], ⟨56, true, (30639/200000)⟩⟩, ⟨.polynomial 19, [79, 82, 53, 95, 75, 88, 28], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [95, 70, 64, 15, 89, 81, 29], ⟨37, true, (38531/250000)⟩⟩, ⟨.polynomial 21, [93, 66, 88, 70, 92, 67, 41], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [21, 8, 81, 91, 100, 58, 39], ⟨257, true, (18627/125000)⟩⟩, ⟨.polynomial 23, [80, 50, 73, 1, 79, 51, 31], ⟨479, true, (156439/1000000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (156439/1000000)⟩, ⟨257, true, (18627/125000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (38531/250000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30639/200000)⟩, ⟨367, true, (73993/500000)⟩, ⟨237, true, (2483/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 52, 69, 90, 5, 66, 42], ⟨157, true, (142801/1000000)⟩⟩, ⟨.polynomial 25, [13, 76, 15, 57, 81, 53, 36], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [75, 54, 64, 8, 72, 58, 33], ⟨567, true, (107593/1000000)⟩⟩, ⟨.polynomial 27, [102, 52, 96, 67, 6, 57, 32], ⟨68, true, (7981/62500)⟩⟩, ⟨.polynomial 28, [12, 99, 86], ⟨24, true, (6031/20000)⟩⟩, ⟨.polynomial 29, [9, 95, 16], ⟨14, true, (181317/500000)⟩⟩, ⟨.polynomial 30, [10, 93, 6], ⟨49, true, (190549/500000)⟩⟩, ⟨.polynomial 31, [100, 97, 6], ⟨15, true, (328801/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (328801/1000000)⟩, ⟨49, true, (190549/500000)⟩, ⟨14, true, (181317/500000)⟩, ⟨24, true, (6031/20000)⟩, ⟨68, true, (7981/62500)⟩, ⟨567, true, (107593/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142801/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 86, 77], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 33, [16, 83, 72], ⟨239, true, (21557/62500)⟩⟩, ⟨.polynomial 34, [11, 84, 63], ⟨259, true, (41877/125000)⟩⟩, ⟨.polynomial 35, [29, 86, 63], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [43, 78, 23], ⟨347, false, (8069/12500)⟩⟩, ⟨.polynomial 37, [29, 19, 69], ⟨347, true, (22121/62500)⟩⟩, ⟨.polynomial 38, [83, 20, 11], ⟨357, true, (348579/1000000)⟩⟩, ⟨.polynomial 39, [81, 21, 67], ⟨136, true, (166993/500000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (166993/500000)⟩, ⟨357, true, (348579/1000000)⟩, ⟨347, true, (22121/62500)⟩, ⟨347, false, (8069/12500)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (41877/125000)⟩, ⟨239, true, (21557/62500)⟩, ⟨235, true, (288863/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, true, (166993/500000)⟩, ⟨357, true, (348579/1000000)⟩, ⟨347, true, (22121/62500)⟩, ⟨347, false, (8069/12500)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (41877/125000)⟩, ⟨239, true, (21557/62500)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (328801/1000000)⟩, ⟨49, true, (190549/500000)⟩, ⟨14, true, (181317/500000)⟩, ⟨24, true, (6031/20000)⟩, ⟨68, true, (7981/62500)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142801/1000000)⟩, ⟨37, true, (38531/250000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30639/200000)⟩, ⟨367, true, (73993/500000)⟩, ⟨237, true, (2483/15625)⟩, ⟨26, true, (2311/20000)⟩, ⟨147, true, (5519/40000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (223731/1000000)⟩, ⟨29, true, (51633/500000)⟩, ⟨158, false, (5138891553/6300100000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (568502746333/1004000000000)⟩, ⟨358, false, (68181/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨23, false, (40166091/125500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2275863125003/5020000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5646889661/31500500000)⟩, ⟨35, true, (131819/200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 27, 28, 30, 32, 33, 35, 40, 41, 42, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 68, 70, 71, 74, 75, 76, 77, 78, 79, 81, 82, 85, 86, 87, 88, 89, 90, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 113, 115, 116, 118, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 29], ⟨123, true, (77/500)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (328801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [46, 70, 80, 22, 84, 36], ⟨126, false, (307037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [47, 71, 81, 23, 29, 36], ⟨269, false, (306307/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 72, 82, 24, 2, 3, 36], ⟨136, false, (558661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [49, 73, 83, 25, 15, 74], ⟨146, true, (2347/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [50, 74, 84, 26, 15, 73], ⟨469, true, (152833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [51, 75, 85, 27, 83, 12, 58], ⟨569, true, (30769/200000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (30769/200000)⟩, ⟨469, true, (152833/1000000)⟩, ⟨146, true, (2347/15625)⟩, ⟨136, false, (558661/1000000)⟩, ⟨269, false, (306307/500000)⟩, ⟨126, false, (307037/500000)⟩, ⟨13, true, (328801/1000000)⟩, ⟨123, true, (77/500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 32, 86, 33, 85, 9, 61], ⟨567, true, (3049/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [51, 68, 26, 34, 50, 48], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 31, 85, 26, 86, 61, 60], ⟨579, true, (63541/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 25, 86, 88, 22, 81, 80], ⟨247, true, (342357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 26, 87, 89, 32, 77, 16], ⟨267, true, (125531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 62, 25, 30, 96, 20, 84], ⟨236, true, (24307/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [51, 3, 86, 91, 92, 68, 7], ⟨467, true, (101431/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [5, 63, 88, 90, 24, 37, 8], ⟨479, true, (161507/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (161507/1000000)⟩, ⟨467, true, (101431/1000000)⟩, ⟨236, true, (24307/200000)⟩, ⟨267, true, (125531/1000000)⟩, ⟨247, true, (342357/1000000)⟩, ⟨579, true, (63541/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (3049/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 75, 81, 2, 97, 31, 93], ⟨67, true, (100549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [52, 73, 81, 36, 99, 15, 91], ⟨17, true, (122123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [51, 2, 82, 6, 87, 41], ⟨127, true, (55801/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 67, 6, 0, 89, 74, 73], ⟨457, true, (25481/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 68, 7, 1, 87, 42, 13], ⟨479, true, (52049/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 69, 8, 2, 26, 71, 13], ⟨579, true, (14071/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 16, 22, 46, 105, 33, 104], ⟨26, true, (172467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [55, 44, 81, 25, 53, 75, 50], ⟨578, false, (644531/1000000)⟩⟩]
def state7 : List Endpoint := [⟨578, false, (644531/1000000)⟩, ⟨26, true, (172467/1000000)⟩, ⟨579, true, (14071/100000)⟩, ⟨479, true, (52049/250000)⟩, ⟨457, true, (25481/200000)⟩, ⟨127, true, (55801/500000)⟩, ⟨17, true, (122123/1000000)⟩, ⟨67, true, (100549/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨578, false, (644531/1000000)⟩, ⟨26, true, (172467/1000000)⟩, ⟨579, true, (14071/100000)⟩, ⟨479, true, (52049/250000)⟩, ⟨457, true, (25481/200000)⟩, ⟨17, true, (122123/1000000)⟩, ⟨67, true, (100549/1000000)⟩, ⟨467, true, (101431/1000000)⟩, ⟨267, true, (125531/1000000)⟩, ⟨247, true, (342357/1000000)⟩, ⟨567, true, (3049/25000)⟩, ⟨146, true, (2347/15625)⟩, ⟨136, false, (558661/1000000)⟩, ⟨269, false, (306307/500000)⟩, ⟨126, false, (307037/500000)⟩, ⟨13, true, (328801/1000000)⟩, ⟨136, true, (166993/500000)⟩, ⟨347, false, (8069/12500)⟩, ⟨239, true, (21557/62500)⟩, ⟨235, true, (288863/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142801/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (30639/200000)⟩, ⟨367, true, (73993/500000)⟩, ⟨237, true, (2483/15625)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨23, false, (40166091/125500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2275863125003/5020000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5646889661/31500500000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 15, 18, 19, 20, 21, 22, 24, 27, 30, 31, 37, 38, 40, 41, 42, 43, 46, 47, 48, 52, 55, 56, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 98, 101, 102, 103, 104, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 7, 24, 28, 54, 49, 21], ⟨156, true, (54131/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 0, 17, 54, 69, 16], ⟨36, true, (286033/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 46, 26, 54, 58, 13], ⟨147, true, (70267/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 45, 48, 13, 22, 28, 66], ⟨236, true, (130771/1000000)⟩⟩, ⟨.polynomial 42, [11, 48], ⟨124, true, (701281/1000000)⟩⟩, ⟨.polynomial 43, [12, 25], ⟨249, true, (140843/200000)⟩⟩, ⟨.polynomial 44, [13, 50], ⟨134, true, (701281/1000000)⟩⟩, ⟨.polynomial 45, [17, 51], ⟨135, true, (72181/100000)⟩⟩]
def state8 : List Endpoint := [⟨135, true, (72181/100000)⟩, ⟨134, true, (701281/1000000)⟩, ⟨249, true, (140843/200000)⟩, ⟨124, true, (701281/1000000)⟩, ⟨236, true, (130771/1000000)⟩, ⟨147, true, (70267/500000)⟩, ⟨36, true, (286033/1000000)⟩, ⟨156, true, (54131/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [9, 74, 69], ⟨24, true, (358467/1000000)⟩⟩, ⟨.polynomial 46, [31, 14, 6], ⟨14, true, (98579/250000)⟩⟩, ⟨.polynomial 47, [15, 16, 54], ⟨16, true, (39459/125000)⟩⟩, ⟨.polynomial 48, [7, 70, 64], ⟨235, true, (316771/1000000)⟩⟩, ⟨.polynomial 49, [3, 72, 81, 74, 45], ⟨25, true, (215017/1000000)⟩⟩, ⟨.polynomial 5, [8, 71, 22, 40, 45], ⟨127, true, (899/8000)⟩⟩, ⟨.polynomial 50, [84, 6, 29, 2, 52], ⟨123, true, (97709/500000)⟩⟩, ⟨.polynomial 51, [3, 31, 0, 68, 45], ⟨236, true, (141439/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (141439/1000000)⟩, ⟨123, true, (97709/500000)⟩, ⟨127, true, (899/8000)⟩, ⟨25, true, (215017/1000000)⟩, ⟨235, true, (316771/1000000)⟩, ⟨16, true, (39459/125000)⟩, ⟨14, true, (98579/250000)⟩, ⟨24, true, (358467/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [73, 32, 9, 69, 46], ⟨346, true, (12147/100000)⟩⟩, ⟨.polynomial 8, [7, 78, 83, 12, 57], ⟨146, true, (155747/1000000)⟩⟩, ⟨.polynomial 9, [87, 44, 82, 13, 55], ⟨129, true, (100563/1000000)⟩⟩, ⟨.polynomial 11, [12, 65, 70, 68, 49], ⟨149, true, (56861/500000)⟩⟩, ⟨.polynomial 13, [12, 64, 72, 19, 32], ⟨157, true, (156203/1000000)⟩⟩, ⟨.polynomial 16, [71, 8, 79, 89, 39, 86, 56], ⟨237, true, (85887/500000)⟩⟩, ⟨.polynomial 17, [38, 87, 66, 90, 74, 45, 58], ⟨367, true, (161523/1000000)⟩⟩, ⟨.polynomial 52, [5, 81, 67, 17, 30, 4, 36], ⟨147, true, (147199/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (147199/1000000)⟩, ⟨367, true, (161523/1000000)⟩, ⟨237, true, (85887/500000)⟩, ⟨157, true, (156203/1000000)⟩, ⟨149, true, (56861/500000)⟩, ⟨129, true, (100563/1000000)⟩, ⟨146, true, (155747/1000000)⟩, ⟨346, true, (12147/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [14, 77, 13, 81, 90, 16, 62], ⟨146, true, (162907/1000000)⟩⟩, ⟨.polynomial 53, [16, 41, 86, 40, 91, 10, 56], ⟨26, true, (38443/200000)⟩⟩, ⟨.polynomial 54, [93, 42, 74, 41, 92, 18, 57], ⟨56, true, (89891/500000)⟩⟩, ⟨.polynomial 55, [94, 79, 31, 42, 92, 20, 57], ⟨47, true, (141223/1000000)⟩⟩, ⟨.polynomial 22, [19, 7, 23, 93, 97, 32, 65], ⟨257, true, (176711/1000000)⟩⟩, ⟨.polynomial 25, [9, 37, 10, 36, 23, 73, 62], ⟨679, true, (20529/200000)⟩⟩, ⟨.polynomial 56, [21, 73, 20, 88, 99, 33, 63], ⟨79, true, (25491/250000)⟩⟩, ⟨.polynomial 28, [5, 97, 92], ⟨24, true, (75643/200000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (75643/200000)⟩, ⟨79, true, (25491/250000)⟩, ⟨679, true, (20529/200000)⟩, ⟨257, true, (176711/1000000)⟩, ⟨47, true, (141223/1000000)⟩, ⟨56, true, (89891/500000)⟩, ⟨26, true, (38443/200000)⟩, ⟨146, true, (162907/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨24, true, (75643/200000)⟩, ⟨79, true, (25491/250000)⟩, ⟨679, true, (20529/200000)⟩, ⟨257, true, (176711/1000000)⟩, ⟨47, true, (141223/1000000)⟩, ⟨56, true, (89891/500000)⟩, ⟨26, true, (38443/200000)⟩, ⟨146, true, (162907/1000000)⟩, ⟨147, true, (147199/1000000)⟩, ⟨367, true, (161523/1000000)⟩, ⟨237, true, (85887/500000)⟩, ⟨157, true, (156203/1000000)⟩, ⟨149, true, (56861/500000)⟩, ⟨129, true, (100563/1000000)⟩, ⟨346, true, (12147/100000)⟩, ⟨236, true, (141439/1000000)⟩, ⟨123, true, (97709/500000)⟩, ⟨127, true, (899/8000)⟩, ⟨135, true, (72181/100000)⟩, ⟨134, true, (701281/1000000)⟩, ⟨249, true, (140843/200000)⟩, ⟨124, true, (701281/1000000)⟩, ⟨36, true, (286033/1000000)⟩, ⟨579, true, (14071/100000)⟩, ⟨479, true, (52049/250000)⟩, ⟨457, true, (25481/200000)⟩, ⟨17, true, (122123/1000000)⟩, ⟨467, true, (101431/1000000)⟩, ⟨267, true, (125531/1000000)⟩, ⟨567, true, (3049/25000)⟩, ⟨126, false, (307037/500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨23, false, (40166091/125500000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 24, 25, 26, 27, 30, 34, 35, 36, 37, 39, 40, 42, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 93, 94, 96, 97, 98, 100, 101, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [4, 1, 24], ⟨49, true, (451383/1000000)⟩⟩, ⟨.polynomial 31, [62, 27, 12], ⟨15, true, (185663/500000)⟩⟩, ⟨.polynomial 57, [63, 3, 25], ⟨59, true, (167837/500000)⟩⟩, ⟨.polynomial 32, [18, 60, 56], ⟨235, true, (327439/1000000)⟩⟩, ⟨.polynomial 33, [14, 60, 54], ⟨239, true, (178887/500000)⟩⟩, ⟨.polynomial 34, [8, 61, 28], ⟨259, true, (410421/1000000)⟩⟩, ⟨.polynomial 35, [23, 34, 51], ⟨126, true, (165453/500000)⟩⟩, ⟨.polynomial 37, [21, 16, 34], ⟨347, true, (48053/125000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (48053/125000)⟩, ⟨126, true, (165453/500000)⟩, ⟨259, true, (410421/1000000)⟩, ⟨239, true, (178887/500000)⟩, ⟨235, true, (327439/1000000)⟩, ⟨59, true, (167837/500000)⟩, ⟨15, true, (185663/500000)⟩, ⟨49, true, (451383/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [61, 17, 37], ⟨357, true, (376483/1000000)⟩⟩, ⟨.polynomial 39, [61, 18, 54], ⟨136, true, (347523/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨13, true, (185663/500000)⟩⟩, ⟨.polynomial 58, [30], ⟨145, false, (298719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [54, 70, 74, 18, 1, 28, 45], ⟨136, false, (68341/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 71, 75, 19, 12, 33], ⟨469, true, (41069/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 72, 76, 20, 11, 8, 61], ⟨569, true, (172621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 29, 77, 37, 13, 33, 64], ⟨156, true, (227979/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (227979/1000000)⟩, ⟨569, true, (172621/1000000)⟩, ⟨469, true, (41069/250000)⟩, ⟨136, false, (68341/125000)⟩, ⟨145, false, (298719/1000000)⟩, ⟨13, true, (185663/500000)⟩, ⟨136, true, (347523/1000000)⟩, ⟨357, true, (376483/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 30, 78, 38, 77, 7, 41], ⟨567, true, (17139/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 28, 43, 78, 17, 76, 38], ⟨247, true, (72397/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 29, 44, 79, 24, 75, 11], ⟨267, true, (30001/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 42, 20, 80, 81, 67, 5], ⟨467, true, (103043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [56, 70, 76, 30, 84, 9, 80], ⟨17, true, (1019/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [56, 28, 14, 79, 55, 34], ⟨269, false, (609917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [56, 46, 78, 4, 43, 35], ⟨127, true, (5797/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [53, 68, 4, 0, 82, 72, 71], ⟨457, true, (128621/1000000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (128621/1000000)⟩, ⟨127, true, (5797/50000)⟩, ⟨269, false, (609917/1000000)⟩, ⟨17, true, (1019/8000)⟩, ⟨467, true, (103043/1000000)⟩, ⟨267, true, (30001/200000)⟩, ⟨247, true, (72397/200000)⟩, ⟨567, true, (17139/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [54, 69, 5, 1, 18, 70, 9], ⟨579, true, (31221/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 32, 15, 39, 90, 25, 89], ⟨26, true, (41217/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [59, 34, 78, 18, 81, 58], ⟨357, false, (623191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 11, 17, 80, 90, 16], ⟨36, true, (12029/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [60, 12, 18, 81, 24, 44], ⟨236, true, (150561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [2, 12, 38, 82, 80, 75, 73], ⟨169, true, (66961/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 75, 39, 82, 48, 14], ⟨157, true, (161561/1000000)⟩⟩, ⟨.polynomial 42, [11, 76], ⟨124, true, (702893/1000000)⟩⟩]
def state15 : List Endpoint := [⟨124, true, (702893/1000000)⟩, ⟨157, true, (161561/1000000)⟩, ⟨169, true, (66961/500000)⟩, ⟨236, true, (150561/1000000)⟩, ⟨36, true, (12029/40000)⟩, ⟨357, false, (623191/1000000)⟩, ⟨26, true, (41217/200000)⟩, ⟨579, true, (31221/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨124, true, (702893/1000000)⟩, ⟨157, true, (161561/1000000)⟩, ⟨169, true, (66961/500000)⟩, ⟨236, true, (150561/1000000)⟩, ⟨36, true, (12029/40000)⟩, ⟨26, true, (41217/200000)⟩, ⟨579, true, (31221/200000)⟩, ⟨457, true, (128621/1000000)⟩, ⟨269, false, (609917/1000000)⟩, ⟨17, true, (1019/8000)⟩, ⟨467, true, (103043/1000000)⟩, ⟨267, true, (30001/200000)⟩, ⟨247, true, (72397/200000)⟩, ⟨567, true, (17139/125000)⟩, ⟨156, true, (227979/1000000)⟩, ⟨136, false, (68341/125000)⟩, ⟨145, false, (298719/1000000)⟩, ⟨13, true, (185663/500000)⟩, ⟨136, true, (347523/1000000)⟩, ⟨239, true, (178887/500000)⟩, ⟨679, true, (20529/200000)⟩, ⟨47, true, (141223/1000000)⟩, ⟨56, true, (89891/500000)⟩, ⟨146, true, (162907/1000000)⟩, ⟨147, true, (147199/1000000)⟩, ⟨149, true, (56861/500000)⟩, ⟨129, true, (100563/1000000)⟩, ⟨126, false, (307037/500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨23, false, (40166091/125500000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 27, 34, 36, 37, 39, 40, 44, 45, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [10, 20], ⟨249, true, (356269/500000)⟩⟩, ⟨.polynomial 44, [11, 42], ⟨134, true, (702893/1000000)⟩⟩, ⟨.polynomial 45, [15, 43], ⟨135, true, (368481/500000)⟩⟩, ⟨.polynomial 0, [8, 61, 57], ⟨24, true, (78417/200000)⟩⟩, ⟨.polynomial 46, [25, 13, 28], ⟨14, true, (415797/1000000)⟩⟩, ⟨.polynomial 59, [62, 14, 6], ⟨15, true, (23871/62500)⟩⟩, ⟨.polynomial 48, [9, 59, 55], ⟨235, true, (336561/1000000)⟩⟩, ⟨.polynomial 5, [7, 59, 19, 33, 38], ⟨127, true, (116111/1000000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (116111/1000000)⟩, ⟨235, true, (336561/1000000)⟩, ⟨15, true, (23871/62500)⟩, ⟨14, true, (415797/1000000)⟩, ⟨24, true, (78417/200000)⟩, ⟨135, true, (368481/500000)⟩, ⟨134, true, (702893/1000000)⟩, ⟨249, true, (356269/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [69, 5, 25, 1, 44], ⟨123, true, (110389/500000)⟩⟩, ⟨.polynomial 51, [2, 27, 0, 58, 38], ⟨236, true, (156869/1000000)⟩⟩, ⟨.polynomial 7, [61, 28, 8, 59, 39], ⟨346, true, (123549/1000000)⟩⟩, ⟨.polynomial 60, [7, 56, 6, 66, 43], ⟨45, true, (93801/500000)⟩⟩, ⟨.polynomial 9, [72, 37, 68, 12, 47], ⟨129, true, (50429/500000)⟩⟩, ⟨.polynomial 11, [11, 55, 60, 58, 42], ⟨149, true, (113893/1000000)⟩⟩, ⟨.polynomial 13, [11, 55, 62, 28, 29], ⟨157, true, (164139/1000000)⟩⟩, ⟨.polynomial 61, [66, 75, 12, 11, 31, 54, 45], ⟨25, true, (7303/31250)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (7303/31250)⟩, ⟨157, true, (164139/1000000)⟩, ⟨149, true, (113893/1000000)⟩, ⟨129, true, (50429/500000)⟩, ⟨45, true, (93801/500000)⟩, ⟨346, true, (123549/1000000)⟩, ⟨236, true, (156869/1000000)⟩, ⟨123, true, (110389/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [62, 0, 68, 75, 35, 73, 49], ⟨237, true, (88109/500000)⟩⟩, ⟨.polynomial 17, [35, 74, 58, 76, 65, 39, 51], ⟨367, true, (167177/1000000)⟩⟩, ⟨.polynomial 52, [41, 70, 59, 17, 28, 5, 26], ⟨147, true, (150527/1000000)⟩⟩, ⟨.polynomial 53, [15, 37, 73, 36, 77, 10, 49], ⟨26, true, (218283/1000000)⟩⟩, ⟨.polynomial 54, [8, 38, 64, 37, 78, 17, 50], ⟨56, true, (191977/1000000)⟩⟩, ⟨.polynomial 55, [9, 69, 28, 38, 78, 19, 50], ⟨47, true, (5959/40000)⟩⟩, ⟨.polynomial 62, [1, 70, 35, 39, 79, 40, 51], ⟨67, true, (11533/100000)⟩⟩, ⟨.polynomial 63, [20, 81, 17, 12, 40, 67, 59], ⟨146, true, (171431/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (171431/1000000)⟩, ⟨67, true, (11533/100000)⟩, ⟨47, true, (5959/40000)⟩, ⟨56, true, (191977/1000000)⟩, ⟨26, true, (218283/1000000)⟩, ⟨147, true, (150527/1000000)⟩, ⟨367, true, (167177/1000000)⟩, ⟨237, true, (88109/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [20, 9, 24, 81, 84, 31, 59], ⟨257, true, (94083/500000)⟩⟩, ⟨.polynomial 23, [37, 27, 77, 1, 24, 66, 52], ⟨479, true, (212819/1000000)⟩⟩, ⟨.polynomial 25, [12, 37, 13, 36, 25, 67, 58], ⟨679, true, (13369/125000)⟩⟩, ⟨.polynomial 56, [23, 67, 22, 79, 87, 1, 59], ⟨79, true, (108301/1000000)⟩⟩, ⟨.polynomial 28, [8, 86, 82], ⟨24, true, (404283/1000000)⟩⟩, ⟨.polynomial 31, [86, 38, 14], ⟨15, true, (192257/500000)⟩⟩, ⟨.polynomial 57, [87, 2, 36], ⟨59, true, (178703/500000)⟩⟩, ⟨.polynomial 64, [40, 8, 72], ⟨16, true, (67141/200000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (67141/200000)⟩, ⟨59, true, (178703/500000)⟩, ⟨15, true, (192257/500000)⟩, ⟨24, true, (404283/1000000)⟩, ⟨79, true, (108301/1000000)⟩, ⟨679, true, (13369/125000)⟩, ⟨479, true, (212819/1000000)⟩, ⟨257, true, (94083/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨16, true, (67141/200000)⟩, ⟨59, true, (178703/500000)⟩, ⟨15, true, (192257/500000)⟩, ⟨24, true, (404283/1000000)⟩, ⟨679, true, (13369/125000)⟩, ⟨479, true, (212819/1000000)⟩, ⟨257, true, (94083/500000)⟩, ⟨146, true, (171431/1000000)⟩, ⟨47, true, (5959/40000)⟩, ⟨56, true, (191977/1000000)⟩, ⟨26, true, (218283/1000000)⟩, ⟨147, true, (150527/1000000)⟩, ⟨367, true, (167177/1000000)⟩, ⟨237, true, (88109/500000)⟩, ⟨157, true, (164139/1000000)⟩, ⟨149, true, (113893/1000000)⟩, ⟨129, true, (50429/500000)⟩, ⟨346, true, (123549/1000000)⟩, ⟨236, true, (156869/1000000)⟩, ⟨123, true, (110389/500000)⟩, ⟨127, true, (116111/1000000)⟩, ⟨135, true, (368481/500000)⟩, ⟨124, true, (702893/1000000)⟩, ⟨36, true, (12029/40000)⟩, ⟨579, true, (31221/200000)⟩, ⟨457, true, (128621/1000000)⟩, ⟨17, true, (1019/8000)⟩, ⟨267, true, (30001/200000)⟩, ⟨567, true, (17139/125000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 29, 32, 36, 38, 39, 41, 43, 45, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [18, 53, 49], ⟨235, true, (342869/1000000)⟩⟩, ⟨.polynomial 33, [14, 53, 47], ⟨239, true, (181109/500000)⟩⟩, ⟨.polynomial 65, [35, 56, 9], ⟨126, false, (19127/31250)⟩⟩, ⟨.polynomial 34, [9, 55, 27], ⟨259, true, (437271/1000000)⟩⟩, ⟨.polynomial 35, [24, 31, 45], ⟨126, true, (89779/250000)⟩⟩, ⟨.polynomial 66, [35, 53, 19], ⟨357, false, (154839/250000)⟩⟩, ⟨.polynomial 38, [55, 18, 34], ⟨357, true, (397289/1000000)⟩⟩, ⟨.polynomial 39, [55, 19, 48], ⟨136, true, (353177/1000000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (353177/1000000)⟩, ⟨357, true, (397289/1000000)⟩, ⟨357, false, (154839/250000)⟩, ⟨126, true, (89779/250000)⟩, ⟨259, true, (437271/1000000)⟩, ⟨126, false, (19127/31250)⟩, ⟨239, true, (181109/500000)⟩, ⟨235, true, (342869/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [10], ⟨13, true, (192257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 63, 67, 19, 0, 28, 40], ⟨136, false, (8457/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [49, 64, 68, 20, 11, 6, 53], ⟨569, true, (179527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 28, 69, 34, 13, 32, 56], ⟨156, true, (232309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 29, 70, 35, 69, 5, 37], ⟨567, true, (140531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 27, 39, 70, 16, 68, 35], ⟨247, true, (369889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 28, 40, 71, 24, 67, 9], ⟨267, true, (20207/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 29, 41, 72, 73, 59, 22], ⟨467, true, (104051/1000000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (104051/1000000)⟩, ⟨267, true, (20207/125000)⟩, ⟨247, true, (369889/1000000)⟩, ⟨567, true, (140531/1000000)⟩, ⟨156, true, (232309/1000000)⟩, ⟨569, true, (179527/1000000)⟩, ⟨136, false, (8457/15625)⟩, ⟨13, true, (192257/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [49, 23, 11, 70, 48, 32], ⟨269, false, (300681/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [49, 22, 69, 3, 39, 33], ⟨127, true, (117143/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 59, 3, 0, 73, 63, 62], ⟨457, true, (64659/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 60, 4, 1, 15, 61, 8], ⟨579, true, (16187/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 24, 72, 5, 80, 20, 76], ⟨17, true, (65267/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 28, 13, 38, 82, 24, 81], ⟨26, true, (218429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 10, 14, 71, 81, 13], ⟨36, true, (38297/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [53, 11, 15, 72, 22, 42], ⟨236, true, (80791/500000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (80791/500000)⟩, ⟨36, true, (38297/125000)⟩, ⟨26, true, (218429/1000000)⟩, ⟨17, true, (65267/500000)⟩, ⟨579, true, (16187/100000)⟩, ⟨457, true, (64659/500000)⟩, ⟨127, true, (117143/1000000)⟩, ⟨269, false, (300681/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [18, 11, 36, 73, 71, 66, 64], ⟨169, true, (135203/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 66, 37, 73, 46, 13], ⟨157, true, (33309/200000)⟩⟩, ⟨.polynomial 42, [10, 67], ⟨124, true, (703901/1000000)⟩⟩, ⟨.polynomial 43, [11, 31], ⟨249, true, (717853/1000000)⟩⟩, ⟨.polynomial 44, [12, 69], ⟨134, true, (703901/1000000)⟩⟩, ⟨.polynomial 45, [16, 70], ⟨135, true, (740381/1000000)⟩⟩, ⟨.polynomial 0, [8, 88, 84], ⟨24, true, (404429/1000000)⟩⟩, ⟨.polynomial 46, [39, 10, 42], ⟨14, true, (107509/250000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (107509/250000)⟩, ⟨24, true, (404429/1000000)⟩, ⟨135, true, (740381/1000000)⟩, ⟨134, true, (703901/1000000)⟩, ⟨249, true, (717853/1000000)⟩, ⟨124, true, (703901/1000000)⟩, ⟨157, true, (33309/200000)⟩, ⟨169, true, (135203/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [89, 11, 6], ⟨15, true, (390079/1000000)⟩⟩, ⟨.polynomial 48, [9, 86, 82], ⟨235, true, (173791/500000)⟩⟩, ⟨.polynomial 67, [40, 16, 8], ⟨125, true, (235927/500000)⟩⟩, ⟨.polynomial 49, [4, 0, 95, 90, 68], ⟨25, true, (61831/250000)⟩⟩, ⟨.polynomial 5, [9, 88, 22, 52, 68], ⟨127, true, (469/4000)⟩⟩, ⟨.polynomial 50, [98, 7, 28, 3, 74], ⟨123, true, (722/3125)⟩⟩, ⟨.polynomial 51, [4, 30, 0, 87, 68], ⟨236, true, (16457/100000)⟩⟩, ⟨.polynomial 7, [90, 31, 10, 88, 69], ⟨346, true, (31113/250000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (31113/250000)⟩, ⟨236, true, (16457/100000)⟩, ⟨123, true, (722/3125)⟩, ⟨127, true, (469/4000)⟩, ⟨25, true, (61831/250000)⟩, ⟨125, true, (235927/500000)⟩, ⟨235, true, (173791/500000)⟩, ⟨15, true, (390079/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨346, true, (31113/250000)⟩, ⟨236, true, (16457/100000)⟩, ⟨123, true, (722/3125)⟩, ⟨127, true, (469/4000)⟩, ⟨25, true, (61831/250000)⟩, ⟨15, true, (390079/1000000)⟩, ⟨14, true, (107509/250000)⟩, ⟨24, true, (404429/1000000)⟩, ⟨135, true, (740381/1000000)⟩, ⟨134, true, (703901/1000000)⟩, ⟨249, true, (717853/1000000)⟩, ⟨124, true, (703901/1000000)⟩, ⟨169, true, (135203/1000000)⟩, ⟨36, true, (38297/125000)⟩, ⟨17, true, (65267/500000)⟩, ⟨579, true, (16187/100000)⟩, ⟨457, true, (64659/500000)⟩, ⟨269, false, (300681/500000)⟩, ⟨467, true, (104051/1000000)⟩, ⟨267, true, (20207/125000)⟩, ⟨247, true, (369889/1000000)⟩, ⟨567, true, (140531/1000000)⟩, ⟨156, true, (232309/1000000)⟩, ⟨136, false, (8457/15625)⟩, ⟨13, true, (192257/500000)⟩, ⟨136, true, (353177/1000000)⟩, ⟨126, false, (19127/31250)⟩, ⟨239, true, (181109/500000)⟩, ⟨146, true, (171431/1000000)⟩, ⟨56, true, (191977/1000000)⟩, ⟨149, true, (113893/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 37, 38, 47, 49, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [7, 47, 6, 57, 35], ⟨45, true, (96937/500000)⟩⟩, ⟨.polynomial 9, [63, 31, 59, 12, 39], ⟨129, true, (25251/250000)⟩⟩, ⟨.polynomial 11, [11, 46, 51, 49, 34], ⟨149, true, (57/500)⟩⟩, ⟨.polynomial 13, [11, 46, 53, 25, 26], ⟨157, true, (41783/250000)⟩⟩, ⟨.polynomial 16, [52, 8, 58, 65, 31, 63, 40], ⟨237, true, (35753/200000)⟩⟩, ⟨.polynomial 17, [30, 64, 48, 66, 55, 34, 42], ⟨367, true, (42423/250000)⟩⟩, ⟨.polynomial 52, [34, 60, 49, 16, 24, 4, 23], ⟨147, true, (155003/1000000)⟩⟩, ⟨.polynomial 53, [14, 32, 63, 31, 67, 9, 40], ⟨26, true, (114137/500000)⟩⟩]
def state25 : List Endpoint := [⟨26, true, (114137/500000)⟩, ⟨147, true, (155003/1000000)⟩, ⟨367, true, (42423/250000)⟩, ⟨237, true, (35753/200000)⟩, ⟨157, true, (41783/250000)⟩, ⟨149, true, (57/500)⟩, ⟨129, true, (25251/250000)⟩, ⟨45, true, (96937/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [7, 33, 54, 32, 68, 16, 41], ⟨56, true, (49369/250000)⟩⟩, ⟨.polynomial 55, [8, 59, 25, 33, 68, 18, 41], ⟨47, true, (151989/1000000)⟩⟩, ⟨.polynomial 62, [1, 60, 31, 34, 69, 35, 42], ⟨67, true, (120077/1000000)⟩⟩, ⟨.polynomial 63, [19, 71, 16, 11, 35, 57, 50], ⟨146, true, (174743/1000000)⟩⟩, ⟨.polynomial 22, [19, 8, 23, 71, 74, 28, 50], ⟨257, true, (7707/40000)⟩⟩, ⟨.polynomial 23, [33, 25, 67, 1, 23, 56, 39], ⟨479, true, (54333/250000)⟩⟩, ⟨.polynomial 25, [11, 33, 12, 32, 24, 57, 49], ⟨679, true, (109183/1000000)⟩⟩, ⟨.polynomial 56, [22, 57, 21, 69, 77, 1, 50], ⟨79, true, (279/2500)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (279/2500)⟩, ⟨679, true, (109183/1000000)⟩, ⟨479, true, (54333/250000)⟩, ⟨257, true, (7707/40000)⟩, ⟨146, true, (174743/1000000)⟩, ⟨67, true, (120077/1000000)⟩, ⟨47, true, (151989/1000000)⟩, ⟨56, true, (49369/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [8, 76, 72], ⟨24, true, (207137/500000)⟩⟩, ⟨.polynomial 31, [76, 31, 13], ⟨15, true, (195333/500000)⟩⟩, ⟨.polynomial 57, [77, 2, 33], ⟨59, true, (36647/100000)⟩⟩, ⟨.polynomial 64, [33, 8, 62], ⟨16, true, (343611/1000000)⟩⟩, ⟨.polynomial 32, [21, 75, 71], ⟨235, true, (35057/100000)⟩⟩, ⟨.polynomial 33, [16, 75, 69], ⟨239, true, (72953/200000)⟩⟩, ⟨.polynomial 65, [57, 78, 10], ⟨126, false, (38047/62500)⟩⟩, ⟨.polynomial 34, [10, 77, 38], ⟨259, true, (89509/200000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (89509/200000)⟩, ⟨126, false, (38047/62500)⟩, ⟨239, true, (72953/200000)⟩, ⟨235, true, (35057/100000)⟩, ⟨16, true, (343611/1000000)⟩, ⟨59, true, (36647/100000)⟩, ⟨15, true, (195333/500000)⟩, ⟨24, true, (207137/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [27, 43, 67], ⟨126, true, (185953/500000)⟩⟩, ⟨.polynomial 36, [58, 75, 18], ⟨347, false, (157123/250000)⟩⟩, ⟨.polynomial 37, [26, 20, 44], ⟨347, true, (79639/200000)⟩⟩, ⟨.polynomial 38, [78, 21, 48], ⟨357, true, (403223/1000000)⟩⟩, ⟨.polynomial 39, [78, 22, 71], ⟨136, true, (88923/250000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (195333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 86, 90, 22, 0, 32, 63], ⟨136, false, (269457/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [72, 87, 91, 23, 12, 7, 76], ⟨569, true, (45569/250000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (45569/250000)⟩, ⟨136, false, (269457/500000)⟩, ⟨13, true, (195333/500000)⟩, ⟨136, true, (88923/250000)⟩, ⟨357, true, (403223/1000000)⟩, ⟨347, true, (79639/200000)⟩, ⟨347, false, (157123/250000)⟩, ⟨126, true, (185953/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 32, 92, 45, 91, 4, 48], ⟨567, true, (141709/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 29, 47, 92, 25, 88, 8], ⟨267, true, (166557/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 30, 48, 93, 94, 80, 22], ⟨467, true, (52259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 50, 19, 94, 18, 92, 45], ⟨247, true, (5844/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [71, 24, 11, 92, 70, 34], ⟨269, false, (119607/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [71, 23, 91, 1, 48, 35], ⟨127, true, (117787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [72, 24, 92, 2, 72], ⟨479, false, (409479/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 82, 5, 1, 96, 86, 85], ⟨457, true, (64881/500000)⟩⟩]
def state29 : List Endpoint := [⟨457, true, (64881/500000)⟩, ⟨479, false, (409479/1000000)⟩, ⟨127, true, (117787/1000000)⟩, ⟨269, false, (119607/200000)⟩, ⟨247, true, (5844/15625)⟩, ⟨467, true, (52259/500000)⟩, ⟨267, true, (166557/1000000)⟩, ⟨567, true, (141709/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨457, true, (64881/500000)⟩, ⟨479, false, (409479/1000000)⟩, ⟨127, true, (117787/1000000)⟩, ⟨269, false, (119607/200000)⟩, ⟨247, true, (5844/15625)⟩, ⟨467, true, (52259/500000)⟩, ⟨267, true, (166557/1000000)⟩, ⟨567, true, (141709/1000000)⟩, ⟨569, true, (45569/250000)⟩, ⟨136, false, (269457/500000)⟩, ⟨13, true, (195333/500000)⟩, ⟨136, true, (88923/250000)⟩, ⟨347, true, (79639/200000)⟩, ⟨347, false, (157123/250000)⟩, ⟨259, true, (89509/200000)⟩, ⟨126, false, (38047/62500)⟩, ⟨239, true, (72953/200000)⟩, ⟨235, true, (35057/100000)⟩, ⟨16, true, (343611/1000000)⟩, ⟨24, true, (207137/500000)⟩, ⟨679, true, (109183/1000000)⟩, ⟨257, true, (7707/40000)⟩, ⟨146, true, (174743/1000000)⟩, ⟨47, true, (151989/1000000)⟩, ⟨56, true, (49369/250000)⟩, ⟨147, true, (155003/1000000)⟩, ⟨367, true, (42423/250000)⟩, ⟨157, true, (41783/250000)⟩, ⟨149, true, (57/500)⟩, ⟨346, true, (31113/250000)⟩, ⟨123, true, (722/3125)⟩, ⟨135, true, (740381/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 23, 25, 27, 28, 30, 31, 33, 34, 36, 37, 40, 42, 48, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 44, 6, 2, 14, 45, 8], ⟨579, true, (82219/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 21, 56, 7, 64, 19, 60], ⟨17, true, (32993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [36, 27, 53, 14, 56, 35], ⟨357, false, (615387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 8, 29, 32, 34, 51, 30], ⟨156, true, (23473/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 0, 15, 56, 66, 14], ⟨36, true, (7723/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [38, 1, 16, 57, 22, 35], ⟨236, true, (166779/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 13, 32, 58, 56, 51, 49], ⟨169, true, (135831/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 51, 33, 58, 38, 3], ⟨157, true, (84137/500000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (84137/500000)⟩, ⟨169, true, (135831/1000000)⟩, ⟨236, true, (166779/1000000)⟩, ⟨36, true, (7723/25000)⟩, ⟨156, true, (23473/100000)⟩, ⟨357, false, (615387/1000000)⟩, ⟨17, true, (32993/250000)⟩, ⟨579, true, (82219/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [13, 52], ⟨124, true, (44023/62500)⟩⟩, ⟨.polynomial 43, [14, 29], ⟨249, true, (720551/1000000)⟩⟩, ⟨.polynomial 44, [15, 54], ⟨134, true, (44023/62500)⟩⟩, ⟨.polynomial 45, [18, 55], ⟨135, true, (741559/1000000)⟩⟩, ⟨.polynomial 46, [35, 10, 37], ⟨14, true, (109741/250000)⟩⟩, ⟨.polynomial 59, [73, 11, 5], ⟨15, true, (196623/500000)⟩⟩, ⟨.polynomial 48, [8, 70, 66], ⟨235, true, (352779/1000000)⟩⟩, ⟨.polynomial 67, [36, 17, 7], ⟨125, true, (29921/62500)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (29921/62500)⟩, ⟨235, true, (352779/1000000)⟩, ⟨15, true, (196623/500000)⟩, ⟨14, true, (109741/250000)⟩, ⟨135, true, (741559/1000000)⟩, ⟨134, true, (44023/62500)⟩, ⟨249, true, (720551/1000000)⟩, ⟨124, true, (44023/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [35, 0, 79, 74, 52], ⟨25, true, (255877/1000000)⟩⟩, ⟨.polynomial 50, [81, 5, 27, 2, 57], ⟨123, true, (235921/1000000)⟩⟩, ⟨.polynomial 51, [3, 29, 0, 70, 51], ⟨236, true, (84097/500000)⟩⟩, ⟨.polynomial 7, [73, 30, 8, 71, 52], ⟨346, true, (15607/125000)⟩⟩, ⟨.polynomial 60, [39, 68, 7, 78, 56], ⟨45, true, (198103/1000000)⟩⟩, ⟨.polynomial 9, [84, 49, 80, 12, 60], ⟨129, true, (50537/500000)⟩⟩, ⟨.polynomial 11, [11, 67, 72, 70, 55], ⟨149, true, (2281/20000)⟩⟩, ⟨.polynomial 13, [11, 67, 74, 19, 32], ⟨157, true, (168477/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (168477/1000000)⟩, ⟨149, true, (2281/20000)⟩, ⟨129, true, (50537/500000)⟩, ⟨45, true, (198103/1000000)⟩, ⟨346, true, (15607/125000)⟩, ⟨236, true, (84097/500000)⟩, ⟨123, true, (235921/1000000)⟩, ⟨25, true, (255877/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [28, 67, 79, 49, 25], ⟨127, true, (120149/1000000)⟩⟩, ⟨.polynomial 16, [74, 8, 80, 87, 41, 85, 62], ⟨237, true, (180329/1000000)⟩⟩, ⟨.polynomial 17, [37, 86, 70, 88, 77, 50, 64], ⟨367, true, (170821/1000000)⟩⟩, ⟨.polynomial 52, [49, 82, 71, 17, 32, 5, 30], ⟨147, true, (156891/1000000)⟩⟩, ⟨.polynomial 53, [47, 39, 85, 38, 89, 10, 62], ⟨26, true, (234601/1000000)⟩⟩, ⟨.polynomial 54, [8, 40, 76, 39, 90, 17, 63], ⟨56, true, (100263/500000)⟩⟩, ⟨.polynomial 55, [9, 81, 30, 40, 90, 19, 63], ⟨47, true, (153593/1000000)⟩⟩, ⟨.polynomial 62, [1, 82, 38, 41, 91, 42, 64], ⟨67, true, (61089/500000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (61089/500000)⟩, ⟨47, true, (153593/1000000)⟩, ⟨56, true, (100263/500000)⟩, ⟨26, true, (234601/1000000)⟩, ⟨147, true, (156891/1000000)⟩, ⟨367, true, (170821/1000000)⟩, ⟨237, true, (180329/1000000)⟩, ⟨127, true, (120149/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨67, true, (61089/500000)⟩, ⟨47, true, (153593/1000000)⟩, ⟨56, true, (100263/500000)⟩, ⟨26, true, (234601/1000000)⟩, ⟨147, true, (156891/1000000)⟩, ⟨367, true, (170821/1000000)⟩, ⟨237, true, (180329/1000000)⟩, ⟨127, true, (120149/1000000)⟩, ⟨157, true, (168477/1000000)⟩, ⟨149, true, (2281/20000)⟩, ⟨129, true, (50537/500000)⟩, ⟨346, true, (15607/125000)⟩, ⟨236, true, (84097/500000)⟩, ⟨123, true, (235921/1000000)⟩, ⟨15, true, (196623/500000)⟩, ⟨14, true, (109741/250000)⟩, ⟨135, true, (741559/1000000)⟩, ⟨249, true, (720551/1000000)⟩, ⟨124, true, (44023/62500)⟩, ⟨169, true, (135831/1000000)⟩, ⟨36, true, (7723/25000)⟩, ⟨17, true, (32993/250000)⟩, ⟨579, true, (82219/500000)⟩, ⟨457, true, (64881/500000)⟩, ⟨247, true, (5844/15625)⟩, ⟨467, true, (52259/500000)⟩, ⟨267, true, (166557/1000000)⟩, ⟨567, true, (141709/1000000)⟩, ⟨13, true, (195333/500000)⟩, ⟨126, false, (38047/62500)⟩, ⟨24, true, (207137/500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 22, 23, 25, 27, 30, 31, 32, 36, 37, 38, 39, 42, 47, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 63, [16, 60, 14, 11, 28, 46, 39], ⟨146, true, (176151/1000000)⟩⟩, ⟨.polynomial 22, [31, 9, 19, 60, 63, 24, 39], ⟨257, true, (195713/1000000)⟩⟩, ⟨.polynomial 23, [26, 21, 56, 1, 19, 45, 31], ⟨479, true, (55111/250000)⟩⟩, ⟨.polynomial 25, [12, 29, 13, 28, 20, 46, 38], ⟨679, true, (55089/500000)⟩⟩, ⟨.polynomial 56, [34, 46, 19, 58, 66, 1, 39], ⟨79, true, (56961/500000)⟩⟩, ⟨.polynomial 28, [8, 65, 61], ⟨24, true, (420601/1000000)⟩⟩, ⟨.polynomial 31, [65, 27, 14], ⟨15, true, (393449/1000000)⟩⟩, ⟨.polynomial 57, [66, 2, 29], ⟨59, true, (2321/6250)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (2321/6250)⟩, ⟨15, true, (393449/1000000)⟩, ⟨24, true, (420601/1000000)⟩, ⟨79, true, (56961/500000)⟩, ⟨679, true, (55089/500000)⟩, ⟨479, true, (55111/250000)⟩, ⟨257, true, (195713/1000000)⟩, ⟨146, true, (176151/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [29, 8, 51], ⟨16, true, (6943/20000)⟩⟩, ⟨.polynomial 32, [21, 64, 60], ⟨235, true, (177097/500000)⟩⟩, ⟨.polynomial 33, [16, 64, 58], ⟨239, true, (366329/1000000)⟩⟩, ⟨.polynomial 65, [46, 67, 10], ⟨126, false, (37959/62500)⟩⟩, ⟨.polynomial 34, [10, 66, 34], ⟨259, true, (453151/1000000)⟩⟩, ⟨.polynomial 35, [20, 39, 56], ⟨126, true, (189853/500000)⟩⟩, ⟨.polynomial 36, [47, 64, 18], ⟨347, false, (156651/250000)⟩⟩, ⟨.polynomial 37, [26, 20, 40], ⟨347, true, (80039/200000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (80039/200000)⟩, ⟨347, false, (156651/250000)⟩, ⟨126, true, (189853/500000)⟩, ⟨259, true, (453151/1000000)⟩, ⟨126, false, (37959/62500)⟩, ⟨239, true, (366329/1000000)⟩, ⟨235, true, (177097/500000)⟩, ⟨16, true, (6943/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [67, 21, 43], ⟨357, true, (40553/100000)⟩⟩, ⟨.polynomial 39, [67, 22, 60], ⟨136, true, (356821/1000000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (393449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [60, 75, 79, 22, 0, 32, 52], ⟨136, false, (21513/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 76, 80, 23, 12, 7, 65], ⟨569, true, (183769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [61, 32, 81, 41, 80, 4, 44], ⟨567, true, (569/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 30, 43, 81, 25, 77, 8], ⟨267, true, (84773/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 31, 44, 82, 83, 69, 22], ⟨467, true, (26179/250000)⟩⟩]
def state36 : List Endpoint := [⟨467, true, (26179/250000)⟩, ⟨267, true, (84773/500000)⟩, ⟨567, true, (569/4000)⟩, ⟨569, true, (183769/1000000)⟩, ⟨136, false, (21513/40000)⟩, ⟨13, true, (393449/1000000)⟩, ⟨136, true, (356821/1000000)⟩, ⟨357, true, (40553/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 46, 19, 83, 18, 81, 41], ⟨247, true, (376499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 24, 11, 81, 59, 35], ⟨269, false, (596619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [60, 23, 80, 1, 60], ⟨479, false, (101749/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 70, 4, 34, 84, 74, 73], ⟨457, true, (129997/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 71, 5, 35, 15, 72, 7], ⟨579, true, (20763/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 25, 83, 6, 91, 20, 87], ⟨17, true, (16577/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [63, 34, 80, 14, 83, 62], ⟨357, false, (613499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 36, 42, 47, 78, 39], ⟨156, true, (235753/1000000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (235753/1000000)⟩, ⟨357, false, (613499/1000000)⟩, ⟨17, true, (16577/125000)⟩, ⟨579, true, (20763/125000)⟩, ⟨457, true, (129997/1000000)⟩, ⟨479, false, (101749/250000)⟩, ⟨269, false, (596619/1000000)⟩, ⟨247, true, (376499/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨156, true, (235753/1000000)⟩, ⟨357, false, (613499/1000000)⟩, ⟨17, true, (16577/125000)⟩, ⟨579, true, (20763/125000)⟩, ⟨457, true, (129997/1000000)⟩, ⟨479, false, (101749/250000)⟩, ⟨269, false, (596619/1000000)⟩, ⟨247, true, (376499/1000000)⟩, ⟨467, true, (26179/250000)⟩, ⟨267, true, (84773/500000)⟩, ⟨567, true, (569/4000)⟩, ⟨136, false, (21513/40000)⟩, ⟨13, true, (393449/1000000)⟩, ⟨136, true, (356821/1000000)⟩, ⟨126, false, (37959/62500)⟩, ⟨239, true, (366329/1000000)⟩, ⟨235, true, (177097/500000)⟩, ⟨24, true, (420601/1000000)⟩, ⟨679, true, (55089/500000)⟩, ⟨257, true, (195713/1000000)⟩, ⟨146, true, (176151/1000000)⟩, ⟨47, true, (153593/1000000)⟩, ⟨56, true, (100263/500000)⟩, ⟨147, true, (156891/1000000)⟩, ⟨367, true, (170821/1000000)⟩, ⟨127, true, (120149/1000000)⟩, ⟨149, true, (2281/20000)⟩, ⟨123, true, (235921/1000000)⟩, ⟨135, true, (741559/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 21, 22, 26, 28, 30, 31, 33, 34, 36, 37, 39, 41, 45, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [30, 0, 13, 49, 59, 12], ⟨36, true, (19379/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [31, 1, 14, 50, 17, 28], ⟨236, true, (21153/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 26, 51, 49, 44, 42], ⟨169, true, (136127/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 44, 27, 51, 31, 3], ⟨157, true, (33799/200000)⟩⟩, ⟨.polynomial 42, [12, 45], ⟨124, true, (352283/500000)⟩⟩, ⟨.polynomial 43, [13, 23], ⟨249, true, (45109/62500)⟩⟩, ⟨.polynomial 44, [14, 47], ⟨134, true, (352283/500000)⟩⟩, ⟨.polynomial 45, [17, 48], ⟨135, true, (7421/10000)⟩⟩]
def state38 : List Endpoint := [⟨135, true, (7421/10000)⟩, ⟨134, true, (352283/500000)⟩, ⟨249, true, (45109/62500)⟩, ⟨124, true, (352283/500000)⟩, ⟨157, true, (33799/200000)⟩, ⟨169, true, (136127/1000000)⟩, ⟨236, true, (21153/125000)⟩, ⟨36, true, (19379/62500)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [29, 10, 31], ⟨14, true, (4431/10000)⟩⟩, ⟨.polynomial 59, [66, 11, 5], ⟨15, true, (394611/1000000)⟩⟩, ⟨.polynomial 48, [8, 63, 59], ⟨235, true, (44403/125000)⟩⟩, ⟨.polynomial 67, [30, 36, 7], ⟨125, true, (484857/1000000)⟩⟩, ⟨.polynomial 49, [29, 0, 72, 67, 45], ⟨25, true, (26227/100000)⟩⟩, ⟨.polynomial 50, [74, 5, 25, 2, 50], ⟨123, true, (59549/250000)⟩⟩, ⟨.polynomial 51, [3, 27, 0, 63, 44], ⟨236, true, (33977/200000)⟩⟩, ⟨.polynomial 7, [66, 28, 8, 64, 45], ⟨346, true, (31259/250000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (31259/250000)⟩, ⟨236, true, (33977/200000)⟩, ⟨123, true, (59549/250000)⟩, ⟨25, true, (26227/100000)⟩, ⟨125, true, (484857/1000000)⟩, ⟨235, true, (44403/125000)⟩, ⟨15, true, (394611/1000000)⟩, ⟨14, true, (4431/10000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 60, [33, 61, 7, 71, 49], ⟨45, true, (200311/1000000)⟩⟩, ⟨.polynomial 9, [77, 43, 73, 12, 53], ⟨129, true, (20221/200000)⟩⟩, ⟨.polynomial 11, [11, 60, 65, 63, 48], ⟨149, true, (114071/1000000)⟩⟩, ⟨.polynomial 13, [11, 60, 67, 19, 30], ⟨157, true, (169089/1000000)⟩⟩, ⟨.polynomial 68, [27, 60, 72, 43, 25], ⟨127, true, (121881/1000000)⟩⟩, ⟨.polynomial 16, [67, 8, 73, 80, 36, 78, 55], ⟨237, true, (3629/20000)⟩⟩, ⟨.polynomial 17, [35, 79, 63, 81, 70, 44, 57], ⟨367, true, (17141/100000)⟩⟩, ⟨.polynomial 52, [43, 75, 64, 17, 31, 5, 29], ⟨147, true, (157707/1000000)⟩⟩]
def state40 : List Endpoint := [⟨147, true, (157707/1000000)⟩, ⟨367, true, (17141/100000)⟩, ⟨237, true, (3629/20000)⟩, ⟨127, true, (121881/1000000)⟩, ⟨157, true, (169089/1000000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨129, true, (20221/200000)⟩, ⟨45, true, (200311/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [41, 37, 78, 36, 82, 10, 55], ⟨26, true, (238247/1000000)⟩⟩, ⟨.polynomial 54, [8, 38, 69, 37, 83, 17, 56], ⟨56, true, (202033/1000000)⟩⟩, ⟨.polynomial 55, [9, 74, 30, 38, 83, 19, 56], ⟨47, true, (30873/200000)⟩⟩, ⟨.polynomial 62, [1, 75, 37, 39, 84, 40, 57], ⟨67, true, (123151/1000000)⟩⟩, ⟨.polynomial 63, [20, 86, 18, 12, 40, 72, 65], ⟨146, true, (8839/50000)⟩⟩, ⟨.polynomial 22, [46, 9, 24, 86, 89, 33, 65], ⟨257, true, (49381/250000)⟩⟩, ⟨.polynomial 23, [37, 27, 82, 1, 24, 71, 44], ⟨479, true, (221973/1000000)⟩⟩, ⟨.polynomial 25, [12, 40, 13, 39, 25, 72, 64], ⟨679, true, (27681/250000)⟩⟩]
def state41 : List Endpoint := [⟨679, true, (27681/250000)⟩, ⟨479, true, (221973/1000000)⟩, ⟨257, true, (49381/250000)⟩, ⟨146, true, (8839/50000)⟩, ⟨67, true, (123151/1000000)⟩, ⟨47, true, (30873/200000)⟩, ⟨56, true, (202033/1000000)⟩, ⟨26, true, (238247/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨679, true, (27681/250000)⟩, ⟨479, true, (221973/1000000)⟩, ⟨257, true, (49381/250000)⟩, ⟨146, true, (8839/50000)⟩, ⟨67, true, (123151/1000000)⟩, ⟨47, true, (30873/200000)⟩, ⟨56, true, (202033/1000000)⟩, ⟨26, true, (238247/1000000)⟩, ⟨147, true, (157707/1000000)⟩, ⟨367, true, (17141/100000)⟩, ⟨237, true, (3629/20000)⟩, ⟨127, true, (121881/1000000)⟩, ⟨157, true, (169089/1000000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨129, true, (20221/200000)⟩, ⟨346, true, (31259/250000)⟩, ⟨236, true, (33977/200000)⟩, ⟨123, true, (59549/250000)⟩, ⟨14, true, (4431/10000)⟩, ⟨135, true, (7421/10000)⟩, ⟨249, true, (45109/62500)⟩, ⟨36, true, (19379/62500)⟩, ⟨17, true, (16577/125000)⟩, ⟨579, true, (20763/125000)⟩, ⟨457, true, (129997/1000000)⟩, ⟨467, true, (26179/250000)⟩, ⟨267, true, (84773/500000)⟩, ⟨567, true, (569/4000)⟩, ⟨24, true, (420601/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24, 26, 31, 34, 35, 36, 40, 41, 42, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 56, [28, 40, 18, 52, 60, 1, 33], ⟨79, true, (57597/500000)⟩⟩, ⟨.polynomial 28, [8, 59, 55], ⟨24, true, (424247/1000000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (122883/250000)⟩⟩, ⟨.polynomial 31, [60, 25, 15], ⟨15, true, (78941/200000)⟩⟩, ⟨.polynomial 57, [61, 3, 27], ⟨59, true, (187149/500000)⟩⟩, ⟨.polynomial 64, [27, 9, 46], ⟨16, true, (348767/1000000)⟩⟩, ⟨.polynomial 32, [22, 59, 55], ⟨235, true, (71177/200000)⟩⟩, ⟨.polynomial 33, [17, 59, 53], ⟨239, true, (7349/20000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (7349/20000)⟩, ⟨235, true, (71177/200000)⟩, ⟨16, true, (348767/1000000)⟩, ⟨59, true, (187149/500000)⟩, ⟨15, true, (78941/200000)⟩, ⟨49, true, (122883/250000)⟩, ⟨24, true, (424247/1000000)⟩, ⟨79, true, (57597/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [41, 62, 11], ⟨126, false, (121343/200000)⟩⟩, ⟨.polynomial 34, [11, 61, 32], ⟨259, true, (114157/250000)⟩⟩, ⟨.polynomial 35, [21, 36, 51], ⟨126, true, (384427/1000000)⟩⟩, ⟨.polynomial 36, [42, 59, 19], ⟨347, false, (156447/250000)⟩⟩, ⟨.polynomial 37, [27, 21, 37], ⟨347, true, (200581/500000)⟩⟩, ⟨.polynomial 38, [62, 22, 40], ⟨357, true, (20333/50000)⟩⟩, ⟨.polynomial 39, [62, 23, 55], ⟨136, true, (35741/100000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (78941/200000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (78941/200000)⟩, ⟨136, true, (35741/100000)⟩, ⟨357, true, (20333/50000)⟩, ⟨347, true, (200581/500000)⟩, ⟨347, false, (156447/250000)⟩, ⟨126, true, (384427/1000000)⟩, ⟨259, true, (114157/250000)⟩, ⟨126, false, (121343/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 70, 74, 23, 0, 33, 47], ⟨136, false, (537323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 71, 75, 24, 12, 7, 60], ⟨569, true, (4617/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 33, 76, 39, 75, 4, 42], ⟨567, true, (71259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 31, 41, 76, 26, 72, 8], ⟨267, true, (171277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 32, 42, 77, 78, 64, 23], ⟨467, true, (20961/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 44, 20, 78, 19, 76, 41], ⟨247, true, (188971/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [55, 25, 11, 76, 54, 36], ⟨269, false, (595987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [55, 24, 75, 1, 55], ⟨479, false, (405553/1000000)⟩⟩]
def state44 : List Endpoint := [⟨479, false, (405553/1000000)⟩, ⟨269, false, (595987/1000000)⟩, ⟨247, true, (188971/500000)⟩, ⟨467, true, (20961/200000)⟩, ⟨267, true, (171277/1000000)⟩, ⟨567, true, (71259/500000)⟩, ⟨569, true, (4617/25000)⟩, ⟨136, false, (537323/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 65, 4, 35, 79, 69, 68], ⟨457, true, (65061/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 66, 5, 36, 15, 67, 7], ⟨579, true, (33431/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 26, 78, 6, 86, 20, 82], ⟨17, true, (13291/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [58, 35, 75, 14, 78, 57], ⟨357, false, (612683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 37, 43, 47, 73, 40], ⟨156, true, (236213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 0, 14, 78, 88, 13], ⟨36, true, (3883/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [60, 1, 15, 79, 23, 47], ⟨236, true, (170393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 40, 80, 78, 73, 71], ⟨169, true, (68133/500000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (68133/500000)⟩, ⟨236, true, (170393/1000000)⟩, ⟨36, true, (3883/12500)⟩, ⟨156, true, (236213/1000000)⟩, ⟨357, false, (612683/1000000)⟩, ⟨17, true, (13291/100000)⟩, ⟨579, true, (33431/200000)⟩, ⟨457, true, (65061/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 73, 41, 80, 51, 3], ⟨157, true, (84663/500000)⟩⟩, ⟨.polynomial 42, [12, 74], ⟨124, true, (140931/200000)⟩⟩, ⟨.polynomial 43, [13, 34], ⟨249, true, (722379/1000000)⟩⟩, ⟨.polynomial 44, [14, 76], ⟨134, true, (140931/200000)⟩⟩, ⟨.polynomial 45, [17, 77], ⟨135, true, (23199/31250)⟩⟩, ⟨.polynomial 46, [42, 10, 45], ⟨14, true, (222491/500000)⟩⟩, ⟨.polynomial 59, [95, 11, 5], ⟨15, true, (98809/250000)⟩⟩, ⟨.polynomial 48, [8, 92, 88], ⟨235, true, (356393/1000000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (356393/1000000)⟩, ⟨15, true, (98809/250000)⟩, ⟨14, true, (222491/500000)⟩, ⟨135, true, (23199/31250)⟩, ⟨134, true, (140931/200000)⟩, ⟨249, true, (722379/1000000)⟩, ⟨124, true, (140931/200000)⟩, ⟨157, true, (84663/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨235, true, (356393/1000000)⟩, ⟨15, true, (98809/250000)⟩, ⟨14, true, (222491/500000)⟩, ⟨135, true, (23199/31250)⟩, ⟨134, true, (140931/200000)⟩, ⟨249, true, (722379/1000000)⟩, ⟨124, true, (140931/200000)⟩, ⟨157, true, (84663/500000)⟩, ⟨169, true, (68133/500000)⟩, ⟨36, true, (3883/12500)⟩, ⟨156, true, (236213/1000000)⟩, ⟨17, true, (13291/100000)⟩, ⟨579, true, (33431/200000)⟩, ⟨457, true, (65061/500000)⟩, ⟨479, false, (405553/1000000)⟩, ⟨269, false, (595987/1000000)⟩, ⟨247, true, (188971/500000)⟩, ⟨467, true, (20961/200000)⟩, ⟨267, true, (171277/1000000)⟩, ⟨567, true, (71259/500000)⟩, ⟨136, false, (537323/1000000)⟩, ⟨13, true, (78941/200000)⟩, ⟨136, true, (35741/100000)⟩, ⟨126, false, (121343/200000)⟩, ⟨239, true, (7349/20000)⟩, ⟨49, true, (122883/250000)⟩, ⟨24, true, (424247/1000000)⟩, ⟨257, true, (49381/250000)⟩, ⟨146, true, (8839/50000)⟩, ⟨56, true, (202033/1000000)⟩, ⟨147, true, (157707/1000000)⟩, ⟨127, true, (121881/1000000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 31, 32, 37, 38, 42, 43, 46, 48, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [27, 31, 7], ⟨125, true, (488731/1000000)⟩⟩, ⟨.polynomial 49, [27, 0, 65, 60, 38], ⟨25, true, (133081/500000)⟩⟩, ⟨.polynomial 50, [67, 5, 23, 2, 43], ⟨123, true, (11963/50000)⟩⟩, ⟨.polynomial 51, [3, 25, 0, 56, 37], ⟨236, true, (170713/1000000)⟩⟩, ⟨.polynomial 7, [59, 26, 8, 57, 38], ⟨346, true, (125129/1000000)⟩⟩, ⟨.polynomial 69, [31, 52, 30, 64, 41], ⟨45, true, (8059/40000)⟩⟩, ⟨.polynomial 9, [70, 38, 66, 12, 46], ⟨129, true, (101119/1000000)⟩⟩, ⟨.polynomial 11, [11, 53, 58, 56, 41], ⟨149, true, (713/6250)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (713/6250)⟩, ⟨129, true, (101119/1000000)⟩, ⟨45, true, (8059/40000)⟩, ⟨346, true, (125129/1000000)⟩, ⟨236, true, (170713/1000000)⟩, ⟨123, true, (11963/50000)⟩, ⟨25, true, (133081/500000)⟩, ⟨125, true, (488731/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 13, [11, 53, 60, 18, 28], ⟨157, true, (169373/1000000)⟩⟩, ⟨.polynomial 68, [25, 53, 65, 39, 23], ⟨127, true, (122833/1000000)⟩⟩, ⟨.polynomial 16, [60, 8, 66, 73, 34, 71, 48], ⟨237, true, (182157/1000000)⟩⟩, ⟨.polynomial 17, [33, 72, 56, 74, 63, 40, 50], ⟨367, true, (34341/200000)⟩⟩, ⟨.polynomial 52, [40, 68, 57, 17, 29, 5, 27], ⟨147, true, (158089/1000000)⟩⟩, ⟨.polynomial 53, [39, 35, 71, 34, 75, 10, 48], ⟨26, true, (120131/500000)⟩⟩, ⟨.polynomial 54, [8, 36, 62, 35, 76, 17, 49], ⟨56, true, (50701/250000)⟩⟩, ⟨.polynomial 55, [9, 67, 28, 36, 76, 19, 49], ⟨47, true, (154741/1000000)⟩⟩]
def state48 : List Endpoint := [⟨47, true, (154741/1000000)⟩, ⟨56, true, (50701/250000)⟩, ⟨26, true, (120131/500000)⟩, ⟨147, true, (158089/1000000)⟩, ⟨367, true, (34341/200000)⟩, ⟨237, true, (182157/1000000)⟩, ⟨127, true, (122833/1000000)⟩, ⟨157, true, (169373/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [1, 68, 35, 37, 77, 38, 50], ⟨67, true, (6181/50000)⟩⟩, ⟨.polynomial 63, [20, 79, 18, 12, 38, 65, 58], ⟨146, true, (11067/62500)⟩⟩, ⟨.polynomial 22, [44, 9, 24, 79, 82, 31, 58], ⟨257, true, (198529/1000000)⟩⟩, ⟨.polynomial 23, [35, 27, 75, 1, 24, 64, 42], ⟨479, true, (55689/250000)⟩⟩, ⟨.polynomial 25, [12, 38, 13, 37, 25, 65, 57], ⟨679, true, (111031/1000000)⟩⟩, ⟨.polynomial 56, [47, 65, 23, 77, 85, 1, 58], ⟨79, true, (14483/125000)⟩⟩, ⟨.polynomial 28, [8, 84, 80], ⟨24, true, (213131/500000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (493361/1000000)⟩⟩]
def state49 : List Endpoint := [⟨49, true, (493361/1000000)⟩, ⟨24, true, (213131/500000)⟩, ⟨79, true, (14483/125000)⟩, ⟨679, true, (111031/1000000)⟩, ⟨479, true, (55689/250000)⟩, ⟨257, true, (198529/1000000)⟩, ⟨146, true, (11067/62500)⟩, ⟨67, true, (6181/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [85, 35, 15], ⟨15, true, (395283/1000000)⟩⟩, ⟨.polynomial 57, [86, 3, 37], ⟨59, true, (376019/1000000)⟩⟩, ⟨.polynomial 64, [37, 9, 71], ⟨16, true, (34953/100000)⟩⟩, ⟨.polynomial 32, [23, 84, 80], ⟨235, true, (356713/1000000)⟩⟩, ⟨.polynomial 33, [17, 84, 78], ⟨239, true, (368157/1000000)⟩⟩, ⟨.polynomial 65, [66, 87, 11], ⟨126, false, (606423/1000000)⟩⟩, ⟨.polynomial 34, [11, 86, 42], ⟨259, true, (114671/250000)⟩⟩, ⟨.polynomial 35, [21, 49, 76], ⟨126, true, (38711/100000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (38711/100000)⟩, ⟨259, true, (114671/250000)⟩, ⟨126, false, (606423/1000000)⟩, ⟨239, true, (368157/1000000)⟩, ⟨235, true, (356713/1000000)⟩, ⟨16, true, (34953/100000)⟩, ⟨59, true, (376019/1000000)⟩, ⟨15, true, (395283/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [67, 84, 19], ⟨347, false, (312703/500000)⟩⟩, ⟨.polynomial 37, [28, 21, 50], ⟨347, true, (401639/1000000)⟩⟩, ⟨.polynomial 38, [87, 22, 53], ⟨357, true, (407223/1000000)⟩⟩, ⟨.polynomial 39, [87, 23, 80], ⟨136, true, (71541/200000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (395283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [80, 95, 99, 23, 0, 34, 72], ⟨136, false, (537089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [81, 96, 100, 24, 12, 7, 85], ⟨569, true, (185217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 34, 101, 48, 100, 4, 52], ⟨567, true, (28531/200000)⟩⟩]
def state51 : List Endpoint := [⟨567, true, (28531/200000)⟩, ⟨569, true, (185217/1000000)⟩, ⟨136, false, (537089/1000000)⟩, ⟨13, true, (395283/1000000)⟩, ⟨136, true, (71541/200000)⟩, ⟨357, true, (407223/1000000)⟩, ⟨347, true, (401639/1000000)⟩, ⟨347, false, (312703/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨567, true, (28531/200000)⟩, ⟨569, true, (185217/1000000)⟩, ⟨136, false, (537089/1000000)⟩, ⟨13, true, (395283/1000000)⟩, ⟨136, true, (71541/200000)⟩, ⟨347, true, (401639/1000000)⟩, ⟨347, false, (312703/500000)⟩, ⟨126, true, (38711/100000)⟩, ⟨259, true, (114671/250000)⟩, ⟨126, false, (606423/1000000)⟩, ⟨239, true, (368157/1000000)⟩, ⟨235, true, (356713/1000000)⟩, ⟨16, true, (34953/100000)⟩, ⟨49, true, (493361/1000000)⟩, ⟨24, true, (213131/500000)⟩, ⟨79, true, (14483/125000)⟩, ⟨679, true, (111031/1000000)⟩, ⟨479, true, (55689/250000)⟩, ⟨257, true, (198529/1000000)⟩, ⟨146, true, (11067/62500)⟩, ⟨47, true, (154741/1000000)⟩, ⟨56, true, (50701/250000)⟩, ⟨26, true, (120131/500000)⟩, ⟨147, true, (158089/1000000)⟩, ⟨367, true, (34341/200000)⟩, ⟨127, true, (122833/1000000)⟩, ⟨157, true, (169373/1000000)⟩, ⟨149, true, (713/6250)⟩, ⟨129, true, (101119/1000000)⟩, ⟨346, true, (125129/1000000)⟩, ⟨123, true, (11963/50000)⟩, ⟨135, true, (23199/31250)⟩, ⟨249, true, (722379/1000000)⟩, ⟨17, true, (13291/100000)⟩, ⟨579, true, (33431/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 37, 43, 45, 51, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 26, 33, 63, 22, 59, 7], ⟨267, true, (34447/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 27, 34, 64, 65, 51, 20], ⟨467, true, (52423/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [42, 36, 17, 65, 16, 63, 34], ⟨247, true, (189387/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [42, 22, 10, 63, 41, 31], ⟨269, false, (595693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [42, 21, 62, 1, 42], ⟨479, false, (404721/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [14, 52, 4, 30, 66, 56, 55], ⟨457, true, (32547/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 53, 5, 31, 14, 54, 7], ⟨579, true, (167759/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 23, 65, 6, 73, 19, 69], ⟨17, true, (133049/1000000)⟩⟩]
def state52 : List Endpoint := [⟨17, true, (133049/1000000)⟩, ⟨579, true, (167759/1000000)⟩, ⟨457, true, (32547/250000)⟩, ⟨479, false, (404721/1000000)⟩, ⟨269, false, (595693/1000000)⟩, ⟨247, true, (189387/500000)⟩, ⟨467, true, (52423/500000)⟩, ⟨267, true, (34447/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [45, 31, 62, 13, 65, 44], ⟨357, false, (612301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [15, 7, 33, 38, 40, 60, 35], ⟨156, true, (236431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 0, 14, 65, 75, 13], ⟨36, true, (310923/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [47, 1, 15, 66, 22, 41], ⟨236, true, (42741/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 36, 67, 65, 60, 58], ⟨169, true, (68167/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 60, 37, 67, 44, 3], ⟨157, true, (42371/250000)⟩⟩, ⟨.polynomial 42, [12, 61], ⟨124, true, (88087/125000)⟩⟩, ⟨.polynomial 43, [13, 31], ⟨249, true, (722727/1000000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (722727/1000000)⟩, ⟨124, true, (88087/125000)⟩, ⟨157, true, (42371/250000)⟩, ⟨169, true, (68167/500000)⟩, ⟨236, true, (42741/250000)⟩, ⟨36, true, (310923/1000000)⟩, ⟨156, true, (236431/1000000)⟩, ⟨357, false, (612301/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [14, 63], ⟨134, true, (88087/125000)⟩⟩, ⟨.polynomial 45, [17, 64], ⟨135, true, (148501/200000)⟩⟩, ⟨.polynomial 46, [38, 10, 41], ⟨14, true, (445879/1000000)⟩⟩, ⟨.polynomial 59, [82, 11, 5], ⟨15, true, (395533/1000000)⟩⟩, ⟨.polynomial 48, [8, 79, 75], ⟨235, true, (89241/250000)⟩⟩, ⟨.polynomial 67, [39, 46, 7], ⟨125, true, (245423/500000)⟩⟩, ⟨.polynomial 49, [36, 0, 88, 83, 61], ⟨25, true, (134157/500000)⟩⟩, ⟨.polynomial 50, [90, 5, 26, 2, 66], ⟨123, true, (239767/1000000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (239767/1000000)⟩, ⟨25, true, (134157/500000)⟩, ⟨125, true, (245423/500000)⟩, ⟨235, true, (89241/250000)⟩, ⟨15, true, (395533/1000000)⟩, ⟨14, true, (445879/1000000)⟩, ⟨135, true, (148501/200000)⟩, ⟨134, true, (88087/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [3, 28, 0, 79, 60], ⟨236, true, (2139/12500)⟩⟩, ⟨.polynomial 7, [82, 29, 8, 80, 61], ⟨346, true, (5007/40000)⟩⟩, ⟨.polynomial 69, [40, 75, 39, 87, 64], ⟨45, true, (202271/1000000)⟩⟩, ⟨.polynomial 9, [93, 54, 89, 12, 69], ⟨129, true, (809/8000)⟩⟩, ⟨.polynomial 11, [11, 76, 81, 79, 64], ⟨149, true, (22817/200000)⟩⟩, ⟨.polynomial 13, [11, 76, 83, 19, 31], ⟨157, true, (42377/250000)⟩⟩, ⟨.polynomial 68, [27, 76, 88, 53, 25], ⟨127, true, (30841/250000)⟩⟩, ⟨.polynomial 16, [83, 8, 89, 96, 41, 94, 71], ⟨237, true, (182559/1000000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (182559/1000000)⟩, ⟨127, true, (30841/250000)⟩, ⟨157, true, (42377/250000)⟩, ⟨149, true, (22817/200000)⟩, ⟨129, true, (809/8000)⟩, ⟨45, true, (202271/1000000)⟩, ⟨346, true, (5007/40000)⟩, ⟨236, true, (2139/12500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨237, true, (182559/1000000)⟩, ⟨127, true, (30841/250000)⟩, ⟨157, true, (42377/250000)⟩, ⟨149, true, (22817/200000)⟩, ⟨129, true, (809/8000)⟩, ⟨45, true, (202271/1000000)⟩, ⟨346, true, (5007/40000)⟩, ⟨236, true, (2139/12500)⟩, ⟨123, true, (239767/1000000)⟩, ⟨15, true, (395533/1000000)⟩, ⟨14, true, (445879/1000000)⟩, ⟨135, true, (148501/200000)⟩, ⟨134, true, (88087/125000)⟩, ⟨249, true, (722727/1000000)⟩, ⟨124, true, (88087/125000)⟩, ⟨169, true, (68167/500000)⟩, ⟨36, true, (310923/1000000)⟩, ⟨17, true, (133049/1000000)⟩, ⟨579, true, (167759/1000000)⟩, ⟨457, true, (32547/250000)⟩, ⟨269, false, (595693/1000000)⟩, ⟨247, true, (189387/500000)⟩, ⟨467, true, (52423/500000)⟩, ⟨267, true, (34447/200000)⟩, ⟨567, true, (28531/200000)⟩, ⟨13, true, (395283/1000000)⟩, ⟨136, true, (71541/200000)⟩, ⟨126, false, (606423/1000000)⟩, ⟨24, true, (213131/500000)⟩, ⟨146, true, (11067/62500)⟩, ⟨56, true, (50701/250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 19, 21, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 41, 46, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 17, [26, 59, 43, 61, 50, 30, 37], ⟨367, true, (10741/62500)⟩⟩, ⟨.polynomial 52, [30, 55, 44, 14, 23, 5, 21], ⟨147, true, (6331/40000)⟩⟩, ⟨.polynomial 53, [30, 28, 58, 27, 62, 10, 35], ⟨26, true, (241343/1000000)⟩⟩, ⟨.polynomial 54, [8, 29, 49, 28, 63, 14, 36], ⟨56, true, (203273/1000000)⟩⟩, ⟨.polynomial 55, [9, 54, 23, 29, 63, 16, 36], ⟨47, true, (30989/200000)⟩⟩, ⟨.polynomial 62, [1, 55, 29, 30, 64, 31, 37], ⟨67, true, (123857/1000000)⟩⟩, ⟨.polynomial 63, [17, 66, 15, 12, 31, 52, 45], ⟨146, true, (177211/1000000)⟩⟩, ⟨.polynomial 22, [35, 9, 21, 66, 69, 26, 45], ⟨257, true, (6221/31250)⟩⟩]
def state56 : List Endpoint := [⟨257, true, (6221/31250)⟩, ⟨146, true, (177211/1000000)⟩, ⟨67, true, (123857/1000000)⟩, ⟨47, true, (30989/200000)⟩, ⟨56, true, (203273/1000000)⟩, ⟨26, true, (241343/1000000)⟩, ⟨147, true, (6331/40000)⟩, ⟨367, true, (10741/62500)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 23, [29, 23, 62, 1, 21, 51, 35], ⟨479, true, (223167/1000000)⟩⟩, ⟨.polynomial 25, [12, 32, 13, 31, 22, 52, 44], ⟨679, true, (111199/1000000)⟩⟩, ⟨.polynomial 56, [38, 52, 20, 64, 72, 1, 45], ⟨79, true, (116217/1000000)⟩⟩, ⟨.polynomial 28, [8, 71, 67], ⟨24, true, (427343/1000000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (494329/1000000)⟩⟩, ⟨.polynomial 31, [72, 30, 15], ⟨15, true, (395557/1000000)⟩⟩, ⟨.polynomial 64, [31, 8, 57], ⟨16, true, (174953/500000)⟩⟩, ⟨.polynomial 32, [22, 70, 66], ⟨235, true, (1116/3125)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (1116/3125)⟩, ⟨16, true, (174953/500000)⟩, ⟨15, true, (395557/1000000)⟩, ⟨49, true, (494329/1000000)⟩, ⟨24, true, (427343/1000000)⟩, ⟨79, true, (116217/1000000)⟩, ⟨679, true, (111199/1000000)⟩, ⟨479, true, (223167/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 33, [16, 70, 64], ⟨239, true, (368559/1000000)⟩⟩, ⟨.polynomial 65, [52, 73, 10], ⟨126, false, (151571/250000)⟩⟩, ⟨.polynomial 35, [19, 41, 61], ⟨126, true, (388599/1000000)⟩⟩, ⟨.polynomial 36, [52, 69, 17], ⟨347, false, (31261/50000)⟩⟩, ⟨.polynomial 38, [71, 19, 44], ⟨357, true, (407511/1000000)⟩⟩, ⟨.polynomial 39, [71, 20, 64], ⟨136, true, (11183/31250)⟩⟩, ⟨.polynomial 41, [8], ⟨13, true, (395557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [64, 79, 83, 20, 0, 31, 56], ⟨136, false, (268489/500000)⟩⟩]
def state58 : List Endpoint := [⟨136, false, (268489/500000)⟩, ⟨13, true, (395557/1000000)⟩, ⟨136, true, (11183/31250)⟩, ⟨357, true, (407511/1000000)⟩, ⟨347, false, (31261/50000)⟩, ⟨126, true, (388599/1000000)⟩, ⟨126, false, (151571/250000)⟩, ⟨239, true, (368559/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 30, 84, 40, 83, 3, 43], ⟨567, true, (71363/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 27, 42, 84, 22, 80, 6], ⟨267, true, (10797/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 28, 43, 85, 86, 72, 19], ⟨467, true, (52433/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [63, 45, 16, 86, 15, 84, 40], ⟨247, true, (11851/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [63, 21, 9, 84, 62, 32], ⟨269, false, (297777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [63, 20, 83, 1, 63], ⟨479, false, (404263/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [12, 73, 4, 31, 87, 77, 76], ⟨457, true, (130223/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 21, 85, 5, 93, 16, 89], ⟨17, true, (133117/1000000)⟩⟩]
def state59 : List Endpoint := [⟨17, true, (133117/1000000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨479, false, (404263/1000000)⟩, ⟨269, false, (297777/500000)⟩, ⟨247, true, (11851/31250)⟩, ⟨467, true, (52433/500000)⟩, ⟨267, true, (10797/62500)⟩, ⟨567, true, (71363/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨17, true, (133117/1000000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨479, false, (404263/1000000)⟩, ⟨269, false, (297777/500000)⟩, ⟨247, true, (11851/31250)⟩, ⟨467, true, (52433/500000)⟩, ⟨267, true, (10797/62500)⟩, ⟨567, true, (71363/500000)⟩, ⟨136, false, (268489/500000)⟩, ⟨13, true, (395557/1000000)⟩, ⟨136, true, (11183/31250)⟩, ⟨347, false, (31261/50000)⟩, ⟨239, true, (368559/1000000)⟩, ⟨235, true, (1116/3125)⟩, ⟨49, true, (494329/1000000)⟩, ⟨24, true, (427343/1000000)⟩, ⟨679, true, (111199/1000000)⟩, ⟨257, true, (6221/31250)⟩, ⟨146, true, (177211/1000000)⟩, ⟨56, true, (203273/1000000)⟩, ⟨147, true, (6331/40000)⟩, ⟨367, true, (10741/62500)⟩, ⟨127, true, (30841/250000)⟩, ⟨157, true, (42377/250000)⟩, ⟨149, true, (22817/200000)⟩, ⟨346, true, (5007/40000)⟩, ⟨123, true, (239767/1000000)⟩, ⟨135, true, (148501/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 19, 20, 22, 24, 25, 28, 30, 31, 33, 34, 35, 38, 40, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 5, 21, 25, 27, 44, 23], ⟨156, true, (118269/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [30, 0, 11, 49, 59, 10], ⟨36, true, (155533/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [31, 1, 12, 50, 15, 28], ⟨236, true, (34249/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 43, 24, 50, 30, 2], ⟨157, true, (169561/1000000)⟩⟩, ⟨.polynomial 42, [9, 44], ⟨124, true, (176179/250000)⟩⟩, ⟨.polynomial 43, [10, 21], ⟨249, true, (144583/200000)⟩⟩, ⟨.polynomial 44, [11, 46], ⟨134, true, (176179/250000)⟩⟩, ⟨.polynomial 45, [14, 47], ⟨135, true, (46411/62500)⟩⟩]
def state60 : List Endpoint := [⟨135, true, (46411/62500)⟩, ⟨134, true, (176179/250000)⟩, ⟨249, true, (144583/200000)⟩, ⟨124, true, (176179/250000)⟩, ⟨157, true, (169561/1000000)⟩, ⟨236, true, (34249/200000)⟩, ⟨36, true, (155533/500000)⟩, ⟨156, true, (118269/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [64, 8, 4], ⟨15, true, (197839/500000)⟩⟩, ⟨.polynomial 48, [6, 61, 57], ⟨235, true, (71449/200000)⟩⟩, ⟨.polynomial 67, [27, 32, 6], ⟨125, true, (491997/1000000)⟩⟩, ⟨.polynomial 49, [26, 0, 70, 65, 43], ⟨25, true, (6737/25000)⟩⟩, ⟨.polynomial 50, [72, 4, 21, 2, 48], ⟨123, true, (240013/1000000)⟩⟩, ⟨.polynomial 7, [63, 23, 6, 61, 42], ⟨346, true, (62599/500000)⟩⟩, ⟨.polynomial 69, [29, 56, 28, 68, 45], ⟨45, true, (101347/500000)⟩⟩, ⟨.polynomial 9, [74, 39, 70, 10, 50], ⟨129, true, (12641/125000)⟩⟩]
def state61 : List Endpoint := [⟨129, true, (12641/125000)⟩, ⟨45, true, (101347/500000)⟩, ⟨346, true, (62599/500000)⟩, ⟨123, true, (240013/1000000)⟩, ⟨25, true, (6737/25000)⟩, ⟨125, true, (491997/1000000)⟩, ⟨235, true, (71449/200000)⟩, ⟨15, true, (197839/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 11, [9, 57, 62, 60, 45], ⟨149, true, (114087/1000000)⟩⟩, ⟨.polynomial 13, [9, 57, 64, 16, 25], ⟨157, true, (84787/500000)⟩⟩, ⟨.polynomial 68, [22, 57, 69, 38, 20], ⟨127, true, (30913/250000)⟩⟩, ⟨.polynomial 16, [64, 7, 70, 77, 31, 75, 52], ⟨237, true, (9139/50000)⟩⟩, ⟨.polynomial 17, [30, 76, 60, 78, 67, 39, 54], ⟨367, true, (171943/1000000)⟩⟩, ⟨.polynomial 52, [39, 72, 61, 15, 26, 5, 24], ⟨147, true, (158367/1000000)⟩⟩, ⟨.polynomial 53, [37, 32, 75, 31, 79, 9, 52], ⟨26, true, (30239/125000)⟩⟩, ⟨.polynomial 54, [8, 33, 66, 32, 80, 15, 53], ⟨56, true, (203517/1000000)⟩⟩]
def state62 : List Endpoint := [⟨56, true, (203517/1000000)⟩, ⟨26, true, (30239/125000)⟩, ⟨147, true, (158367/1000000)⟩, ⟨367, true, (171943/1000000)⟩, ⟨237, true, (9139/50000)⟩, ⟨127, true, (30913/250000)⟩, ⟨157, true, (84787/500000)⟩, ⟨149, true, (114087/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨56, true, (203517/1000000)⟩, ⟨26, true, (30239/125000)⟩, ⟨147, true, (158367/1000000)⟩, ⟨367, true, (171943/1000000)⟩, ⟨237, true, (9139/50000)⟩, ⟨127, true, (30913/250000)⟩, ⟨157, true, (84787/500000)⟩, ⟨149, true, (114087/1000000)⟩, ⟨129, true, (12641/125000)⟩, ⟨346, true, (62599/500000)⟩, ⟨123, true, (240013/1000000)⟩, ⟨15, true, (197839/500000)⟩, ⟨135, true, (46411/62500)⟩, ⟨249, true, (144583/200000)⟩, ⟨124, true, (176179/250000)⟩, ⟨36, true, (155533/500000)⟩, ⟨17, true, (133117/1000000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨467, true, (52433/500000)⟩, ⟨267, true, (10797/62500)⟩, ⟨567, true, (71363/500000)⟩, ⟨13, true, (395557/1000000)⟩, ⟨136, true, (11183/31250)⟩, ⟨24, true, (427343/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25853610339/31500500000)⟩, ⟨24, false, (82102696437027/125500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 18, 19, 22, 24, 25, 29, 30, 31, 33, 34, 39, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [0, 41, 20, 21, 49, 22, 25], ⟨67, true, (4959/40000)⟩⟩, ⟨.polynomial 63, [13, 51, 12, 10, 22, 38, 33], ⟨146, true, (177279/1000000)⟩⟩, ⟨.polynomial 22, [25, 8, 16, 51, 54, 19, 33], ⟨257, true, (199359/1000000)⟩⟩, ⟨.polynomial 25, [10, 22, 11, 21, 16, 38, 31], ⟨679, true, (111289/1000000)⟩⟩, ⟨.polynomial 28, [5, 54, 50], ⟨24, true, (53489/125000)⟩⟩, ⟨.polynomial 31, [54, 21, 11], ⟨15, true, (395691/1000000)⟩⟩, ⟨.polynomial 64, [22, 5, 41], ⟨16, true, (87523/250000)⟩⟩, ⟨.polynomial 33, [11, 51, 46], ⟨239, true, (18439/50000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (18439/50000)⟩, ⟨16, true, (87523/250000)⟩, ⟨15, true, (395691/1000000)⟩, ⟨24, true, (53489/125000)⟩, ⟨679, true, (111289/1000000)⟩, ⟨257, true, (199359/1000000)⟩, ⟨146, true, (177279/1000000)⟩, ⟨67, true, (4959/40000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 35, [13, 27, 43], ⟨126, true, (97351/250000)⟩⟩, ⟨.polynomial 36, [35, 50, 11], ⟨347, false, (78141/125000)⟩⟩, ⟨.polynomial 38, [52, 13, 30], ⟨357, true, (407669/1000000)⟩⟩, ⟨.polynomial 39, [52, 14, 46], ⟨136, true, (357943/1000000)⟩⟩, ⟨.polynomial 41, [6], ⟨13, true, (395691/1000000)⟩⟩, ⟨.polynomial 70, [25], ⟨345, false, (16089/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 60, 64, 15, 1, 24, 40], ⟨136, false, (134231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 24, 65, 30, 64, 4, 32], ⟨567, true, (142763/1000000)⟩⟩]
def state64 : List Endpoint := [⟨567, true, (142763/1000000)⟩, ⟨136, false, (134231/250000)⟩, ⟨345, false, (16089/62500)⟩, ⟨13, true, (395691/1000000)⟩, ⟨136, true, (357943/1000000)⟩, ⟨357, true, (407669/1000000)⟩, ⟨347, false, (78141/125000)⟩, ⟨126, true, (97351/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 22, 32, 65, 17, 61, 7], ⟨267, true, (173027/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 23, 33, 66, 67, 54, 15], ⟨467, true, (839/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [46, 16, 9, 64, 45, 26], ⟨269, false, (119097/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 15, 63, 2, 71, 12, 67], ⟨17, true, (133151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 2, 23, 29, 32, 58, 26], ⟨156, true, (23659/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 56, 24, 62, 33, 0], ⟨157, true, (106/625)⟩⟩, ⟨.polynomial 42, [4, 57], ⟨124, true, (28189/40000)⟩⟩, ⟨.polynomial 43, [5, 19], ⟨249, true, (361507/500000)⟩⟩]
def state65 : List Endpoint := [⟨249, true, (361507/500000)⟩, ⟨124, true, (28189/40000)⟩, ⟨157, true, (106/625)⟩, ⟨156, true, (23659/100000)⟩, ⟨17, true, (133151/1000000)⟩, ⟨269, false, (119097/200000)⟩, ⟨467, true, (839/8000)⟩, ⟨267, true, (173027/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨249, true, (361507/500000)⟩, ⟨124, true, (28189/40000)⟩, ⟨157, true, (106/625)⟩, ⟨156, true, (23659/100000)⟩, ⟨17, true, (133151/1000000)⟩, ⟨467, true, (839/8000)⟩, ⟨267, true, (173027/1000000)⟩, ⟨567, true, (142763/1000000)⟩, ⟨136, false, (134231/250000)⟩, ⟨345, false, (16089/62500)⟩, ⟨136, true, (357943/1000000)⟩, ⟨239, true, (18439/50000)⟩, ⟨24, true, (53489/125000)⟩, ⟨257, true, (199359/1000000)⟩, ⟨56, true, (203517/1000000)⟩, ⟨127, true, (30913/250000)⟩, ⟨149, true, (114087/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (131819/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 16, 19, 21, 24, 29, 31, 48, 49, 52, 53, 54, 55, 59, 60, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 44, [5, 23], ⟨134, true, (28189/40000)⟩⟩, ⟨.polynomial 45, [8, 24], ⟨135, true, (742613/1000000)⟩⟩, ⟨.polynomial 67, [15, 17, 4], ⟨125, true, (492611/1000000)⟩⟩, ⟨.polynomial 49, [15, 0, 40, 35, 22], ⟨25, true, (2701/10000)⟩⟩, ⟨.polynomial 71, [13, 21, 34, 29, 3], ⟨458, false, (64689/250000)⟩⟩, ⟨.polynomial 9, [42, 21, 38, 6, 27], ⟨129, true, (101129/1000000)⟩⟩, ⟨.polynomial 11, [5, 30, 33, 31, 24], ⟨149, true, (14261/125000)⟩⟩, ⟨.polynomial 13, [5, 30, 35, 10, 15], ⟨157, true, (84803/500000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (84803/500000)⟩, ⟨149, true, (14261/125000)⟩, ⟨129, true, (101129/1000000)⟩, ⟨458, false, (64689/250000)⟩, ⟨25, true, (2701/10000)⟩, ⟨125, true, (492611/1000000)⟩, ⟨135, true, (742613/1000000)⟩, ⟨134, true, (28189/40000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 16, [34, 4, 39, 44, 19, 42, 28], ⟨237, true, (182899/1000000)⟩⟩, ⟨.polynomial 17, [19, 43, 32, 45, 37, 23, 30], ⟨367, true, (17199/100000)⟩⟩, ⟨.polynomial 25, [3, 16, 4, 15, 10, 33, 29], ⟨679, true, (111337/1000000)⟩⟩, ⟨.polynomial 31, [45, 15, 3], ⟨15, true, (395757/1000000)⟩⟩, ⟨.polynomial 33, [3, 43, 38], ⟨239, true, (368899/1000000)⟩⟩, ⟨.polynomial 72, [19, 44, 2], ⟨269, true, (94341/250000)⟩⟩, ⟨.polynomial 38, [43, 4, 21], ⟨357, true, (407753/1000000)⟩⟩, ⟨.polynomial 39, [43, 5, 38], ⟨136, true, (35799/100000)⟩⟩]
def state67 : List Endpoint := [⟨136, true, (35799/100000)⟩, ⟨357, true, (407753/1000000)⟩, ⟨269, true, (94341/250000)⟩, ⟨239, true, (368899/1000000)⟩, ⟨15, true, (395757/1000000)⟩, ⟨679, true, (111337/1000000)⟩, ⟨367, true, (17199/100000)⟩, ⟨237, true, (182899/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨136, true, (35799/100000)⟩, ⟨357, true, (407753/1000000)⟩, ⟨269, true, (94341/250000)⟩, ⟨239, true, (368899/1000000)⟩, ⟨15, true, (395757/1000000)⟩, ⟨458, false, (64689/250000)⟩, ⟨135, true, (742613/1000000)⟩, ⟨134, true, (28189/40000)⟩, ⟨249, true, (361507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 11, 14, 15, 16, 46, 51] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 41, [4], ⟨13, true, (395757/1000000)⟩⟩, ⟨.polynomial 70, [7], ⟨345, false, (257387/1000000)⟩⟩]
def state68 : List Endpoint := [⟨345, false, (257387/1000000)⟩, ⟨13, true, (395757/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-395757/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-368899/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-361507/500000),[])]
def factor3 : Polynomial := [((-742613/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-28189/40000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-35799/100000),[])]
def factor6 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-94341/250000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-407753/1000000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
def factor11 : Polynomial := [(1,[10]), ((-208561/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (395757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((395757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (368899/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((368899/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (361507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((361507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (257387/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((257387/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (28189/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((28189/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (35799/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((35799/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (94341/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((94341/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (407753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((407753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (64689/250000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((64689/250000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]

def terminalBox : Box := [((31/251),(106243/250000)), ((31/251),(126899/250000)), ((164777/250000),(220/251)), ((15397/25000),(220/251)), ((164777/250000),(220/251)), ((15397/25000),(220/251)), ((500869/1000000),(156699/200000)), ((377731/1000000),(342869/500000)), ((43301/200000),(234371/500000)), ((89223/200000),(705087/1000000)), ((208561/250000),1), ((31/251),(229999/500000)), ((31/251),(74543/200000)), ((202263/250000),1)]

def box0 : Box := [((31/251),(106243/250000)), ((31/251),(126899/250000)), ((131819/200000),(220/251)), ((15397/25000),(220/251)), ((164777/250000),(220/251)), ((61587/100000),(220/251)), ((500869/1000000),(156699/200000)), ((377721/1000000),(342869/500000)), ((43301/200000),(117191/250000)), ((89223/200000),(705087/1000000)), ((417117/500000),1), ((31/251),(229999/500000)), ((31/251),(74543/200000)), ((202263/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(106243/250000)⟩, ⟨1,1,false,(126899/250000)⟩, ⟨2,12,false,(74543/200000)⟩, ⟨3,4,true,(164777/250000)⟩, ⟨4,3,true,(15397/25000)⟩, ⟨5,7,true,(377721/1000000)⟩, ⟨6,7,false,(342869/500000)⟩, ⟨7,6,true,(500869/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmppmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,8,false,(234371/500000)⟩, ⟨9,5,true,(15397/25000)⟩, ⟨10,2,true,(164777/250000)⟩, ⟨11,10,true,(208561/250000)⟩, ⟨5,7,true,(377731/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-10758415116917/62750000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13243010413/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9518236583/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-278526853/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11661370228419/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((360101321273/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((4408293737073/125500000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-44221735011/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-944520992563/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-95183/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((243563066557/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-766640845547/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((211725843787/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1544479039/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨158, false, (1284720943/1575025000)⟩, ⟨139, false, (710614381321/1255000000000)⟩, ⟨136, false, (17601370728463/31375000000000)⟩, ⟨358, false, (85223/250000)⟩, ⟨357, false, (33131449/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (20890160639/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (7428565391/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨25, false, (10422262505293/15687500000000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (711228188719/1568750000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (2823573217/15750250000)⟩, ⟨36, true, (10758415116917/62750000000000)⟩, ⟨35, true, (164777/250000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (29376933/315005000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2987129837/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (1284720943/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1284720943/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (710614381321/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((710614381321/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (17601370728463/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((17601370728463/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (85223/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((85223/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (20890160639/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((20890160639/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (7428565391/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((7428565391/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12926676783/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12926676783/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (10422262505293/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((10422262505293/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (10262178505293/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((10262178505293/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (711228188719/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-711228188719/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (2823573217/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2823573217/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (10758415116917/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-10758415116917/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (164777/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-164777/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (29376933/315005000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-29376933/315005000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2987129837/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2987129837/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 68, 55], ⟨24, true, (139629/500000)⟩⟩, ⟨.polynomial 1, [6, 44, 42], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [79, 69, 77, 74, 23], ⟨13, true, (65659/500000)⟩⟩, ⟨.polynomial 3, [75, 71, 74, 73, 23], ⟨56, true, (22427/200000)⟩⟩, ⟨.polynomial 4, [3, 53, 79, 57, 14], ⟨29, true, (103267/1000000)⟩⟩, ⟨.polynomial 5, [61, 52, 59, 54, 14], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [78, 47, 3, 49, 11], ⟨36, true, (27967/125000)⟩⟩, ⟨.polynomial 7, [53, 48, 52, 50, 12], ⟨346, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (2259/20000)⟩, ⟨36, true, (27967/125000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103267/1000000)⟩, ⟨56, true, (22427/200000)⟩, ⟨13, true, (65659/500000)⟩, ⟨156, false, (100899/200000)⟩, ⟨24, true, (139629/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 63, 76, 64, 30], ⟨146, true, (138327/1000000)⟩⟩, ⟨.polynomial 9, [84, 40, 71, 65, 25], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [54, 1, 51, 46, 16], ⟨156, true, (148839/1000000)⟩⟩, ⟨.polynomial 11, [56, 40, 50, 47, 16], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [57, 38, 52, 3, 14], ⟨147, true, (137979/1000000)⟩⟩, ⟨.polynomial 13, [57, 39, 53, 2, 15], ⟨157, true, (69861/500000)⟩⟩, ⟨.polynomial 14, [65, 55, 64, 57, 12], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [6, 92, 56, 14, 7, 90, 21], ⟨26, true, (115553/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (115553/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (69861/500000)⟩, ⟨147, true, (137979/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (148839/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (138327/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 92, 63, 88, 74, 82, 29], ⟨237, true, (79457/500000)⟩⟩, ⟨.polynomial 17, [58, 83, 43, 89, 57, 13, 32], ⟨367, true, (147991/1000000)⟩⟩, ⟨.polynomial 18, [75, 82, 54, 2, 70, 86, 28], ⟨56, true, (38299/250000)⟩⟩, ⟨.polynomial 19, [76, 79, 51, 92, 72, 85, 27], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [92, 67, 62, 15, 86, 78, 28], ⟨37, true, (77063/500000)⟩⟩, ⟨.polynomial 21, [90, 64, 85, 67, 89, 65, 40], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [21, 8, 78, 88, 97, 56, 38], ⟨257, true, (74509/500000)⟩⟩, ⟨.polynomial 23, [77, 48, 70, 1, 76, 49, 30], ⟨479, true, (3911/25000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (3911/25000)⟩, ⟨257, true, (74509/500000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (77063/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (38299/250000)⟩, ⟨367, true, (147991/1000000)⟩, ⟨237, true, (79457/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 50, 67, 87, 5, 64, 41], ⟨157, true, (142807/1000000)⟩⟩, ⟨.polynomial 25, [13, 73, 15, 55, 78, 51, 35], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [72, 52, 62, 8, 70, 56, 32], ⟨567, true, (53797/500000)⟩⟩, ⟨.polynomial 27, [99, 50, 93, 65, 6, 55, 31], ⟨68, true, (63849/500000)⟩⟩, ⟨.polynomial 28, [12, 96, 83], ⟨24, true, (301553/1000000)⟩⟩, ⟨.polynomial 29, [9, 92, 16], ⟨14, true, (181319/500000)⟩⟩, ⟨.polynomial 30, [10, 90, 6], ⟨49, true, (381099/1000000)⟩⟩, ⟨.polynomial 31, [97, 94, 6], ⟨15, true, (328807/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (328807/1000000)⟩, ⟨49, true, (381099/1000000)⟩, ⟨14, true, (181319/500000)⟩, ⟨24, true, (301553/1000000)⟩, ⟨68, true, (63849/500000)⟩, ⟨567, true, (53797/500000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142807/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 83, 75], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 33, [16, 80, 70], ⟨239, true, (172457/500000)⟩⟩, ⟨.polynomial 34, [11, 81, 61], ⟨259, true, (167509/500000)⟩⟩, ⟨.polynomial 35, [29, 83, 61], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [42, 76, 23], ⟨347, false, (161379/250000)⟩⟩, ⟨.polynomial 37, [29, 19, 67], ⟨347, true, (353941/1000000)⟩⟩, ⟨.polynomial 38, [81, 20, 11], ⟨357, true, (69717/200000)⟩⟩, ⟨.polynomial 39, [79, 21, 65], ⟨136, true, (333991/1000000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (333991/1000000)⟩, ⟨357, true, (69717/200000)⟩, ⟨347, true, (353941/1000000)⟩, ⟨347, false, (161379/250000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (167509/500000)⟩, ⟨239, true, (172457/500000)⟩, ⟨235, true, (288863/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, true, (333991/1000000)⟩, ⟨357, true, (69717/200000)⟩, ⟨347, true, (353941/1000000)⟩, ⟨347, false, (161379/250000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (167509/500000)⟩, ⟨239, true, (172457/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (328807/1000000)⟩, ⟨49, true, (381099/1000000)⟩, ⟨14, true, (181319/500000)⟩, ⟨24, true, (301553/1000000)⟩, ⟨68, true, (63849/500000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142807/1000000)⟩, ⟨37, true, (77063/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (38299/250000)⟩, ⟨367, true, (147991/1000000)⟩, ⟨237, true, (79457/500000)⟩, ⟨26, true, (115553/1000000)⟩, ⟨147, true, (137979/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (27967/125000)⟩, ⟨29, true, (103267/1000000)⟩, ⟨158, false, (1284720943/1575025000)⟩, ⟨139, false, (710614381321/1255000000000)⟩, ⟨358, false, (85223/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (711228188719/1568750000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2823573217/15750250000)⟩, ⟨35, true, (164777/250000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 27, 28, 30, 32, 33, 35, 40, 41, 43, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 68, 69, 72, 73, 74, 75, 76, 77, 79, 80, 83, 84, 85, 86, 87, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 105, 106, 108, 110, 112, 113, 115, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 28], ⟨123, true, (30801/200000)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (328807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [45, 67, 77, 22, 81, 35], ⟨126, false, (614057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [46, 68, 78, 23, 29, 35], ⟨269, false, (612597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [47, 69, 79, 24, 2, 3, 35], ⟨136, false, (558639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [48, 70, 80, 25, 15, 71], ⟨146, true, (75109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 71, 81, 26, 15, 70], ⟨469, true, (152843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 72, 82, 27, 80, 12, 56], ⟨569, true, (153849/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (153849/1000000)⟩, ⟨469, true, (152843/1000000)⟩, ⟨146, true, (75109/500000)⟩, ⟨136, false, (558639/1000000)⟩, ⟨269, false, (612597/1000000)⟩, ⟨126, false, (614057/1000000)⟩, ⟨13, true, (328807/1000000)⟩, ⟨123, true, (30801/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 32, 83, 33, 82, 9, 59], ⟨567, true, (121961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [50, 66, 26, 34, 49, 47], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 31, 82, 26, 83, 59, 58], ⟨579, true, (127083/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 25, 83, 85, 22, 78, 77], ⟨247, true, (171179/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 26, 84, 86, 32, 74, 16], ⟨267, true, (31383/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 60, 25, 30, 93, 20, 81], ⟨236, true, (24307/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 3, 83, 88, 89, 66, 7], ⟨467, true, (12679/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [5, 61, 85, 87, 24, 37, 8], ⟨479, true, (40377/250000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (40377/250000)⟩, ⟨467, true, (12679/125000)⟩, ⟨236, true, (24307/200000)⟩, ⟨267, true, (31383/250000)⟩, ⟨247, true, (171179/500000)⟩, ⟨579, true, (127083/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (121961/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 73, 78, 2, 94, 31, 90], ⟨67, true, (100549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [51, 71, 78, 36, 96, 15, 88], ⟨17, true, (30531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [50, 2, 79, 6, 84, 41], ⟨127, true, (55801/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 65, 6, 0, 86, 72, 71], ⟨457, true, (63703/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 66, 7, 1, 84, 42, 13], ⟨479, true, (208201/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 67, 8, 2, 26, 69, 13], ⟨579, true, (140713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [53, 16, 22, 46, 102, 33, 101], ⟨26, true, (172469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [54, 44, 79, 25, 52, 73, 50], ⟨578, false, (322263/500000)⟩⟩]
def state7 : List Endpoint := [⟨578, false, (322263/500000)⟩, ⟨26, true, (172469/1000000)⟩, ⟨579, true, (140713/1000000)⟩, ⟨479, true, (208201/1000000)⟩, ⟨457, true, (63703/500000)⟩, ⟨127, true, (55801/500000)⟩, ⟨17, true, (30531/250000)⟩, ⟨67, true, (100549/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨578, false, (322263/500000)⟩, ⟨26, true, (172469/1000000)⟩, ⟨579, true, (140713/1000000)⟩, ⟨479, true, (208201/1000000)⟩, ⟨457, true, (63703/500000)⟩, ⟨17, true, (30531/250000)⟩, ⟨67, true, (100549/1000000)⟩, ⟨467, true, (12679/125000)⟩, ⟨267, true, (31383/250000)⟩, ⟨247, true, (171179/500000)⟩, ⟨567, true, (121961/1000000)⟩, ⟨146, true, (75109/500000)⟩, ⟨136, false, (558639/1000000)⟩, ⟨269, false, (612597/1000000)⟩, ⟨126, false, (614057/1000000)⟩, ⟨13, true, (328807/1000000)⟩, ⟨136, true, (333991/1000000)⟩, ⟨347, false, (161379/250000)⟩, ⟨239, true, (172457/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨157, true, (142807/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (38299/250000)⟩, ⟨367, true, (147991/1000000)⟩, ⟨237, true, (79457/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (711228188719/1568750000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2823573217/15750250000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 15, 18, 19, 20, 21, 22, 24, 27, 30, 31, 37, 38, 40, 41, 42, 43, 46, 47, 48, 54, 55, 56, 57, 58, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 95, 98, 99, 100, 101, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 7, 24, 28, 52, 47, 21], ⟨156, true, (108263/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [30, 0, 17, 52, 66, 16], ⟨36, true, (286043/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 44, 26, 52, 55, 13], ⟨147, true, (70271/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 43, 46, 13, 22, 28, 63], ⟨236, true, (32693/250000)⟩⟩, ⟨.polynomial 42, [11, 46], ⟨124, true, (350641/500000)⟩⟩, ⟨.polynomial 43, [12, 25], ⟨249, true, (88027/125000)⟩⟩, ⟨.polynomial 44, [13, 48], ⟨134, true, (350641/500000)⟩⟩, ⟨.polynomial 45, [17, 49], ⟨135, true, (721811/1000000)⟩⟩]
def state8 : List Endpoint := [⟨135, true, (721811/1000000)⟩, ⟨134, true, (350641/500000)⟩, ⟨249, true, (88027/125000)⟩, ⟨124, true, (350641/500000)⟩, ⟨236, true, (32693/250000)⟩, ⟨147, true, (70271/500000)⟩, ⟨36, true, (286043/1000000)⟩, ⟨156, true, (108263/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [9, 71, 66], ⟨24, true, (358469/1000000)⟩⟩, ⟨.polynomial 46, [31, 14, 6], ⟨14, true, (15773/40000)⟩⟩, ⟨.polynomial 47, [15, 16, 52], ⟨16, true, (315673/1000000)⟩⟩, ⟨.polynomial 48, [7, 67, 62], ⟨235, true, (79193/250000)⟩⟩, ⟨.polynomial 49, [3, 69, 78, 71, 44], ⟨25, true, (215023/1000000)⟩⟩, ⟨.polynomial 5, [8, 68, 22, 40, 44], ⟨127, true, (899/8000)⟩⟩, ⟨.polynomial 50, [81, 6, 29, 2, 51], ⟨123, true, (9771/50000)⟩⟩, ⟨.polynomial 51, [3, 31, 0, 66, 44], ⟨236, true, (141441/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (141441/1000000)⟩, ⟨123, true, (9771/50000)⟩, ⟨127, true, (899/8000)⟩, ⟨25, true, (215023/1000000)⟩, ⟨235, true, (79193/250000)⟩, ⟨16, true, (315673/1000000)⟩, ⟨14, true, (15773/40000)⟩, ⟨24, true, (358469/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [70, 32, 9, 67, 45], ⟨346, true, (121471/1000000)⟩⟩, ⟨.polynomial 8, [7, 75, 80, 12, 56], ⟨146, true, (77879/500000)⟩⟩, ⟨.polynomial 9, [84, 44, 79, 13, 54], ⟨129, true, (25141/250000)⟩⟩, ⟨.polynomial 11, [12, 63, 68, 66, 48], ⟨149, true, (56861/500000)⟩⟩, ⟨.polynomial 13, [12, 62, 70, 19, 32], ⟨157, true, (15621/100000)⟩⟩, ⟨.polynomial 16, [69, 8, 76, 86, 39, 83, 55], ⟨237, true, (171777/1000000)⟩⟩, ⟨.polynomial 17, [38, 84, 64, 87, 72, 45, 57], ⟨367, true, (6461/40000)⟩⟩, ⟨.polynomial 52, [5, 78, 65, 17, 30, 4, 36], ⟨147, true, (73603/500000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (73603/500000)⟩, ⟨367, true, (6461/40000)⟩, ⟨237, true, (171777/1000000)⟩, ⟨157, true, (15621/100000)⟩, ⟨149, true, (56861/500000)⟩, ⟨129, true, (25141/250000)⟩, ⟨146, true, (77879/500000)⟩, ⟨346, true, (121471/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [14, 75, 13, 78, 87, 16, 61], ⟨146, true, (40727/250000)⟩⟩, ⟨.polynomial 53, [16, 41, 83, 40, 88, 10, 55], ⟨26, true, (96109/500000)⟩⟩, ⟨.polynomial 54, [90, 42, 72, 41, 89, 18, 56], ⟨56, true, (179787/1000000)⟩⟩, ⟨.polynomial 55, [91, 77, 31, 42, 89, 20, 56], ⟨47, true, (5649/40000)⟩⟩, ⟨.polynomial 22, [19, 7, 23, 90, 94, 32, 64], ⟨257, true, (35343/200000)⟩⟩, ⟨.polynomial 25, [9, 37, 10, 36, 23, 71, 61], ⟨679, true, (20529/200000)⟩⟩, ⟨.polynomial 56, [21, 71, 20, 85, 96, 33, 62], ⟨79, true, (20393/200000)⟩⟩, ⟨.polynomial 28, [5, 94, 89], ⟨24, true, (189109/500000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (189109/500000)⟩, ⟨79, true, (20393/200000)⟩, ⟨679, true, (20529/200000)⟩, ⟨257, true, (35343/200000)⟩, ⟨47, true, (5649/40000)⟩, ⟨56, true, (179787/1000000)⟩, ⟨26, true, (96109/500000)⟩, ⟨146, true, (40727/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨24, true, (189109/500000)⟩, ⟨79, true, (20393/200000)⟩, ⟨679, true, (20529/200000)⟩, ⟨257, true, (35343/200000)⟩, ⟨47, true, (5649/40000)⟩, ⟨56, true, (179787/1000000)⟩, ⟨26, true, (96109/500000)⟩, ⟨146, true, (40727/250000)⟩, ⟨147, true, (73603/500000)⟩, ⟨367, true, (6461/40000)⟩, ⟨237, true, (171777/1000000)⟩, ⟨157, true, (15621/100000)⟩, ⟨149, true, (56861/500000)⟩, ⟨129, true, (25141/250000)⟩, ⟨346, true, (121471/1000000)⟩, ⟨236, true, (141441/1000000)⟩, ⟨123, true, (9771/50000)⟩, ⟨127, true, (899/8000)⟩, ⟨135, true, (721811/1000000)⟩, ⟨249, true, (88027/125000)⟩, ⟨124, true, (350641/500000)⟩, ⟨36, true, (286043/1000000)⟩, ⟨579, true, (140713/1000000)⟩, ⟨479, true, (208201/1000000)⟩, ⟨457, true, (63703/500000)⟩, ⟨17, true, (30531/250000)⟩, ⟨467, true, (12679/125000)⟩, ⟨267, true, (31383/250000)⟩, ⟨567, true, (121961/1000000)⟩, ⟨126, false, (614057/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 24, 26, 27, 30, 34, 35, 36, 37, 39, 40, 42, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [4, 1, 23], ⟨49, true, (451391/1000000)⟩⟩, ⟨.polynomial 31, [58, 26, 12], ⟨15, true, (185667/500000)⟩⟩, ⟨.polynomial 57, [59, 3, 24], ⟨59, true, (167839/500000)⟩⟩, ⟨.polynomial 32, [18, 56, 53], ⟨235, true, (327441/1000000)⟩⟩, ⟨.polynomial 34, [7, 56, 26], ⟨259, true, (102607/250000)⟩⟩, ⟨.polynomial 35, [22, 32, 47], ⟨126, true, (330907/1000000)⟩⟩, ⟨.polynomial 37, [20, 15, 32], ⟨347, true, (96107/250000)⟩⟩, ⟨.polynomial 38, [57, 16, 35], ⟨357, true, (188243/500000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (188243/500000)⟩, ⟨347, true, (96107/250000)⟩, ⟨126, true, (330907/1000000)⟩, ⟨259, true, (102607/250000)⟩, ⟨235, true, (327441/1000000)⟩, ⟨59, true, (167839/500000)⟩, ⟨15, true, (185667/500000)⟩, ⟨49, true, (451391/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [57, 17, 50], ⟨136, true, (13901/40000)⟩⟩, ⟨.polynomial 41, [7], ⟨13, true, (185667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [50, 64, 68, 16, 0, 26, 41], ⟨136, false, (109341/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 65, 69, 17, 10, 30], ⟨469, true, (2567/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [52, 66, 70, 18, 9, 7, 56], ⟨569, true, (43157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 27, 71, 34, 11, 31, 59], ⟨156, true, (227981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 28, 72, 35, 71, 6, 38], ⟨567, true, (68557/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 26, 40, 72, 15, 70, 35], ⟨247, true, (361987/1000000)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (361987/1000000)⟩, ⟨567, true, (68557/500000)⟩, ⟨156, true, (227981/1000000)⟩, ⟨569, true, (43157/250000)⟩, ⟨469, true, (2567/15625)⟩, ⟨136, false, (109341/200000)⟩, ⟨13, true, (185667/500000)⟩, ⟨136, true, (13901/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 27, 41, 73, 22, 69, 10], ⟨267, true, (150007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 39, 18, 74, 75, 62, 5], ⟨467, true, (20609/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [52, 65, 70, 28, 78, 8, 74], ⟨17, true, (7961/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [52, 26, 13, 73, 51, 32], ⟨269, false, (152479/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 43, 72, 4, 40, 33], ⟨127, true, (115941/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [50, 63, 4, 0, 76, 67, 66], ⟨457, true, (64311/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 64, 5, 1, 17, 65, 9], ⟨579, true, (156109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 30, 14, 37, 84, 23, 83], ⟨26, true, (206087/1000000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (206087/1000000)⟩, ⟨579, true, (156109/1000000)⟩, ⟨457, true, (64311/500000)⟩, ⟨127, true, (115941/1000000)⟩, ⟨269, false, (152479/250000)⟩, ⟨17, true, (7961/62500)⟩, ⟨467, true, (20609/200000)⟩, ⟨267, true, (150007/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [55, 32, 73, 17, 75, 54], ⟨357, false, (38949/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 11, 16, 75, 84, 15], ⟨36, true, (75183/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [56, 12, 17, 76, 22, 42], ⟨236, true, (150563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [2, 12, 36, 77, 75, 70, 68], ⟨169, true, (33481/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 70, 37, 77, 46, 14], ⟨157, true, (161569/1000000)⟩⟩, ⟨.polynomial 42, [11, 71], ⟨124, true, (140579/200000)⟩⟩, ⟨.polynomial 43, [12, 32], ⟨249, true, (35627/50000)⟩⟩, ⟨.polynomial 44, [13, 73], ⟨134, true, (140579/200000)⟩⟩]
def state15 : List Endpoint := [⟨134, true, (140579/200000)⟩, ⟨249, true, (35627/50000)⟩, ⟨124, true, (140579/200000)⟩, ⟨157, true, (161569/1000000)⟩, ⟨169, true, (33481/250000)⟩, ⟨236, true, (150563/1000000)⟩, ⟨36, true, (75183/250000)⟩, ⟨357, false, (38949/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨134, true, (140579/200000)⟩, ⟨249, true, (35627/50000)⟩, ⟨124, true, (140579/200000)⟩, ⟨157, true, (161569/1000000)⟩, ⟨169, true, (33481/250000)⟩, ⟨236, true, (150563/1000000)⟩, ⟨36, true, (75183/250000)⟩, ⟨26, true, (206087/1000000)⟩, ⟨579, true, (156109/1000000)⟩, ⟨457, true, (64311/500000)⟩, ⟨269, false, (152479/250000)⟩, ⟨17, true, (7961/62500)⟩, ⟨467, true, (20609/200000)⟩, ⟨267, true, (150007/1000000)⟩, ⟨247, true, (361987/1000000)⟩, ⟨567, true, (68557/500000)⟩, ⟨156, true, (227981/1000000)⟩, ⟨136, false, (109341/200000)⟩, ⟨13, true, (185667/500000)⟩, ⟨136, true, (13901/40000)⟩, ⟨47, true, (5649/40000)⟩, ⟨56, true, (179787/1000000)⟩, ⟨146, true, (40727/250000)⟩, ⟨147, true, (73603/500000)⟩, ⟨149, true, (56861/500000)⟩, ⟨129, true, (25141/250000)⟩, ⟨126, false, (614057/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 36, 37, 39, 40, 44, 45, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [15, 38], ⟨135, true, (184241/250000)⟩⟩, ⟨.polynomial 0, [8, 54, 50], ⟨24, true, (392087/1000000)⟩⟩, ⟨.polynomial 46, [22, 13, 25], ⟨14, true, (415807/1000000)⟩⟩, ⟨.polynomial 58, [55, 14, 6], ⟨15, true, (76389/200000)⟩⟩, ⟨.polynomial 48, [9, 52, 49], ⟨235, true, (336563/1000000)⟩⟩, ⟨.polynomial 5, [7, 52, 19, 30, 34], ⟨127, true, (7257/62500)⟩⟩, ⟨.polynomial 50, [62, 5, 24, 1, 40], ⟨123, true, (110391/500000)⟩⟩, ⟨.polynomial 51, [2, 26, 0, 52, 34], ⟨236, true, (156871/1000000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (156871/1000000)⟩, ⟨123, true, (110391/500000)⟩, ⟨127, true, (7257/62500)⟩, ⟨235, true, (336563/1000000)⟩, ⟨15, true, (76389/200000)⟩, ⟨14, true, (415807/1000000)⟩, ⟨24, true, (392087/1000000)⟩, ⟨135, true, (184241/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [54, 27, 8, 53, 35], ⟨346, true, (123549/1000000)⟩⟩, ⟨.polynomial 59, [7, 51, 6, 59, 39], ⟨45, true, (37521/200000)⟩⟩, ⟨.polynomial 9, [65, 34, 61, 12, 43], ⟨129, true, (50429/500000)⟩⟩, ⟨.polynomial 11, [11, 50, 54, 53, 38], ⟨149, true, (113893/1000000)⟩⟩, ⟨.polynomial 13, [11, 50, 56, 28, 29], ⟨157, true, (82073/500000)⟩⟩, ⟨.polynomial 17, [32, 65, 51, 67, 57, 34, 45], ⟨367, true, (8359/50000)⟩⟩, ⟨.polynomial 52, [36, 61, 52, 15, 26, 3, 24], ⟨147, true, (2352/15625)⟩⟩, ⟨.polynomial 53, [13, 34, 64, 33, 68, 8, 43], ⟨26, true, (109143/500000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (109143/500000)⟩, ⟨147, true, (2352/15625)⟩, ⟨367, true, (8359/50000)⟩, ⟨157, true, (82073/500000)⟩, ⟨149, true, (113893/1000000)⟩, ⟨129, true, (50429/500000)⟩, ⟨45, true, (37521/200000)⟩, ⟨346, true, (123549/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [6, 35, 57, 34, 69, 15, 44], ⟨56, true, (191979/1000000)⟩⟩, ⟨.polynomial 55, [7, 61, 26, 35, 69, 17, 44], ⟨47, true, (148977/1000000)⟩⟩, ⟨.polynomial 60, [1, 62, 33, 36, 70, 37, 45], ⟨67, true, (115333/1000000)⟩⟩, ⟨.polynomial 61, [18, 72, 15, 10, 37, 60, 53], ⟨146, true, (171433/1000000)⟩⟩, ⟨.polynomial 22, [18, 7, 22, 72, 75, 29, 53], ⟨257, true, (188171/1000000)⟩⟩, ⟨.polynomial 23, [35, 25, 68, 1, 22, 59, 47], ⟨479, true, (212827/1000000)⟩⟩, ⟨.polynomial 25, [10, 35, 11, 34, 23, 60, 52], ⟨679, true, (106953/1000000)⟩⟩, ⟨.polynomial 56, [21, 60, 20, 70, 78, 1, 53], ⟨79, true, (108303/1000000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (108303/1000000)⟩, ⟨679, true, (106953/1000000)⟩, ⟨479, true, (212827/1000000)⟩, ⟨257, true, (188171/1000000)⟩, ⟨146, true, (171433/1000000)⟩, ⟨67, true, (115333/1000000)⟩, ⟨47, true, (148977/1000000)⟩, ⟨56, true, (191979/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [8, 77, 73], ⟨24, true, (202143/500000)⟩⟩, ⟨.polynomial 31, [77, 36, 12], ⟨15, true, (192261/500000)⟩⟩, ⟨.polynomial 57, [78, 2, 34], ⟨59, true, (89353/250000)⟩⟩, ⟨.polynomial 62, [38, 8, 65], ⟨16, true, (335709/1000000)⟩⟩, ⟨.polynomial 32, [20, 76, 73], ⟨235, true, (342871/1000000)⟩⟩, ⟨.polynomial 63, [59, 78, 9], ⟨126, false, (306031/500000)⟩⟩, ⟨.polynomial 34, [9, 77, 38], ⟨259, true, (2733/6250)⟩⟩, ⟨.polynomial 35, [25, 44, 69], ⟨126, true, (359119/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (359119/1000000)⟩, ⟨259, true, (2733/6250)⟩, ⟨126, false, (306031/500000)⟩, ⟨235, true, (342871/1000000)⟩, ⟨16, true, (335709/1000000)⟩, ⟨59, true, (89353/250000)⟩, ⟨15, true, (192261/500000)⟩, ⟨24, true, (202143/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨126, true, (359119/1000000)⟩, ⟨259, true, (2733/6250)⟩, ⟨126, false, (306031/500000)⟩, ⟨235, true, (342871/1000000)⟩, ⟨16, true, (335709/1000000)⟩, ⟨59, true, (89353/250000)⟩, ⟨15, true, (192261/500000)⟩, ⟨24, true, (202143/500000)⟩, ⟨679, true, (106953/1000000)⟩, ⟨479, true, (212827/1000000)⟩, ⟨146, true, (171433/1000000)⟩, ⟨47, true, (148977/1000000)⟩, ⟨56, true, (191979/1000000)⟩, ⟨26, true, (109143/500000)⟩, ⟨147, true, (2352/15625)⟩, ⟨367, true, (8359/50000)⟩, ⟨157, true, (82073/500000)⟩, ⟨149, true, (113893/1000000)⟩, ⟨129, true, (50429/500000)⟩, ⟨346, true, (123549/1000000)⟩, ⟨123, true, (110391/500000)⟩, ⟨135, true, (184241/250000)⟩, ⟨124, true, (140579/200000)⟩, ⟨36, true, (75183/250000)⟩, ⟨457, true, (64311/500000)⟩, ⟨17, true, (7961/62500)⟩, ⟨567, true, (68557/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 31, 34, 38, 41, 43, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [27, 44, 16], ⟨357, false, (619349/1000000)⟩⟩, ⟨.polynomial 38, [46, 16, 27], ⟨357, true, (198647/500000)⟩⟩, ⟨.polynomial 39, [46, 17, 40], ⟨136, true, (17659/50000)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (192261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [40, 53, 57, 17, 0, 24, 32], ⟨136, false, (21649/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [41, 54, 58, 18, 10, 6, 45], ⟨569, true, (35907/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 25, 59, 29, 12, 27, 48], ⟨156, true, (232311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [42, 26, 60, 30, 59, 5, 31], ⟨567, true, (140533/1000000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (140533/1000000)⟩, ⟨156, true, (232311/1000000)⟩, ⟨569, true, (35907/200000)⟩, ⟨136, false, (21649/40000)⟩, ⟨13, true, (192261/500000)⟩, ⟨136, true, (17659/50000)⟩, ⟨357, true, (198647/500000)⟩, ⟨357, false, (619349/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 24, 33, 60, 15, 58, 30], ⟨247, true, (369891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 25, 34, 61, 22, 57, 9], ⟨267, true, (161659/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 26, 35, 62, 63, 51, 20], ⟨467, true, (26013/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [41, 21, 11, 60, 40, 29], ⟨269, false, (7517/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [41, 21, 59, 3, 34, 30], ⟨127, true, (117143/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 51, 3, 0, 63, 55, 54], ⟨457, true, (129319/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 52, 4, 1, 15, 53, 8], ⟨579, true, (161873/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 23, 62, 5, 70, 19, 66], ⟨17, true, (65267/500000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (65267/500000)⟩, ⟨579, true, (161873/1000000)⟩, ⟨457, true, (129319/1000000)⟩, ⟨127, true, (117143/1000000)⟩, ⟨269, false, (7517/12500)⟩, ⟨467, true, (26013/250000)⟩, ⟨267, true, (161659/1000000)⟩, ⟨247, true, (369891/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 26, 13, 35, 72, 23, 71], ⟨26, true, (218431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 10, 14, 62, 71, 13], ⟨36, true, (19149/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [45, 11, 15, 63, 21, 38], ⟨236, true, (10099/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [18, 11, 34, 64, 62, 58, 56], ⟨169, true, (33801/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 58, 35, 64, 41, 13], ⟨157, true, (20819/125000)⟩⟩, ⟨.polynomial 42, [10, 59], ⟨124, true, (351951/500000)⟩⟩, ⟨.polynomial 43, [11, 30], ⟨249, true, (143571/200000)⟩⟩, ⟨.polynomial 44, [12, 61], ⟨134, true, (351951/500000)⟩⟩]
def state22 : List Endpoint := [⟨134, true, (351951/500000)⟩, ⟨249, true, (143571/200000)⟩, ⟨124, true, (351951/500000)⟩, ⟨157, true, (20819/125000)⟩, ⟨169, true, (33801/250000)⟩, ⟨236, true, (10099/62500)⟩, ⟨36, true, (19149/62500)⟩, ⟨26, true, (218431/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [16, 62], ⟨135, true, (740383/1000000)⟩⟩, ⟨.polynomial 0, [8, 78, 74], ⟨24, true, (404431/1000000)⟩⟩, ⟨.polynomial 46, [37, 10, 40], ⟨14, true, (430039/1000000)⟩⟩, ⟨.polynomial 58, [79, 11, 6], ⟨15, true, (195043/500000)⟩⟩, ⟨.polynomial 48, [9, 76, 73], ⟨235, true, (5431/15625)⟩⟩, ⟨.polynomial 5, [7, 76, 20, 47, 58], ⟨127, true, (469/4000)⟩⟩, ⟨.polynomial 50, [86, 5, 26, 1, 64], ⟨123, true, (57761/250000)⟩⟩, ⟨.polynomial 51, [2, 28, 0, 76, 58], ⟨236, true, (41143/250000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (41143/250000)⟩, ⟨123, true, (57761/250000)⟩, ⟨127, true, (469/4000)⟩, ⟨235, true, (5431/15625)⟩, ⟨15, true, (195043/500000)⟩, ⟨14, true, (430039/1000000)⟩, ⟨24, true, (404431/1000000)⟩, ⟨135, true, (740383/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [78, 29, 8, 77, 59], ⟨346, true, (124453/1000000)⟩⟩, ⟨.polynomial 59, [7, 75, 6, 83, 63], ⟨45, true, (1551/8000)⟩⟩, ⟨.polynomial 9, [89, 51, 85, 12, 67], ⟨129, true, (25251/250000)⟩⟩, ⟨.polynomial 11, [11, 74, 78, 77, 62], ⟨149, true, (57/500)⟩⟩, ⟨.polynomial 13, [11, 74, 80, 29, 31], ⟨157, true, (8357/50000)⟩⟩, ⟨.polynomial 17, [34, 89, 75, 91, 81, 49, 69], ⟨367, true, (84847/500000)⟩⟩, ⟨.polynomial 52, [48, 85, 76, 15, 27, 3, 26], ⟨147, true, (38751/250000)⟩⟩, ⟨.polynomial 53, [13, 36, 88, 35, 92, 8, 67], ⟨26, true, (114139/500000)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (114139/500000)⟩, ⟨147, true, (38751/250000)⟩, ⟨367, true, (84847/500000)⟩, ⟨157, true, (8357/50000)⟩, ⟨149, true, (57/500)⟩, ⟨129, true, (25251/250000)⟩, ⟨45, true, (1551/8000)⟩, ⟨346, true, (124453/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨26, true, (114139/500000)⟩, ⟨147, true, (38751/250000)⟩, ⟨367, true, (84847/500000)⟩, ⟨157, true, (8357/50000)⟩, ⟨149, true, (57/500)⟩, ⟨129, true, (25251/250000)⟩, ⟨45, true, (1551/8000)⟩, ⟨346, true, (124453/1000000)⟩, ⟨236, true, (41143/250000)⟩, ⟨123, true, (57761/250000)⟩, ⟨127, true, (469/4000)⟩, ⟨15, true, (195043/500000)⟩, ⟨14, true, (430039/1000000)⟩, ⟨24, true, (404431/1000000)⟩, ⟨135, true, (740383/1000000)⟩, ⟨134, true, (351951/500000)⟩, ⟨249, true, (143571/200000)⟩, ⟨124, true, (351951/500000)⟩, ⟨169, true, (33801/250000)⟩, ⟨36, true, (19149/62500)⟩, ⟨17, true, (65267/500000)⟩, ⟨579, true, (161873/1000000)⟩, ⟨457, true, (129319/1000000)⟩, ⟨467, true, (26013/250000)⟩, ⟨267, true, (161659/1000000)⟩, ⟨247, true, (369891/1000000)⟩, ⟨567, true, (140533/1000000)⟩, ⟨13, true, (192261/500000)⟩, ⟨136, true, (17659/50000)⟩, ⟨126, false, (306031/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 29, 30, 31, 32, 36, 37, 42, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 54, [6, 28, 44, 27, 56, 14, 31], ⟨56, true, (98739/500000)⟩⟩, ⟨.polynomial 55, [7, 48, 23, 28, 56, 16, 31], ⟨47, true, (151991/1000000)⟩⟩, ⟨.polynomial 60, [1, 49, 28, 29, 57, 30, 32], ⟨67, true, (120079/1000000)⟩⟩, ⟨.polynomial 61, [17, 59, 14, 10, 30, 47, 40], ⟨146, true, (34949/200000)⟩⟩, ⟨.polynomial 22, [17, 7, 21, 59, 62, 26, 40], ⟨257, true, (4817/25000)⟩⟩, ⟨.polynomial 23, [30, 23, 55, 1, 21, 46, 34], ⟨479, true, (43467/200000)⟩⟩, ⟨.polynomial 25, [10, 30, 11, 29, 22, 47, 39], ⟨679, true, (1706/15625)⟩⟩, ⟨.polynomial 56, [20, 47, 19, 57, 65, 1, 40], ⟨79, true, (111601/1000000)⟩⟩]
def state25 : List Endpoint := [⟨79, true, (111601/1000000)⟩, ⟨679, true, (1706/15625)⟩, ⟨479, true, (43467/200000)⟩, ⟨257, true, (4817/25000)⟩, ⟨146, true, (34949/200000)⟩, ⟨67, true, (120079/1000000)⟩, ⟨47, true, (151991/1000000)⟩, ⟨56, true, (98739/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [8, 64, 60], ⟨24, true, (207139/500000)⟩⟩, ⟨.polynomial 31, [64, 29, 12], ⟨15, true, (195337/500000)⟩⟩, ⟨.polynomial 57, [65, 2, 31], ⟨59, true, (183237/500000)⟩⟩, ⟨.polynomial 62, [31, 8, 52], ⟨16, true, (343613/1000000)⟩⟩, ⟨.polynomial 32, [20, 63, 60], ⟨235, true, (87643/250000)⟩⟩, ⟨.polynomial 63, [46, 65, 9], ⟨126, false, (487/800)⟩⟩, ⟨.polynomial 34, [9, 64, 35], ⟨259, true, (447553/1000000)⟩⟩, ⟨.polynomial 35, [25, 39, 56], ⟨126, true, (371909/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (371909/1000000)⟩, ⟨259, true, (447553/1000000)⟩, ⟨126, false, (487/800)⟩, ⟨235, true, (87643/250000)⟩, ⟨16, true, (343613/1000000)⟩, ⟨59, true, (183237/500000)⟩, ⟨15, true, (195337/500000)⟩, ⟨24, true, (207139/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [47, 63, 17], ⟨347, false, (628491/1000000)⟩⟩, ⟨.polynomial 37, [24, 19, 40], ⟨347, true, (398199/1000000)⟩⟩, ⟨.polynomial 38, [66, 20, 44], ⟨357, true, (403227/1000000)⟩⟩, ⟨.polynomial 39, [66, 21, 60], ⟨136, true, (177847/500000)⟩⟩, ⟨.polynomial 41, [10], ⟨13, true, (195337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [60, 73, 77, 21, 0, 30, 52], ⟨136, false, (538891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 74, 78, 22, 11, 7, 65], ⟨569, true, (45571/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [61, 30, 79, 42, 78, 4, 45], ⟨567, true, (141711/1000000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (141711/1000000)⟩, ⟨569, true, (45571/250000)⟩, ⟨136, false, (538891/1000000)⟩, ⟨13, true, (195337/500000)⟩, ⟨136, true, (177847/500000)⟩, ⟨357, true, (403227/1000000)⟩, ⟨347, true, (398199/1000000)⟩, ⟨347, false, (628491/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 27, 44, 79, 24, 75, 8], ⟨267, true, (1041/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 28, 45, 80, 81, 69, 21], ⟨467, true, (52259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 47, 18, 81, 17, 79, 42], ⟨247, true, (187009/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 23, 11, 79, 59, 32], ⟨269, false, (598033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [60, 22, 78, 1, 45, 33], ⟨127, true, (117787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [61, 23, 79, 2, 61], ⟨479, false, (409477/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 71, 5, 1, 83, 75, 74], ⟨457, true, (64881/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 72, 6, 2, 16, 73, 8], ⟨579, true, (164441/1000000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (164441/1000000)⟩, ⟨457, true, (64881/500000)⟩, ⟨479, false, (409477/1000000)⟩, ⟨127, true, (117787/1000000)⟩, ⟨269, false, (598033/1000000)⟩, ⟨247, true, (187009/500000)⟩, ⟨467, true, (52259/500000)⟩, ⟨267, true, (1041/6250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨579, true, (164441/1000000)⟩, ⟨457, true, (64881/500000)⟩, ⟨479, false, (409477/1000000)⟩, ⟨269, false, (598033/1000000)⟩, ⟨247, true, (187009/500000)⟩, ⟨467, true, (52259/500000)⟩, ⟨267, true, (1041/6250)⟩, ⟨567, true, (141711/1000000)⟩, ⟨136, false, (538891/1000000)⟩, ⟨13, true, (195337/500000)⟩, ⟨136, true, (177847/500000)⟩, ⟨347, true, (398199/1000000)⟩, ⟨347, false, (628491/1000000)⟩, ⟨126, false, (487/800)⟩, ⟨235, true, (87643/250000)⟩, ⟨16, true, (343613/1000000)⟩, ⟨24, true, (207139/500000)⟩, ⟨679, true, (1706/15625)⟩, ⟨146, true, (34949/200000)⟩, ⟨47, true, (151991/1000000)⟩, ⟨56, true, (98739/500000)⟩, ⟨147, true, (38751/250000)⟩, ⟨367, true, (84847/500000)⟩, ⟨157, true, (8357/50000)⟩, ⟨149, true, (57/500)⟩, ⟨346, true, (124453/1000000)⟩, ⟨123, true, (57761/250000)⟩, ⟨135, true, (740383/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 18, 19, 20, 23, 25, 28, 30, 31, 33, 34, 35, 36, 39, 41, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 17, 48, 6, 56, 15, 52], ⟨17, true, (32993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [30, 22, 46, 12, 48, 29], ⟨357, false, (307693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 7, 24, 27, 29, 45, 25], ⟨156, true, (58683/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 0, 13, 49, 58, 12], ⟨36, true, (308927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [32, 1, 14, 50, 18, 30], ⟨236, true, (83391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 27, 51, 49, 45, 43], ⟨169, true, (16979/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 45, 28, 51, 33, 3], ⟨157, true, (84141/500000)⟩⟩, ⟨.polynomial 42, [12, 46], ⟨124, true, (44023/62500)⟩⟩]
def state29 : List Endpoint := [⟨124, true, (44023/62500)⟩, ⟨157, true, (84141/500000)⟩, ⟨169, true, (16979/125000)⟩, ⟨236, true, (83391/500000)⟩, ⟨36, true, (308927/1000000)⟩, ⟨156, true, (58683/250000)⟩, ⟨357, false, (307693/500000)⟩, ⟨17, true, (32993/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [13, 25], ⟨249, true, (90069/125000)⟩⟩, ⟨.polynomial 44, [14, 48], ⟨134, true, (44023/62500)⟩⟩, ⟨.polynomial 45, [17, 49], ⟨135, true, (741561/1000000)⟩⟩, ⟨.polynomial 46, [30, 10, 32], ⟨14, true, (438967/1000000)⟩⟩, ⟨.polynomial 58, [65, 11, 5], ⟨15, true, (196627/500000)⟩⟩, ⟨.polynomial 48, [8, 62, 59], ⟨235, true, (176391/500000)⟩⟩, ⟨.polynomial 50, [71, 3, 23, 0, 49], ⟨123, true, (117963/500000)⟩⟩, ⟨.polynomial 51, [1, 25, 0, 61, 43], ⟨236, true, (42049/250000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (42049/250000)⟩, ⟨123, true, (117963/500000)⟩, ⟨235, true, (176391/500000)⟩, ⟨15, true, (196627/500000)⟩, ⟨14, true, (438967/1000000)⟩, ⟨135, true, (741561/1000000)⟩, ⟨134, true, (44023/62500)⟩, ⟨249, true, (90069/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [63, 26, 6, 62, 44], ⟨346, true, (124857/1000000)⟩⟩, ⟨.polynomial 59, [33, 60, 5, 68, 48], ⟨45, true, (24763/125000)⟩⟩, ⟨.polynomial 9, [74, 42, 70, 10, 52], ⟨129, true, (50537/500000)⟩⟩, ⟨.polynomial 11, [9, 59, 63, 62, 47], ⟨149, true, (2281/20000)⟩⟩, ⟨.polynomial 13, [9, 59, 65, 17, 28], ⟨157, true, (33697/200000)⟩⟩, ⟨.polynomial 65, [25, 59, 69, 42, 23], ⟨127, true, (2403/20000)⟩⟩, ⟨.polynomial 17, [32, 75, 61, 77, 67, 42, 55], ⟨367, true, (170823/1000000)⟩⟩, ⟨.polynomial 52, [41, 71, 62, 14, 28, 4, 26], ⟨147, true, (39223/250000)⟩⟩]
def state31 : List Endpoint := [⟨147, true, (39223/250000)⟩, ⟨367, true, (170823/1000000)⟩, ⟨127, true, (2403/20000)⟩, ⟨157, true, (33697/200000)⟩, ⟨149, true, (2281/20000)⟩, ⟨129, true, (50537/500000)⟩, ⟨45, true, (24763/125000)⟩, ⟨346, true, (124857/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 53, [40, 34, 74, 33, 78, 9, 53], ⟨26, true, (46921/200000)⟩⟩, ⟨.polynomial 54, [7, 35, 67, 34, 79, 14, 54], ⟨56, true, (12533/62500)⟩⟩, ⟨.polynomial 55, [8, 71, 27, 35, 79, 16, 54], ⟨47, true, (76797/500000)⟩⟩, ⟨.polynomial 60, [1, 72, 34, 36, 80, 37, 55], ⟨67, true, (122181/1000000)⟩⟩, ⟨.polynomial 61, [17, 82, 15, 11, 37, 70, 63], ⟨146, true, (88077/500000)⟩⟩, ⟨.polynomial 22, [45, 8, 21, 82, 85, 30, 63], ⟨257, true, (97859/500000)⟩⟩, ⟨.polynomial 23, [34, 24, 78, 1, 21, 69, 43], ⟨479, true, (220447/1000000)⟩⟩, ⟨.polynomial 25, [11, 37, 12, 36, 22, 70, 62], ⟨679, true, (110179/1000000)⟩⟩]
def state32 : List Endpoint := [⟨679, true, (110179/1000000)⟩, ⟨479, true, (220447/1000000)⟩, ⟨257, true, (97859/500000)⟩, ⟨146, true, (88077/500000)⟩, ⟨67, true, (122181/1000000)⟩, ⟨47, true, (76797/500000)⟩, ⟨56, true, (12533/62500)⟩, ⟨26, true, (46921/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨679, true, (110179/1000000)⟩, ⟨479, true, (220447/1000000)⟩, ⟨257, true, (97859/500000)⟩, ⟨146, true, (88077/500000)⟩, ⟨67, true, (122181/1000000)⟩, ⟨47, true, (76797/500000)⟩, ⟨56, true, (12533/62500)⟩, ⟨26, true, (46921/200000)⟩, ⟨147, true, (39223/250000)⟩, ⟨367, true, (170823/1000000)⟩, ⟨127, true, (2403/20000)⟩, ⟨157, true, (33697/200000)⟩, ⟨149, true, (2281/20000)⟩, ⟨129, true, (50537/500000)⟩, ⟨346, true, (124857/1000000)⟩, ⟨236, true, (42049/250000)⟩, ⟨123, true, (117963/500000)⟩, ⟨14, true, (438967/1000000)⟩, ⟨135, true, (741561/1000000)⟩, ⟨249, true, (90069/125000)⟩, ⟨36, true, (308927/1000000)⟩, ⟨17, true, (32993/250000)⟩, ⟨579, true, (164441/1000000)⟩, ⟨457, true, (64881/500000)⟩, ⟨467, true, (52259/500000)⟩, ⟨267, true, (1041/6250)⟩, ⟨567, true, (141711/1000000)⟩, ⟨24, true, (207139/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 28, 31, 32, 33, 37, 38, 39, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [27, 38, 17, 48, 56, 1, 31], ⟨79, true, (113923/1000000)⟩⟩, ⟨.polynomial 28, [8, 55, 51], ⟨24, true, (84121/200000)⟩⟩, ⟨.polynomial 31, [55, 23, 13], ⟨15, true, (393457/1000000)⟩⟩, ⟨.polynomial 57, [56, 2, 25], ⟨59, true, (92841/250000)⟩⟩, ⟨.polynomial 62, [25, 8, 43], ⟨16, true, (347153/1000000)⟩⟩, ⟨.polynomial 32, [20, 54, 51], ⟨235, true, (88549/250000)⟩⟩, ⟨.polynomial 63, [37, 56, 9], ⟨126, false, (607341/1000000)⟩⟩, ⟨.polynomial 34, [9, 55, 29], ⟨259, true, (453159/1000000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (453159/1000000)⟩, ⟨126, false, (607341/1000000)⟩, ⟨235, true, (88549/250000)⟩, ⟨16, true, (347153/1000000)⟩, ⟨59, true, (92841/250000)⟩, ⟨15, true, (393457/1000000)⟩, ⟨24, true, (84121/200000)⟩, ⟨79, true, (113923/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [18, 33, 47], ⟨126, true, (37971/100000)⟩⟩, ⟨.polynomial 36, [38, 54, 17], ⟨347, false, (626603/1000000)⟩⟩, ⟨.polynomial 37, [24, 19, 34], ⟨347, true, (200099/500000)⟩⟩, ⟨.polynomial 38, [57, 20, 37], ⟨357, true, (202767/500000)⟩⟩, ⟨.polynomial 39, [57, 21, 51], ⟨136, true, (356823/1000000)⟩⟩, ⟨.polynomial 41, [10], ⟨13, true, (393457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [51, 64, 68, 21, 0, 30, 43], ⟨136, false, (537801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [52, 65, 69, 22, 11, 7, 56], ⟨569, true, (5743/31250)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (5743/31250)⟩, ⟨136, false, (537801/1000000)⟩, ⟨13, true, (393457/1000000)⟩, ⟨136, true, (356823/1000000)⟩, ⟨357, true, (202767/500000)⟩, ⟨347, true, (200099/500000)⟩, ⟨347, false, (626603/1000000)⟩, ⟨126, true, (37971/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 30, 70, 36, 69, 4, 39], ⟨567, true, (142251/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 28, 38, 70, 24, 66, 8], ⟨267, true, (3391/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 29, 39, 71, 72, 60, 21], ⟨467, true, (104717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [51, 41, 18, 72, 17, 70, 38], ⟨247, true, (376501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [51, 23, 11, 70, 50, 33], ⟨269, false, (74577/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [51, 22, 69, 1, 51], ⟨479, false, (203497/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 61, 4, 32, 73, 65, 64], ⟨457, true, (129997/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 62, 5, 33, 15, 63, 7], ⟨579, true, (41527/250000)⟩⟩]
def state35 : List Endpoint := [⟨579, true, (41527/250000)⟩, ⟨457, true, (129997/1000000)⟩, ⟨479, false, (203497/500000)⟩, ⟨269, false, (74577/125000)⟩, ⟨247, true, (376501/1000000)⟩, ⟨467, true, (104717/1000000)⟩, ⟨267, true, (3391/20000)⟩, ⟨567, true, (142251/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 24, 72, 6, 80, 19, 76], ⟨17, true, (132617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [54, 33, 70, 14, 72, 53], ⟨357, false, (306749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 35, 40, 44, 69, 37], ⟨156, true, (58939/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 0, 14, 73, 82, 13], ⟨36, true, (38759/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [56, 1, 15, 74, 22, 44], ⟨236, true, (84613/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 38, 75, 73, 69, 67], ⟨169, true, (136127/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 69, 39, 75, 48, 3], ⟨157, true, (169003/1000000)⟩⟩, ⟨.polynomial 42, [12, 70], ⟨124, true, (704567/1000000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (704567/1000000)⟩, ⟨157, true, (169003/1000000)⟩, ⟨169, true, (136127/1000000)⟩, ⟨236, true, (84613/500000)⟩, ⟨36, true, (38759/125000)⟩, ⟨156, true, (58939/250000)⟩, ⟨357, false, (306749/500000)⟩, ⟨17, true, (132617/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨124, true, (704567/1000000)⟩, ⟨157, true, (169003/1000000)⟩, ⟨169, true, (136127/1000000)⟩, ⟨236, true, (84613/500000)⟩, ⟨36, true, (38759/125000)⟩, ⟨156, true, (58939/250000)⟩, ⟨17, true, (132617/1000000)⟩, ⟨579, true, (41527/250000)⟩, ⟨457, true, (129997/1000000)⟩, ⟨479, false, (203497/500000)⟩, ⟨269, false, (74577/125000)⟩, ⟨247, true, (376501/1000000)⟩, ⟨467, true, (104717/1000000)⟩, ⟨267, true, (3391/20000)⟩, ⟨567, true, (142251/1000000)⟩, ⟨136, false, (537801/1000000)⟩, ⟨13, true, (393457/1000000)⟩, ⟨136, true, (356823/1000000)⟩, ⟨126, false, (607341/1000000)⟩, ⟨24, true, (84121/200000)⟩, ⟨679, true, (110179/1000000)⟩, ⟨146, true, (88077/500000)⟩, ⟨47, true, (76797/500000)⟩, ⟨56, true, (12533/62500)⟩, ⟨147, true, (39223/250000)⟩, ⟨149, true, (2281/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 25, 30, 32, 35, 37, 38, 40, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [12, 20], ⟨249, true, (360873/500000)⟩⟩, ⟨.polynomial 44, [13, 38], ⟨134, true, (704567/1000000)⟩⟩, ⟨.polynomial 45, [16, 39], ⟨135, true, (742101/1000000)⟩⟩, ⟨.polynomial 46, [25, 9, 27], ⟨14, true, (443103/1000000)⟩⟩, ⟨.polynomial 58, [55, 10, 5], ⟨15, true, (19731/50000)⟩⟩, ⟨.polynomial 48, [8, 52, 49], ⟨235, true, (177613/500000)⟩⟩, ⟨.polynomial 50, [61, 3, 22, 0, 39], ⟨123, true, (1191/5000)⟩⟩, ⟨.polynomial 51, [1, 24, 0, 51, 33], ⟨236, true, (169887/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (169887/1000000)⟩, ⟨123, true, (1191/5000)⟩, ⟨235, true, (177613/500000)⟩, ⟨15, true, (19731/50000)⟩, ⟨14, true, (443103/1000000)⟩, ⟨135, true, (742101/1000000)⟩, ⟨134, true, (704567/1000000)⟩, ⟨249, true, (360873/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 7, [53, 25, 6, 52, 34], ⟨346, true, (125037/1000000)⟩⟩, ⟨.polynomial 59, [28, 50, 5, 58, 38], ⟨45, true, (25039/125000)⟩⟩, ⟨.polynomial 9, [64, 35, 60, 10, 42], ⟨129, true, (20221/200000)⟩⟩, ⟨.polynomial 11, [9, 49, 53, 52, 37], ⟨149, true, (114071/1000000)⟩⟩, ⟨.polynomial 13, [9, 49, 55, 17, 27], ⟨157, true, (169097/1000000)⟩⟩, ⟨.polynomial 65, [24, 49, 59, 37, 22], ⟨127, true, (60941/500000)⟩⟩, ⟨.polynomial 17, [31, 65, 51, 67, 57, 37, 45], ⟨367, true, (42853/250000)⟩⟩, ⟨.polynomial 52, [36, 61, 52, 14, 27, 4, 25], ⟨147, true, (157709/1000000)⟩⟩]
def state38 : List Endpoint := [⟨147, true, (157709/1000000)⟩, ⟨367, true, (42853/250000)⟩, ⟨127, true, (60941/500000)⟩, ⟨157, true, (169097/1000000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨129, true, (20221/200000)⟩, ⟨45, true, (25039/125000)⟩, ⟨346, true, (125037/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [35, 33, 64, 32, 68, 9, 43], ⟨26, true, (238251/1000000)⟩⟩, ⟨.polynomial 54, [7, 34, 57, 33, 69, 14, 44], ⟨56, true, (40407/200000)⟩⟩, ⟨.polynomial 55, [8, 61, 26, 34, 69, 16, 44], ⟨47, true, (154367/1000000)⟩⟩, ⟨.polynomial 60, [1, 62, 33, 35, 70, 36, 45], ⟨67, true, (123153/1000000)⟩⟩, ⟨.polynomial 61, [17, 72, 15, 11, 36, 60, 53], ⟨146, true, (88391/500000)⟩⟩, ⟨.polynomial 22, [40, 8, 21, 72, 75, 29, 53], ⟨257, true, (197529/1000000)⟩⟩, ⟨.polynomial 23, [33, 24, 68, 1, 21, 59, 40], ⟨479, true, (8879/40000)⟩⟩, ⟨.polynomial 25, [11, 36, 12, 35, 22, 60, 52], ⟨679, true, (4429/40000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (4429/40000)⟩, ⟨479, true, (8879/40000)⟩, ⟨257, true, (197529/1000000)⟩, ⟨146, true, (88391/500000)⟩, ⟨67, true, (123153/1000000)⟩, ⟨47, true, (154367/1000000)⟩, ⟨56, true, (40407/200000)⟩, ⟨26, true, (238251/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [43, 60, 20, 70, 78, 1, 53], ⟨79, true, (23039/200000)⟩⟩, ⟨.polynomial 28, [8, 77, 73], ⟨24, true, (424251/1000000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (491537/1000000)⟩⟩, ⟨.polynomial 31, [78, 33, 14], ⟨15, true, (197357/500000)⟩⟩, ⟨.polynomial 57, [79, 3, 35], ⟨59, true, (374303/1000000)⟩⟩, ⟨.polynomial 62, [35, 9, 66], ⟨16, true, (34877/100000)⟩⟩, ⟨.polynomial 32, [22, 77, 74], ⟨235, true, (355887/1000000)⟩⟩, ⟨.polynomial 63, [60, 79, 10], ⟨126, false, (606713/1000000)⟩⟩]
def state40 : List Endpoint := [⟨126, false, (606713/1000000)⟩, ⟨235, true, (355887/1000000)⟩, ⟨16, true, (34877/100000)⟩, ⟨59, true, (374303/1000000)⟩, ⟨15, true, (197357/500000)⟩, ⟨49, true, (491537/1000000)⟩, ⟨24, true, (424251/1000000)⟩, ⟨79, true, (23039/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [10, 78, 39], ⟨259, true, (456637/1000000)⟩⟩, ⟨.polynomial 35, [19, 46, 70], ⟨126, true, (24027/62500)⟩⟩, ⟨.polynomial 36, [61, 77, 18], ⟨347, false, (312893/500000)⟩⟩, ⟨.polynomial 37, [26, 20, 47], ⟨347, true, (200583/500000)⟩⟩, ⟨.polynomial 38, [80, 21, 50], ⟨357, true, (406663/1000000)⟩⟩, ⟨.polynomial 39, [80, 22, 74], ⟨136, true, (89353/250000)⟩⟩, ⟨.polynomial 41, [10], ⟨13, true, (197357/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 87, 91, 22, 0, 32, 66], ⟨136, false, (537299/1000000)⟩⟩]
def state41 : List Endpoint := [⟨136, false, (537299/1000000)⟩, ⟨13, true, (197357/500000)⟩, ⟨136, true, (89353/250000)⟩, ⟨357, true, (406663/1000000)⟩, ⟨347, true, (200583/500000)⟩, ⟨347, false, (312893/500000)⟩, ⟨126, true, (24027/62500)⟩, ⟨259, true, (456637/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 88, 92, 23, 11, 7, 79], ⟨569, true, (11543/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 32, 93, 45, 92, 4, 49], ⟨567, true, (142519/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 29, 48, 93, 25, 89, 8], ⟨267, true, (171281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 30, 49, 94, 95, 83, 22], ⟨467, true, (20961/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 51, 19, 95, 18, 93, 43], ⟨247, true, (75589/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [74, 24, 11, 93, 73, 34], ⟨269, false, (119197/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [74, 23, 92, 1, 74], ⟨479, false, (8111/20000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 84, 4, 33, 96, 88, 87], ⟨457, true, (130123/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (130123/1000000)⟩, ⟨479, false, (8111/20000)⟩, ⟨269, false, (119197/200000)⟩, ⟨247, true, (75589/200000)⟩, ⟨467, true, (20961/200000)⟩, ⟨267, true, (171281/1000000)⟩, ⟨567, true, (142519/1000000)⟩, ⟨569, true, (11543/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨457, true, (130123/1000000)⟩, ⟨479, false, (8111/20000)⟩, ⟨269, false, (119197/200000)⟩, ⟨247, true, (75589/200000)⟩, ⟨467, true, (20961/200000)⟩, ⟨267, true, (171281/1000000)⟩, ⟨567, true, (142519/1000000)⟩, ⟨569, true, (11543/62500)⟩, ⟨136, false, (537299/1000000)⟩, ⟨13, true, (197357/500000)⟩, ⟨136, true, (89353/250000)⟩, ⟨347, true, (200583/500000)⟩, ⟨347, false, (312893/500000)⟩, ⟨259, true, (456637/1000000)⟩, ⟨126, false, (606713/1000000)⟩, ⟨235, true, (355887/1000000)⟩, ⟨16, true, (34877/100000)⟩, ⟨49, true, (491537/1000000)⟩, ⟨24, true, (424251/1000000)⟩, ⟨679, true, (4429/40000)⟩, ⟨146, true, (88391/500000)⟩, ⟨47, true, (154367/1000000)⟩, ⟨56, true, (40407/200000)⟩, ⟨147, true, (157709/1000000)⟩, ⟨367, true, (42853/250000)⟩, ⟨127, true, (60941/500000)⟩, ⟨157, true, (169097/1000000)⟩, ⟨149, true, (114071/1000000)⟩, ⟨346, true, (125037/1000000)⟩, ⟨123, true, (1191/5000)⟩, ⟨135, true, (742101/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 21, 22, 24, 27, 29, 30, 32, 33, 34, 35, 36, 39, 41, 45, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [14, 42, 5, 25, 13, 43, 7], ⟨579, true, (167159/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 20, 52, 6, 60, 17, 56], ⟨17, true, (132911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [34, 25, 50, 13, 52, 33], ⟨357, false, (612681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [15, 7, 27, 31, 33, 49, 29], ⟨156, true, (29527/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [35, 0, 14, 53, 62, 13], ⟨36, true, (38831/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [36, 1, 15, 54, 20, 34], ⟨236, true, (34079/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 30, 55, 53, 49, 47], ⟨169, true, (68133/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 49, 31, 55, 37, 3], ⟨157, true, (84667/500000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (84667/500000)⟩, ⟨169, true, (68133/500000)⟩, ⟨236, true, (34079/200000)⟩, ⟨36, true, (38831/125000)⟩, ⟨156, true, (29527/125000)⟩, ⟨357, false, (612681/1000000)⟩, ⟨17, true, (132911/1000000)⟩, ⟨579, true, (167159/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 42, [12, 50], ⟨124, true, (140931/200000)⟩⟩, ⟨.polynomial 43, [13, 28], ⟨249, true, (36119/50000)⟩⟩, ⟨.polynomial 44, [14, 52], ⟨134, true, (140931/200000)⟩⟩, ⟨.polynomial 45, [17, 53], ⟨135, true, (742369/1000000)⟩⟩, ⟨.polynomial 46, [33, 10, 35], ⟨14, true, (444987/1000000)⟩⟩, ⟨.polynomial 58, [69, 11, 5], ⟨15, true, (79049/200000)⟩⟩, ⟨.polynomial 48, [8, 66, 63], ⟨235, true, (71279/200000)⟩⟩, ⟨.polynomial 50, [75, 3, 24, 0, 53], ⟨123, true, (47853/200000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (47853/200000)⟩, ⟨235, true, (71279/200000)⟩, ⟨15, true, (79049/200000)⟩, ⟨14, true, (444987/1000000)⟩, ⟨135, true, (742369/1000000)⟩, ⟨134, true, (140931/200000)⟩, ⟨249, true, (36119/50000)⟩, ⟨124, true, (140931/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [1, 26, 0, 65, 47], ⟨236, true, (34143/200000)⟩⟩, ⟨.polynomial 7, [67, 27, 6, 66, 48], ⟨346, true, (125129/1000000)⟩⟩, ⟨.polynomial 66, [36, 62, 35, 72, 51], ⟨45, true, (201477/1000000)⟩⟩, ⟨.polynomial 9, [78, 46, 74, 10, 56], ⟨129, true, (101119/1000000)⟩⟩, ⟨.polynomial 11, [9, 63, 67, 66, 51], ⟨149, true, (713/6250)⟩⟩, ⟨.polynomial 13, [9, 63, 69, 17, 29], ⟨157, true, (169381/1000000)⟩⟩, ⟨.polynomial 65, [25, 63, 73, 45, 23], ⟨127, true, (24567/200000)⟩⟩, ⟨.polynomial 17, [33, 79, 65, 81, 71, 45, 59], ⟨367, true, (42927/250000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (42927/250000)⟩, ⟨127, true, (24567/200000)⟩, ⟨157, true, (169381/1000000)⟩, ⟨149, true, (713/6250)⟩, ⟨129, true, (101119/1000000)⟩, ⟨45, true, (201477/1000000)⟩, ⟨346, true, (125129/1000000)⟩, ⟨236, true, (34143/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 52, [44, 75, 66, 14, 28, 4, 26], ⟨147, true, (15809/100000)⟩⟩, ⟨.polynomial 53, [43, 35, 78, 34, 82, 9, 57], ⟨26, true, (120133/500000)⟩⟩, ⟨.polynomial 54, [7, 36, 71, 35, 83, 14, 58], ⟨56, true, (101403/500000)⟩⟩, ⟨.polynomial 55, [8, 75, 27, 36, 83, 16, 58], ⟨47, true, (154743/1000000)⟩⟩, ⟨.polynomial 60, [1, 76, 34, 37, 84, 38, 59], ⟨67, true, (61811/500000)⟩⟩, ⟨.polynomial 61, [17, 86, 15, 11, 38, 74, 67], ⟨146, true, (7083/40000)⟩⟩, ⟨.polynomial 22, [48, 8, 21, 86, 89, 30, 67], ⟨257, true, (99267/500000)⟩⟩, ⟨.polynomial 23, [34, 24, 82, 1, 21, 73, 45], ⟨479, true, (111379/500000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (111379/500000)⟩, ⟨257, true, (99267/500000)⟩, ⟨146, true, (7083/40000)⟩, ⟨67, true, (61811/500000)⟩, ⟨47, true, (154743/1000000)⟩, ⟨56, true, (101403/500000)⟩, ⟨26, true, (120133/500000)⟩, ⟨147, true, (15809/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨479, true, (111379/500000)⟩, ⟨257, true, (99267/500000)⟩, ⟨146, true, (7083/40000)⟩, ⟨67, true, (61811/500000)⟩, ⟨47, true, (154743/1000000)⟩, ⟨56, true, (101403/500000)⟩, ⟨26, true, (120133/500000)⟩, ⟨147, true, (15809/100000)⟩, ⟨367, true, (42927/250000)⟩, ⟨127, true, (24567/200000)⟩, ⟨157, true, (169381/1000000)⟩, ⟨149, true, (713/6250)⟩, ⟨129, true, (101119/1000000)⟩, ⟨346, true, (125129/1000000)⟩, ⟨236, true, (34143/200000)⟩, ⟨123, true, (47853/200000)⟩, ⟨14, true, (444987/1000000)⟩, ⟨135, true, (742369/1000000)⟩, ⟨249, true, (36119/50000)⟩, ⟨36, true, (38831/125000)⟩, ⟨17, true, (132911/1000000)⟩, ⟨579, true, (167159/1000000)⟩, ⟨457, true, (130123/1000000)⟩, ⟨467, true, (20961/200000)⟩, ⟨267, true, (171281/1000000)⟩, ⟨567, true, (142519/1000000)⟩, ⟨24, true, (424251/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 27, 30, 31, 32, 36, 37, 38, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 25, [11, 24, 12, 23, 18, 38, 30], ⟨679, true, (111031/1000000)⟩⟩, ⟨.polynomial 56, [27, 38, 17, 48, 56, 1, 31], ⟨79, true, (23173/200000)⟩⟩, ⟨.polynomial 28, [8, 55, 51], ⟨24, true, (213133/500000)⟩⟩, ⟨.polynomial 30, [7, 1, 3], ⟨49, true, (246683/500000)⟩⟩, ⟨.polynomial 31, [56, 24, 14], ⟨15, true, (98823/250000)⟩⟩, ⟨.polynomial 57, [57, 3, 26], ⟨59, true, (47003/125000)⟩⟩, ⟨.polynomial 62, [26, 9, 44], ⟨16, true, (349533/1000000)⟩⟩, ⟨.polynomial 32, [21, 55, 52], ⟨235, true, (71343/200000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (71343/200000)⟩, ⟨16, true, (349533/1000000)⟩, ⟨59, true, (47003/125000)⟩, ⟨15, true, (98823/250000)⟩, ⟨49, true, (246683/500000)⟩, ⟨24, true, (213133/500000)⟩, ⟨79, true, (23173/200000)⟩, ⟨679, true, (111031/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [38, 57, 10], ⟨126, false, (30321/50000)⟩⟩, ⟨.polynomial 34, [10, 56, 30], ⟨259, true, (458693/1000000)⟩⟩, ⟨.polynomial 35, [19, 34, 48], ⟨126, true, (96779/250000)⟩⟩, ⟨.polynomial 36, [39, 55, 18], ⟨347, false, (125081/200000)⟩⟩, ⟨.polynomial 37, [25, 20, 35], ⟨347, true, (200821/500000)⟩⟩, ⟨.polynomial 38, [58, 21, 38], ⟨357, true, (407227/1000000)⟩⟩, ⟨.polynomial 39, [58, 22, 52], ⟨136, true, (89427/250000)⟩⟩, ⟨.polynomial 41, [10], ⟨13, true, (98823/250000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (98823/250000)⟩, ⟨136, true, (89427/250000)⟩, ⟨357, true, (407227/1000000)⟩, ⟨347, true, (200821/500000)⟩, ⟨347, false, (125081/200000)⟩, ⟨126, true, (96779/250000)⟩, ⟨259, true, (458693/1000000)⟩, ⟨126, false, (30321/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [52, 65, 69, 22, 0, 31, 44], ⟨136, false, (268533/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [53, 66, 70, 23, 11, 7, 57], ⟨569, true, (7409/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 31, 71, 37, 70, 4, 40], ⟨567, true, (142657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 29, 39, 71, 25, 67, 8], ⟨267, true, (86119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 30, 40, 72, 73, 61, 22], ⟨467, true, (104847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [52, 42, 19, 73, 18, 71, 39], ⟨247, true, (47347/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [52, 24, 11, 71, 51, 34], ⟨269, false, (59569/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [52, 23, 70, 1, 52], ⟨479, false, (404719/1000000)⟩⟩]
def state49 : List Endpoint := [⟨479, false, (404719/1000000)⟩, ⟨269, false, (59569/100000)⟩, ⟨247, true, (47347/125000)⟩, ⟨467, true, (104847/1000000)⟩, ⟨267, true, (86119/500000)⟩, ⟨567, true, (142657/1000000)⟩, ⟨569, true, (7409/40000)⟩, ⟨136, false, (268533/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 62, 4, 33, 74, 66, 65], ⟨457, true, (130189/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 63, 5, 34, 15, 64, 7], ⟨579, true, (167763/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [3, 25, 73, 6, 81, 19, 77], ⟨17, true, (2661/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [55, 34, 71, 14, 73, 54], ⟨357, false, (6123/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 7, 36, 41, 45, 70, 38], ⟨156, true, (118217/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [56, 0, 14, 74, 83, 13], ⟨36, true, (77733/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [57, 1, 15, 75, 22, 45], ⟨236, true, (85483/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [3, 12, 39, 76, 74, 70, 68], ⟨169, true, (27267/200000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (27267/200000)⟩, ⟨236, true, (85483/500000)⟩, ⟨36, true, (77733/250000)⟩, ⟨156, true, (118217/500000)⟩, ⟨357, false, (6123/10000)⟩, ⟨17, true, (2661/20000)⟩, ⟨579, true, (167763/1000000)⟩, ⟨457, true, (130189/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨169, true, (27267/200000)⟩, ⟨236, true, (85483/500000)⟩, ⟨36, true, (77733/250000)⟩, ⟨156, true, (118217/500000)⟩, ⟨17, true, (2661/20000)⟩, ⟨579, true, (167763/1000000)⟩, ⟨457, true, (130189/1000000)⟩, ⟨479, false, (404719/1000000)⟩, ⟨269, false, (59569/100000)⟩, ⟨247, true, (47347/125000)⟩, ⟨467, true, (104847/1000000)⟩, ⟨267, true, (86119/500000)⟩, ⟨567, true, (142657/1000000)⟩, ⟨136, false, (268533/500000)⟩, ⟨13, true, (98823/250000)⟩, ⟨136, true, (89427/250000)⟩, ⟨126, false, (30321/50000)⟩, ⟨49, true, (246683/500000)⟩, ⟨24, true, (213133/500000)⟩, ⟨679, true, (111031/1000000)⟩, ⟨146, true, (7083/40000)⟩, ⟨47, true, (154743/1000000)⟩, ⟨56, true, (101403/500000)⟩, ⟨147, true, (15809/100000)⟩, ⟨367, true, (42927/250000)⟩, ⟨149, true, (713/6250)⟩, ⟨135, true, (742369/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 23, 28, 29, 31, 34, 36, 37, 39, 40, 43, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 38, 24, 44, 26, 3], ⟨157, true, (42373/250000)⟩⟩, ⟨.polynomial 42, [11, 39], ⟨124, true, (704697/1000000)⟩⟩, ⟨.polynomial 43, [12, 21], ⟨249, true, (90341/125000)⟩⟩, ⟨.polynomial 44, [13, 41], ⟨134, true, (704697/1000000)⟩⟩, ⟨.polynomial 45, [16, 42], ⟨135, true, (742507/1000000)⟩⟩, ⟨.polynomial 46, [26, 9, 28], ⟨14, true, (445883/1000000)⟩⟩, ⟨.polynomial 58, [58, 10, 5], ⟨15, true, (197771/500000)⟩⟩, ⟨.polynomial 48, [8, 55, 52], ⟨235, true, (178483/500000)⟩⟩]
def state51 : List Endpoint := [⟨235, true, (178483/500000)⟩, ⟨15, true, (197771/500000)⟩, ⟨14, true, (445883/1000000)⟩, ⟨135, true, (742507/1000000)⟩, ⟨134, true, (704697/1000000)⟩, ⟨249, true, (90341/125000)⟩, ⟨124, true, (704697/1000000)⟩, ⟨157, true, (42373/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 50, [64, 3, 22, 0, 42], ⟨123, true, (59943/250000)⟩⟩, ⟨.polynomial 51, [1, 24, 0, 54, 36], ⟨236, true, (171123/1000000)⟩⟩, ⟨.polynomial 7, [56, 25, 6, 55, 37], ⟨346, true, (5007/40000)⟩⟩, ⟨.polynomial 66, [29, 51, 28, 61, 40], ⟨45, true, (202273/1000000)⟩⟩, ⟨.polynomial 9, [67, 37, 63, 10, 45], ⟨129, true, (809/8000)⟩⟩, ⟨.polynomial 11, [9, 52, 56, 55, 40], ⟨149, true, (22817/200000)⟩⟩, ⟨.polynomial 13, [9, 52, 58, 17, 27], ⟨157, true, (42379/250000)⟩⟩, ⟨.polynomial 65, [24, 52, 62, 38, 22], ⟨127, true, (24673/200000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (24673/200000)⟩, ⟨157, true, (42379/250000)⟩, ⟨149, true, (22817/200000)⟩, ⟨129, true, (809/8000)⟩, ⟨45, true, (202273/1000000)⟩, ⟨346, true, (5007/40000)⟩, ⟨236, true, (171123/1000000)⟩, ⟨123, true, (59943/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 17, [31, 68, 54, 70, 60, 38, 48], ⟨367, true, (85929/500000)⟩⟩, ⟨.polynomial 52, [37, 64, 55, 14, 27, 4, 25], ⟨147, true, (158277/1000000)⟩⟩, ⟨.polynomial 53, [36, 33, 67, 32, 71, 9, 46], ⟨26, true, (241347/1000000)⟩⟩, ⟨.polynomial 54, [7, 34, 60, 33, 72, 14, 47], ⟨56, true, (8131/40000)⟩⟩, ⟨.polynomial 55, [8, 64, 26, 34, 72, 16, 47], ⟨47, true, (154947/1000000)⟩⟩, ⟨.polynomial 60, [1, 65, 33, 35, 73, 36, 48], ⟨67, true, (6193/50000)⟩⟩, ⟨.polynomial 61, [17, 75, 15, 11, 36, 63, 56], ⟨146, true, (88607/500000)⟩⟩, ⟨.polynomial 23, [32, 23, 70, 0, 20, 61, 39], ⟨479, true, (22317/100000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (22317/100000)⟩, ⟨146, true, (88607/500000)⟩, ⟨67, true, (6193/50000)⟩, ⟨47, true, (154947/1000000)⟩, ⟨56, true, (8131/40000)⟩, ⟨26, true, (241347/1000000)⟩, ⟨147, true, (158277/1000000)⟩, ⟨367, true, (85929/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 25, [10, 35, 11, 34, 21, 62, 54], ⟨679, true, (111199/1000000)⟩⟩, ⟨.polynomial 56, [43, 62, 19, 72, 80, 1, 55], ⟨79, true, (58109/500000)⟩⟩, ⟨.polynomial 28, [7, 79, 75], ⟨24, true, (427347/1000000)⟩⟩, ⟨.polynomial 30, [6, 1, 3], ⟨49, true, (98867/200000)⟩⟩, ⟨.polynomial 31, [80, 32, 13], ⟨15, true, (197783/500000)⟩⟩, ⟨.polynomial 62, [33, 7, 67], ⟨16, true, (34991/100000)⟩⟩, ⟨.polynomial 32, [20, 78, 75], ⟨235, true, (357123/1000000)⟩⟩, ⟨.polynomial 63, [61, 80, 8], ⟨126, false, (606281/1000000)⟩⟩]
def state54 : List Endpoint := [⟨126, false, (606281/1000000)⟩, ⟨235, true, (357123/1000000)⟩, ⟨16, true, (34991/100000)⟩, ⟨15, true, (197783/500000)⟩, ⟨49, true, (98867/200000)⟩, ⟨24, true, (427347/1000000)⟩, ⟨79, true, (58109/500000)⟩, ⟨679, true, (111199/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 35, [16, 43, 70], ⟨126, true, (388603/1000000)⟩⟩, ⟨.polynomial 36, [61, 77, 15], ⟨347, false, (312609/500000)⟩⟩, ⟨.polynomial 38, [79, 17, 46], ⟨357, true, (81503/200000)⟩⟩, ⟨.polynomial 39, [79, 18, 73], ⟨136, true, (178929/500000)⟩⟩, ⟨.polynomial 41, [7], ⟨13, true, (197783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [73, 86, 90, 18, 0, 28, 65], ⟨136, false, (107391/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 27, 91, 40, 90, 3, 44], ⟨567, true, (142727/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 24, 43, 91, 20, 87, 6], ⟨267, true, (43189/250000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (43189/250000)⟩, ⟨567, true, (142727/1000000)⟩, ⟨136, false, (107391/200000)⟩, ⟨13, true, (197783/500000)⟩, ⟨136, true, (178929/500000)⟩, ⟨357, true, (81503/200000)⟩, ⟨347, false, (312609/500000)⟩, ⟨126, true, (388603/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨267, true, (43189/250000)⟩, ⟨567, true, (142727/1000000)⟩, ⟨136, false, (107391/200000)⟩, ⟨13, true, (197783/500000)⟩, ⟨136, true, (178929/500000)⟩, ⟨347, false, (312609/500000)⟩, ⟨126, true, (388603/1000000)⟩, ⟨126, false, (606281/1000000)⟩, ⟨235, true, (357123/1000000)⟩, ⟨16, true, (34991/100000)⟩, ⟨49, true, (98867/200000)⟩, ⟨24, true, (427347/1000000)⟩, ⟨79, true, (58109/500000)⟩, ⟨679, true, (111199/1000000)⟩, ⟨479, true, (22317/100000)⟩, ⟨146, true, (88607/500000)⟩, ⟨56, true, (8131/40000)⟩, ⟨147, true, (158277/1000000)⟩, ⟨367, true, (85929/500000)⟩, ⟨127, true, (24673/200000)⟩, ⟨157, true, (42379/250000)⟩, ⟨149, true, (22817/200000)⟩, ⟨129, true, (809/8000)⟩, ⟨346, true, (5007/40000)⟩, ⟨123, true, (59943/250000)⟩, ⟨135, true, (742507/1000000)⟩, ⟨249, true, (90341/125000)⟩, ⟨17, true, (2661/20000)⟩, ⟨579, true, (167763/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 29, 31, 35, 37, 44, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [34, 20, 27, 54, 55, 43, 15], ⟨467, true, (52433/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [34, 29, 13, 55, 12, 53, 27], ⟨247, true, (189617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [34, 17, 8, 53, 33, 24], ⟨269, false, (595551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [34, 17, 52, 1, 34], ⟨479, false, (404261/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [11, 44, 4, 23, 56, 48, 47], ⟨457, true, (130223/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 18, 54, 5, 62, 14, 58], ⟨17, true, (66559/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 5, 24, 29, 31, 50, 26], ⟨156, true, (11827/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 0, 11, 54, 63, 10], ⟨36, true, (155537/500000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (155537/500000)⟩, ⟨156, true, (11827/50000)⟩, ⟨17, true, (66559/500000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨479, false, (404261/1000000)⟩, ⟨269, false, (595551/1000000)⟩, ⟨247, true, (189617/500000)⟩, ⟨467, true, (52433/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 1, 12, 55, 16, 32], ⟨236, true, (10703/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 49, 27, 55, 34, 2], ⟨157, true, (169569/1000000)⟩⟩, ⟨.polynomial 42, [9, 50], ⟨124, true, (176179/250000)⟩⟩, ⟨.polynomial 43, [10, 24], ⟨249, true, (144583/200000)⟩⟩, ⟨.polynomial 44, [11, 52], ⟨134, true, (176179/250000)⟩⟩, ⟨.polynomial 45, [14, 53], ⟨135, true, (742577/1000000)⟩⟩, ⟨.polynomial 58, [68, 8, 4], ⟨15, true, (395687/1000000)⟩⟩, ⟨.polynomial 48, [6, 65, 62], ⟨235, true, (5582/15625)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (5582/15625)⟩, ⟨15, true, (395687/1000000)⟩, ⟨135, true, (742577/1000000)⟩, ⟨134, true, (176179/250000)⟩, ⟨249, true, (144583/200000)⟩, ⟨124, true, (176179/250000)⟩, ⟨157, true, (169569/1000000)⟩, ⟨236, true, (10703/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 50, [74, 2, 19, 0, 52], ⟨123, true, (120009/500000)⟩⟩, ⟨.polynomial 7, [65, 21, 4, 64, 46], ⟨346, true, (125199/1000000)⟩⟩, ⟨.polynomial 66, [29, 60, 28, 70, 49], ⟨45, true, (202697/1000000)⟩⟩, ⟨.polynomial 9, [76, 40, 72, 8, 54], ⟨129, true, (12641/125000)⟩⟩, ⟨.polynomial 11, [7, 61, 65, 64, 49], ⟨149, true, (114087/1000000)⟩⟩, ⟨.polynomial 13, [7, 61, 67, 14, 23], ⟨157, true, (169581/1000000)⟩⟩, ⟨.polynomial 65, [20, 61, 71, 39, 18], ⟨127, true, (61827/500000)⟩⟩, ⟨.polynomial 17, [27, 77, 63, 79, 69, 39, 57], ⟨367, true, (34389/200000)⟩⟩]
def state58 : List Endpoint := [⟨367, true, (34389/200000)⟩, ⟨127, true, (61827/500000)⟩, ⟨157, true, (169581/1000000)⟩, ⟨149, true, (114087/1000000)⟩, ⟨129, true, (12641/125000)⟩, ⟨45, true, (202697/1000000)⟩, ⟨346, true, (125199/1000000)⟩, ⟨123, true, (120009/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨367, true, (34389/200000)⟩, ⟨127, true, (61827/500000)⟩, ⟨157, true, (169581/1000000)⟩, ⟨149, true, (114087/1000000)⟩, ⟨129, true, (12641/125000)⟩, ⟨45, true, (202697/1000000)⟩, ⟨346, true, (125199/1000000)⟩, ⟨123, true, (120009/500000)⟩, ⟨15, true, (395687/1000000)⟩, ⟨135, true, (742577/1000000)⟩, ⟨249, true, (144583/200000)⟩, ⟨36, true, (155537/500000)⟩, ⟨17, true, (66559/500000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨269, false, (595551/1000000)⟩, ⟨467, true, (52433/500000)⟩, ⟨267, true, (43189/250000)⟩, ⟨567, true, (142727/1000000)⟩, ⟨13, true, (197783/500000)⟩, ⟨136, true, (178929/500000)⟩, ⟨24, true, (427347/1000000)⟩, ⟨146, true, (88607/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12926676783/15750250000)⟩, ⟨24, false, (10262178505293/15687500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 16, 18, 19, 21, 23, 24, 25, 27, 28, 35, 39, 53, 54, 55, 56, 58, 60, 61, 62, 64, 67, 68, 70, 71, 73, 74, 75, 77, 78, 79, 81] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 52, [21, 35, 30, 10, 15, 4, 14], ⟨147, true, (158369/1000000)⟩⟩, ⟨.polynomial 53, [21, 20, 38, 19, 41, 8, 24], ⟨26, true, (241917/1000000)⟩⟩, ⟨.polynomial 54, [7, 21, 33, 20, 42, 11, 25], ⟨56, true, (203519/1000000)⟩⟩, ⟨.polynomial 60, [0, 36, 20, 21, 42, 22, 25], ⟨67, true, (61989/500000)⟩⟩, ⟨.polynomial 61, [13, 44, 12, 10, 22, 35, 31], ⟨146, true, (88641/500000)⟩⟩, ⟨.polynomial 25, [8, 21, 9, 20, 15, 35, 30], ⟨679, true, (11129/100000)⟩⟩, ⟨.polynomial 31, [45, 18, 8], ⟨15, true, (395699/1000000)⟩⟩, ⟨.polynomial 62, [19, 3, 37], ⟨16, true, (21881/62500)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (21881/62500)⟩, ⟨15, true, (395699/1000000)⟩, ⟨679, true, (11129/100000)⟩, ⟨146, true, (88641/500000)⟩, ⟨67, true, (61989/500000)⟩, ⟨56, true, (203519/1000000)⟩, ⟨26, true, (241917/1000000)⟩, ⟨147, true, (158369/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 35, [9, 24, 38], ⟨126, true, (38941/100000)⟩⟩, ⟨.polynomial 36, [32, 42, 8], ⟨347, false, (312563/500000)⟩⟩, ⟨.polynomial 38, [44, 10, 27], ⟨357, true, (50959/125000)⟩⟩, ⟨.polynomial 41, [4], ⟨13, true, (395699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [41, 49, 52, 10, 0, 19, 35], ⟨136, false, (536901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [41, 19, 53, 24, 52, 2, 26], ⟨567, true, (28553/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 16, 26, 53, 12, 50, 5], ⟨267, true, (173031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 17, 27, 54, 55, 46, 10], ⟨467, true, (26219/250000)⟩⟩]
def state60 : List Endpoint := [⟨467, true, (26219/250000)⟩, ⟨267, true, (173031/1000000)⟩, ⟨567, true, (28553/200000)⟩, ⟨136, false, (536901/1000000)⟩, ⟨13, true, (395699/1000000)⟩, ⟨357, true, (50959/125000)⟩, ⟨347, false, (312563/500000)⟩, ⟨126, true, (38941/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨467, true, (26219/250000)⟩, ⟨267, true, (173031/1000000)⟩, ⟨567, true, (28553/200000)⟩, ⟨136, false, (536901/1000000)⟩, ⟨347, false, (312563/500000)⟩, ⟨126, true, (38941/100000)⟩, ⟨16, true, (21881/62500)⟩, ⟨679, true, (11129/100000)⟩, ⟨146, true, (88641/500000)⟩, ⟨367, true, (34389/200000)⟩, ⟨157, true, (169581/1000000)⟩, ⟨129, true, (12641/125000)⟩, ⟨346, true, (125199/1000000)⟩, ⟨135, true, (742577/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 6, 7, 8, 10, 11, 16, 18, 20, 22, 25, 40, 41, 46, 48, 49, 51, 53, 54, 55, 57] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [15, 8, 5, 20, 14, 11], ⟨269, false, (297741/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 8, 20, 2, 24, 7, 22], ⟨17, true, (4161/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [6, 2, 11, 14, 15, 19, 12], ⟨156, true, (236593/1000000)⟩⟩, ⟨.polynomial 45, [5, 19], ⟨135, true, (148523/200000)⟩⟩, ⟨.polynomial 13, [0, 20, 22, 1, 7], ⟨157, true, (84807/500000)⟩⟩, ⟨.polynomial 31, [27, 3, 0], ⟨15, true, (197883/500000)⟩⟩, ⟨.polynomial 41, [0], ⟨13, true, (197883/500000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (197883/500000)⟩, ⟨15, true, (197883/500000)⟩, ⟨157, true, (84807/500000)⟩, ⟨135, true, (148523/200000)⟩, ⟨156, true, (236593/1000000)⟩, ⟨17, true, (4161/31250)⟩, ⟨269, false, (297741/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197883/500000),[])]

def coordinateFactors : List Polynomial := [factor0]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (197883/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197883/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(424961/1000000)), ((31/251),(126899/250000)), ((164777/250000),(220/251)), ((15397/25000),(220/251)), ((164777/250000),(220/251)), ((15397/25000),(220/251)), ((500869/1000000),(156699/200000)), ((377731/1000000),(342869/500000)), ((43301/200000),(234371/500000)), ((89223/200000),(705087/1000000)), ((208561/250000),1), ((31/251),(229999/500000)), ((31/251),(74543/200000)), ((202263/250000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(424961/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmppmpppm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmpppmm
