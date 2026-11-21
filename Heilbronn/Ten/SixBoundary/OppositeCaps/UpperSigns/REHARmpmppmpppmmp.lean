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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmppmpppmm

/-! The scalar contradiction of the RE/HA route Rmpmppmpppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmpppmmp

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

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-43034697568359/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-105948951937/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-23795943881/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 1 7 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 6 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 6 9 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 5 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 4 6 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 4 7 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 5 7 8 false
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

def seeds : List Endpoint := [⟨158, false, (1284720943/1575025000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (85223/250000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16107147/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25989622219/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨25, false, (41688795389311/62750000000000)⟩, ⟨24, false, (41048374139311/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (11845630649027/31375000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (711228188719/1568750000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (687146603/1575025000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (11294378459/63001000000)⟩, ⟨36, true, (43034697568359/251000000000000)⟩, ⟨35, true, (164777/250000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (29376933/315005000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2987129837/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (1284720943/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1284720943/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (18887064850973/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((18887064850973/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (85223/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((85223/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (16107147/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((16107147/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25989622219/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25989622219/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (857521811281/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((857521811281/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51706621541/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51706621541/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41688795389311/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41688795389311/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (41048374139311/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((41048374139311/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (11845630649027/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-11845630649027/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (514788678679/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-514788678679/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (711228188719/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 2 5 1 false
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
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (687146603/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-687146603/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11294378459/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11294378459/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (43034697568359/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-43034697568359/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (164777/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-164777/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (29376933/315005000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-29376933/315005000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2987129837/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpppmm.Stage1.terminalBox 0 2 5 false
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
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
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
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(-1,[137, 58]), (-1,[178, 35]), (1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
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
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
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
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(-1,[247, 138]), (-1,[478, 123]), (1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (1,[17, 138]), (-1,[18, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.1
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 72, 59], ⟨24, true, (139629/500000)⟩⟩, ⟨.polynomial 1, [5, 45, 44], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [83, 73, 81, 78, 21], ⟨13, true, (131319/1000000)⟩⟩, ⟨.polynomial 3, [79, 75, 78, 77, 21], ⟨56, true, (112137/1000000)⟩⟩, ⟨.polynomial 4, [64, 54, 62, 56, 14], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [81, 48, 2, 49, 9], ⟨36, true, (27967/125000)⟩⟩, ⟨.polynomial 6, [55, 49, 54, 50, 10], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [56, 48, 54, 52, 13], ⟨358, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (27967/125000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨56, true, (112137/1000000)⟩, ⟨13, true, (131319/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨24, true, (139629/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 67, 80, 68, 28], ⟨146, true, (138329/1000000)⟩⟩, ⟨.polynomial 9, [88, 41, 74, 69, 25], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [58, 37, 50, 48, 14], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [59, 34, 53, 44, 12], ⟨147, true, (150319/1000000)⟩⟩, ⟨.polynomial 12, [57, 35, 54, 40, 13], ⟨157, true, (20693/125000)⟩⟩, ⟨.polynomial 13, [54, 40, 53, 41, 17], ⟨189, true, (74891/500000)⟩⟩, ⟨.polynomial 14, [69, 57, 67, 58, 12], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [6, 96, 58, 14, 8, 94, 21], ⟨26, true, (115553/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (115553/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨189, true, (74891/500000)⟩, ⟨157, true, (20693/125000)⟩, ⟨147, true, (150319/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (138329/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 96, 66, 92, 78, 86, 30], ⟨237, true, (79457/500000)⟩⟩, ⟨.polynomial 17, [60, 87, 42, 93, 59, 13, 32], ⟨367, true, (147991/1000000)⟩⟩, ⟨.polynomial 18, [60, 87, 41, 94, 59, 88, 33], ⟨378, true, (96833/500000)⟩⟩, ⟨.polynomial 19, [80, 87, 57, 3, 75, 91, 30], ⟨56, true, (38299/250000)⟩⟩, ⟨.polynomial 20, [81, 84, 54, 97, 77, 90, 29], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 21, [94, 65, 89, 70, 93, 66, 38], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [90, 14, 46, 98, 88, 66, 26], ⟨68, true, (135491/1000000)⟩⟩, ⟨.polynomial 23, [22, 10, 83, 93, 102, 59, 39], ⟨257, true, (31719/200000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (31719/200000)⟩, ⟨68, true, (135491/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (38299/250000)⟩, ⟨378, true, (96833/500000)⟩, ⟨367, true, (147991/1000000)⟩, ⟨237, true, (79457/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 10, 74, 57, 81, 47, 32], ⟨479, true, (80163/500000)⟩⟩, ⟨.polynomial 25, [1, 11, 75, 53, 79, 48, 33], ⟨579, true, (102797/1000000)⟩⟩, ⟨.polynomial 26, [15, 77, 16, 57, 83, 51, 37], ⟨679, true, (47967/500000)⟩⟩, ⟨.polynomial 27, [76, 52, 65, 9, 72, 58, 33], ⟨567, true, (53797/500000)⟩⟩, ⟨.polynomial 28, [12, 100, 87], ⟨24, true, (301553/1000000)⟩⟩, ⟨.polynomial 29, [8, 96, 17], ⟨14, true, (187489/500000)⟩⟩, ⟨.polynomial 30, [9, 94, 5], ⟨49, true, (76997/200000)⟩⟩, ⟨.polynomial 31, [101, 98, 18], ⟨15, true, (43943/125000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (43943/125000)⟩, ⟨49, true, (76997/200000)⟩, ⟨14, true, (187489/500000)⟩, ⟨24, true, (301553/1000000)⟩, ⟨567, true, (53797/500000)⟩, ⟨679, true, (47967/500000)⟩, ⟨579, true, (102797/1000000)⟩, ⟨479, true, (80163/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [102, 96, 6], ⟨59, true, (288797/1000000)⟩⟩, ⟨.polynomial 33, [18, 88, 77], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 34, [17, 84, 73], ⟨239, true, (172457/500000)⟩⟩, ⟨.polynomial 35, [30, 86, 60], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [42, 78, 24], ⟨347, false, (79147/125000)⟩⟩, ⟨.polynomial 37, [41, 79, 24], ⟨357, false, (617951/1000000)⟩⟩, ⟨.polynomial 38, [82, 20, 10], ⟨357, true, (69717/200000)⟩⟩, ⟨.polynomial 39, [81, 21, 64], ⟨136, true, (333991/1000000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (333991/1000000)⟩, ⟨357, true, (69717/200000)⟩, ⟨357, false, (617951/1000000)⟩, ⟨347, false, (79147/125000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨239, true, (172457/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨59, true, (288797/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, true, (333991/1000000)⟩, ⟨357, true, (69717/200000)⟩, ⟨357, false, (617951/1000000)⟩, ⟨347, false, (79147/125000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨239, true, (172457/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨59, true, (288797/1000000)⟩, ⟨15, true, (43943/125000)⟩, ⟨49, true, (76997/200000)⟩, ⟨14, true, (187489/500000)⟩, ⟨24, true, (301553/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨68, true, (135491/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (38299/250000)⟩, ⟨378, true, (96833/500000)⟩, ⟨367, true, (147991/1000000)⟩, ⟨237, true, (79457/500000)⟩, ⟨26, true, (115553/1000000)⟩, ⟨157, true, (20693/125000)⟩, ⟨147, true, (150319/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (27967/125000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨158, false, (1284720943/1575025000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (85223/250000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16107147/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨24, false, (41048374139311/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (711228188719/1568750000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (687146603/1575025000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 95, 96, 97, 99, 100, 101, 103, 104, 105, 107, 109, 110, 112, 116, 119, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [63, 17, 49], ⟨138, true, (189833/500000)⟩⟩, ⟨.polynomial 41, [15, 56, 51], ⟨148, true, (328553/1000000)⟩⟩, ⟨.polynomial 42, [10], ⟨13, true, (43943/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [49, 77, 86, 23, 88, 41], ⟨126, false, (122811/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [50, 78, 87, 24, 14, 79], ⟨146, true, (75987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 79, 88, 25, 14, 78], ⟨469, true, (38349/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 32, 89, 33, 88, 7, 64], ⟨567, true, (121961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 29, 87, 22, 14, 63, 60], ⟨579, true, (66043/500000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (66043/500000)⟩, ⟨567, true, (121961/1000000)⟩, ⟨469, true, (38349/250000)⟩, ⟨146, true, (75987/500000)⟩, ⟨126, false, (122811/200000)⟩, ⟨13, true, (43943/125000)⟩, ⟨148, true, (328553/1000000)⟩, ⟨138, true, (189833/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 29, 88, 90, 19, 84, 83], ⟨247, true, (68627/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 30, 89, 91, 29, 80, 13], ⟨267, true, (126309/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [51, 2, 88, 92, 93, 69, 4], ⟨467, true, (10151/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [51, 72, 81, 30, 96, 8, 90], ⟨17, true, (31233/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 7, 16, 86, 89, 79, 11], ⟨368, true, (15427/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 35, 41, 4, 90, 80, 12], ⟨378, true, (8209/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 36, 42, 5, 87, 37], ⟨479, true, (163239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 0, 85, 6, 90, 39], ⟨127, true, (13961/125000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (13961/125000)⟩, ⟨479, true, (163239/1000000)⟩, ⟨378, true, (8209/40000)⟩, ⟨368, true, (15427/125000)⟩, ⟨17, true, (31233/250000)⟩, ⟨467, true, (10151/100000)⟩, ⟨267, true, (126309/1000000)⟩, ⟨247, true, (68627/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [12, 67, 6, 0, 92, 76, 75], ⟨457, true, (25489/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [13, 68, 7, 1, 90, 40, 11], ⟨479, true, (208307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [53, 13, 18, 44, 104, 29, 103], ⟨26, true, (172469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [22, 8, 37, 45, 84, 79, 40], ⟨156, true, (44493/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [53, 0, 20, 84, 104, 17], ⟨36, true, (57691/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [23, 14, 39, 85, 88, 78, 75], ⟨468, true, (3781/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [52, 71, 8, 85, 57, 89], ⟨347, false, (591307/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [53, 72, 9, 86, 56, 48], ⟨357, false, (23529/40000)⟩⟩]
def state7 : List Endpoint := [⟨357, false, (23529/40000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨468, true, (3781/31250)⟩, ⟨36, true, (57691/200000)⟩, ⟨156, true, (44493/200000)⟩, ⟨26, true, (172469/1000000)⟩, ⟨479, true, (208307/1000000)⟩, ⟨457, true, (25489/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨357, false, (23529/40000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨468, true, (3781/31250)⟩, ⟨36, true, (57691/200000)⟩, ⟨156, true, (44493/200000)⟩, ⟨26, true, (172469/1000000)⟩, ⟨479, true, (208307/1000000)⟩, ⟨457, true, (25489/200000)⟩, ⟨378, true, (8209/40000)⟩, ⟨368, true, (15427/125000)⟩, ⟨17, true, (31233/250000)⟩, ⟨467, true, (10151/100000)⟩, ⟨267, true, (126309/1000000)⟩, ⟨247, true, (68627/200000)⟩, ⟨567, true, (121961/1000000)⟩, ⟨146, true, (75987/500000)⟩, ⟨13, true, (43943/125000)⟩, ⟨148, true, (328553/1000000)⟩, ⟨136, true, (333991/1000000)⟩, ⟨239, true, (172457/500000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨679, true, (47967/500000)⟩, ⟨68, true, (135491/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (38299/250000)⟩, ⟨237, true, (79457/500000)⟩, ⟨157, true, (20693/125000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨158, false, (1284720943/1575025000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (85223/250000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16107147/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (711228188719/1568750000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (687146603/1575025000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 29, 30, 36, 37, 39, 40, 43, 45, 47, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 103, 105, 106, 107, 108, 109, 110] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [30, 47, 8, 58, 62, 17], ⟨147, true, (78987/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,8, false⟩, [31, 48, 9, 59, 33, 30], ⟨578, false, (616317/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 47, 52, 16, 22, 27, 71], ⟨236, true, (132501/1000000)⟩⟩, ⟨.polynomial 43, [14, 52], ⟨124, true, (8767/12500)⟩⟩, ⟨.polynomial 44, [15, 25], ⟨249, true, (352147/500000)⟩⟩, ⟨.polynomial 45, [16, 54], ⟨134, true, (8767/12500)⟩⟩, ⟨.polynomial 46, [20, 55], ⟨135, true, (721811/1000000)⟩⟩, ⟨.polynomial 0, [12, 80, 74], ⟨24, true, (358469/1000000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (358469/1000000)⟩, ⟨135, true, (721811/1000000)⟩, ⟨134, true, (8767/12500)⟩, ⟨249, true, (352147/500000)⟩, ⟨124, true, (8767/12500)⟩, ⟨236, true, (132501/1000000)⟩, ⟨578, false, (616317/1000000)⟩, ⟨147, true, (78987/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [31, 18, 7], ⟨14, true, (82913/200000)⟩⟩, ⟨.polynomial 48, [82, 31, 11], ⟨48, true, (349483/1000000)⟩⟩, ⟨.polynomial 49, [82, 20, 36], ⟨15, true, (95869/250000)⟩⟩, ⟨.polynomial 50, [8, 76, 70], ⟨235, true, (318501/1000000)⟩⟩, ⟨.polynomial 51, [70, 20, 59], ⟨138, true, (15649/40000)⟩⟩, ⟨.polynomial 52, [28, 15, 61], ⟨148, true, (182983/500000)⟩⟩, ⟨.polynomial 53, [25, 16, 59], ⟨478, true, (157751/500000)⟩⟩, ⟨.polynomial 54, [19, 65, 63], ⟨158, true, (81693/200000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (81693/200000)⟩, ⟨478, true, (157751/500000)⟩, ⟨148, true, (182983/500000)⟩, ⟨138, true, (15649/40000)⟩, ⟨235, true, (318501/1000000)⟩, ⟨15, true, (95869/250000)⟩, ⟨48, true, (349483/1000000)⟩, ⟨14, true, (82913/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [8, 82, 91, 84, 54], ⟨25, true, (215023/1000000)⟩⟩, ⟨.polynomial 4, [13, 81, 30, 45, 54], ⟨127, true, (112469/1000000)⟩⟩, ⟨.polynomial 56, [94, 11, 34, 6, 61], ⟨123, true, (204331/1000000)⟩⟩, ⟨.polynomial 57, [0, 80, 88, 13, 49], ⟨234, true, (1749/12500)⟩⟩, ⟨.polynomial 58, [8, 38, 1, 79, 53], ⟨236, true, (71523/500000)⟩⟩, ⟨.polynomial 6, [84, 39, 15, 80, 54], ⟨346, true, (121479/1000000)⟩⟩, ⟨.polynomial 7, [85, 9, 83, 15, 57], ⟨358, true, (65857/500000)⟩⟩, ⟨.polynomial 59, [15, 78, 14, 91, 61], ⟨45, true, (182473/1000000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (182473/1000000)⟩, ⟨358, true, (65857/500000)⟩, ⟨346, true, (121479/1000000)⟩, ⟨236, true, (71523/500000)⟩, ⟨234, true, (1749/12500)⟩, ⟨123, true, (204331/1000000)⟩, ⟨127, true, (112469/1000000)⟩, ⟨25, true, (215023/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [4, 10, 20, 85, 59], ⟨248, true, (66419/500000)⟩⟩, ⟨.polynomial 9, [100, 52, 95, 21, 67], ⟨129, true, (100573/1000000)⟩⟩, ⟨.polynomial 10, [20, 77, 83, 81, 59], ⟨149, true, (113731/1000000)⟩⟩, ⟨.polynomial 11, [21, 74, 85, 13, 57], ⟨147, true, (164891/1000000)⟩⟩, ⟨.polynomial 12, [21, 75, 86, 12, 58], ⟨157, true, (174617/1000000)⟩⟩, ⟨.polynomial 16, [85, 12, 93, 103, 48, 101, 69], ⟨237, true, (171777/1000000)⟩⟩, ⟨.polynomial 17, [48, 102, 79, 104, 88, 54, 71], ⟨367, true, (6461/40000)⟩⟩, ⟨.polynomial 18, [89, 102, 78, 105, 18, 103, 72], ⟨378, true, (5237/25000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (5237/25000)⟩, ⟨367, true, (6461/40000)⟩, ⟨237, true, (171777/1000000)⟩, ⟨157, true, (174617/1000000)⟩, ⟨147, true, (164891/1000000)⟩, ⟨149, true, (113731/1000000)⟩, ⟨129, true, (100573/1000000)⟩, ⟨248, true, (66419/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [81, 95, 43, 25, 4, 91, 32], ⟨146, true, (170159/1000000)⟩⟩, ⟨.polynomial 62, [25, 51, 100, 49, 106, 14, 68], ⟨26, true, (24447/125000)⟩⟩, ⟨.polynomial 63, [10, 52, 88, 50, 107, 27, 69], ⟨56, true, (183419/1000000)⟩⟩, ⟨.polynomial 64, [11, 93, 42, 51, 107, 29, 68], ⟨47, true, (72447/500000)⟩⟩, ⟨.polynomial 65, [0, 23, 21, 52, 26, 94, 71], ⟨78, true, (28537/125000)⟩⟩, ⟨.polynomial 66, [50, 24, 22, 18, 12, 95, 72], ⟨278, true, (60201/250000)⟩⟩, ⟨.polynomial 67, [24, 97, 25, 92, 99, 42, 73], ⟨568, true, (20789/200000)⟩⟩, ⟨.polynomial 23, [31, 10, 35, 111, 114, 46, 81], ⟨257, true, (46373/250000)⟩⟩]
def state12 : List Endpoint := [⟨257, true, (46373/250000)⟩, ⟨568, true, (20789/200000)⟩, ⟨278, true, (60201/250000)⟩, ⟨78, true, (28537/125000)⟩, ⟨47, true, (72447/500000)⟩, ⟨56, true, (183419/1000000)⟩, ⟨26, true, (24447/125000)⟩, ⟨146, true, (170159/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨257, true, (46373/250000)⟩, ⟨568, true, (20789/200000)⟩, ⟨278, true, (60201/250000)⟩, ⟨78, true, (28537/125000)⟩, ⟨47, true, (72447/500000)⟩, ⟨56, true, (183419/1000000)⟩, ⟨26, true, (24447/125000)⟩, ⟨146, true, (170159/1000000)⟩, ⟨378, true, (5237/25000)⟩, ⟨367, true, (6461/40000)⟩, ⟨237, true, (171777/1000000)⟩, ⟨157, true, (174617/1000000)⟩, ⟨147, true, (164891/1000000)⟩, ⟨149, true, (113731/1000000)⟩, ⟨129, true, (100573/1000000)⟩, ⟨358, true, (65857/500000)⟩, ⟨346, true, (121479/1000000)⟩, ⟨236, true, (71523/500000)⟩, ⟨123, true, (204331/1000000)⟩, ⟨127, true, (112469/1000000)⟩, ⟨478, true, (157751/500000)⟩, ⟨15, true, (95869/250000)⟩, ⟨135, true, (721811/1000000)⟩, ⟨134, true, (8767/12500)⟩, ⟨249, true, (352147/500000)⟩, ⟨124, true, (8767/12500)⟩, ⟨357, false, (23529/40000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨468, true, (3781/31250)⟩, ⟨36, true, (57691/200000)⟩, ⟨156, true, (44493/200000)⟩, ⟨479, true, (208307/1000000)⟩, ⟨457, true, (25489/200000)⟩, ⟨368, true, (15427/125000)⟩, ⟨17, true, (31233/250000)⟩, ⟨467, true, (10151/100000)⟩, ⟨267, true, (126309/1000000)⟩, ⟨567, true, (121961/1000000)⟩, ⟨13, true, (43943/125000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16107147/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 25, 29, 33, 34, 35, 36, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 54, 56, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [13, 36, 14, 35, 24, 57, 46], ⟨679, true, (20553/200000)⟩⟩, ⟨.polynomial 68, [79, 57, 22, 34, 39, 2, 42], ⟨68, true, (8281/50000)⟩⟩, ⟨.polynomial 69, [15, 10, 66, 22, 69, 57, 45], ⟨789, true, (171133/1000000)⟩⟩, ⟨.polynomial 28, [9, 80, 75], ⟨24, true, (47697/125000)⟩⟩, ⟨.polynomial 31, [80, 38, 15], ⟨15, true, (392549/1000000)⟩⟩, ⟨.polynomial 70, [39, 8, 60], ⟨18, true, (111557/250000)⟩⟩, ⟨.polynomial 33, [23, 77, 72], ⟨235, true, (164523/500000)⟩⟩, ⟨.polynomial 34, [17, 77, 70], ⟨239, true, (357777/1000000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (357777/1000000)⟩, ⟨235, true, (164523/500000)⟩, ⟨18, true, (111557/250000)⟩, ⟨15, true, (392549/1000000)⟩, ⟨24, true, (47697/125000)⟩, ⟨789, true, (171133/1000000)⟩, ⟨68, true, (8281/50000)⟩, ⟨679, true, (20553/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [54, 80, 15], ⟨126, false, (76667/125000)⟩⟩, ⟨.polynomial 35, [28, 45, 66], ⟨126, true, (165889/500000)⟩⟩, ⟨.polynomial 38, [76, 19, 47], ⟨357, true, (188243/500000)⟩⟩, ⟨.polynomial 39, [76, 20, 68], ⟨136, true, (13901/40000)⟩⟩, ⟨.polynomial 40, [77, 20, 67], ⟨138, true, (9887/25000)⟩⟩, ⟨.polynomial 41, [20, 41, 69], ⟨148, true, (384151/1000000)⟩⟩, ⟨.polynomial 72, [44, 15, 70], ⟨158, true, (41941/100000)⟩⟩, ⟨.polynomial 73, [8, 62], ⟨234, true, (19153/125000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (19153/125000)⟩, ⟨158, true, (41941/100000)⟩, ⟨148, true, (384151/1000000)⟩, ⟨138, true, (9887/25000)⟩, ⟨136, true, (13901/40000)⟩, ⟨357, true, (188243/500000)⟩, ⟨126, true, (165889/500000)⟩, ⟨126, false, (76667/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [11], ⟨13, true, (392549/1000000)⟩⟩, ⟨.polynomial 74, [39], ⟨345, false, (278189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 34, 95, 47, 94, 7, 50], ⟨567, true, (137229/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 30, 53, 95, 15, 92, 44], ⟨247, true, (182827/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 31, 54, 96, 26, 91, 10], ⟨267, true, (30757/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 32, 55, 97, 98, 82, 28], ⟨467, true, (1623/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 29, 12, 94, 96, 90, 9], ⟨368, true, (62547/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 35, 42, 3, 97, 91, 10], ⟨378, true, (219187/1000000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (219187/1000000)⟩, ⟨368, true, (62547/500000)⟩, ⟨467, true, (1623/15625)⟩, ⟨267, true, (30757/200000)⟩, ⟨247, true, (182827/500000)⟩, ⟨567, true, (137229/1000000)⟩, ⟨345, false, (278189/1000000)⟩, ⟨13, true, (392549/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [69, 55, 94, 4, 49, 38], ⟨127, true, (58187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [70, 56, 95, 5, 70], ⟨479, false, (417841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [70, 23, 96, 28, 105, 20, 101], ⟨17, true, (130479/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 24, 97, 29, 100, 87, 86], ⟨457, true, (25863/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [71, 35, 16, 44, 108, 24, 107], ⟨26, true, (103709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [56, 7, 38, 45, 51, 91, 40], ⟨156, true, (239107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [71, 0, 18, 96, 108, 13], ⟨36, true, (302983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [72, 1, 19, 97, 24, 49], ⟨236, true, (30429/200000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (30429/200000)⟩, ⟨36, true, (302983/1000000)⟩, ⟨156, true, (239107/1000000)⟩, ⟨26, true, (103709/500000)⟩, ⟨457, true, (25863/200000)⟩, ⟨17, true, (130479/1000000)⟩, ⟨479, false, (417841/1000000)⟩, ⟨127, true, (58187/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨236, true, (30429/200000)⟩, ⟨36, true, (302983/1000000)⟩, ⟨156, true, (239107/1000000)⟩, ⟨26, true, (103709/500000)⟩, ⟨457, true, (25863/200000)⟩, ⟨17, true, (130479/1000000)⟩, ⟨479, false, (417841/1000000)⟩, ⟨127, true, (58187/500000)⟩, ⟨378, true, (219187/1000000)⟩, ⟨368, true, (62547/500000)⟩, ⟨467, true, (1623/15625)⟩, ⟨267, true, (30757/200000)⟩, ⟨247, true, (182827/500000)⟩, ⟨567, true, (137229/1000000)⟩, ⟨345, false, (278189/1000000)⟩, ⟨13, true, (392549/1000000)⟩, ⟨234, true, (19153/125000)⟩, ⟨158, true, (41941/100000)⟩, ⟨148, true, (384151/1000000)⟩, ⟨136, true, (13901/40000)⟩, ⟨126, false, (76667/125000)⟩, ⟨239, true, (357777/1000000)⟩, ⟨68, true, (8281/50000)⟩, ⟨679, true, (20553/200000)⟩, ⟨257, true, (46373/250000)⟩, ⟨568, true, (20789/200000)⟩, ⟨47, true, (72447/500000)⟩, ⟨56, true, (183419/1000000)⟩, ⟨146, true, (170159/1000000)⟩, ⟨367, true, (6461/40000)⟩, ⟨149, true, (113731/1000000)⟩, ⟨358, true, (65857/500000)⟩, ⟨478, true, (157751/500000)⟩, ⟨135, true, (721811/1000000)⟩, ⟨134, true, (8767/12500)⟩, ⟨357, false, (23529/40000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16107147/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 30, 31, 32, 33, 36, 37, 39, 41, 45, 47, 52, 54, 55, 58, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [35, 13, 29, 64, 66, 58, 32], ⟨468, true, (64089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [36, 14, 30, 65, 63, 57, 53], ⟨169, true, (17049/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [39, 55, 10, 65, 41, 33], ⟨357, false, (292663/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [40, 56, 11, 66, 37, 21], ⟨147, true, (167701/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [41, 57, 12, 67, 37, 21], ⟨157, true, (176307/1000000)⟩⟩, ⟨.polynomial 43, [15, 60], ⟨124, true, (351861/500000)⟩⟩, ⟨.polynomial 44, [16, 29], ⟨249, true, (713487/1000000)⟩⟩, ⟨.polynomial 45, [17, 62], ⟨134, true, (351861/500000)⟩⟩]
def state17 : List Endpoint := [⟨134, true, (351861/500000)⟩, ⟨249, true, (713487/1000000)⟩, ⟨124, true, (351861/500000)⟩, ⟨157, true, (176307/1000000)⟩, ⟨147, true, (167701/1000000)⟩, ⟨357, false, (292663/500000)⟩, ⟨169, true, (17049/125000)⟩, ⟨468, true, (64089/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [21, 63], ⟨135, true, (737079/1000000)⟩⟩, ⟨.polynomial 0, [12, 84, 79], ⟨24, true, (196709/500000)⟩⟩, ⟨.polynomial 47, [36, 15, 6], ⟨14, true, (221537/500000)⟩⟩, ⟨.polynomial 48, [86, 33, 10], ⟨48, true, (193399/500000)⟩⟩, ⟨.polynomial 49, [86, 17, 7], ⟨15, true, (199893/500000)⟩⟩, ⟨.polynomial 50, [13, 82, 77], ⟨235, true, (67629/200000)⟩⟩, ⟨.polynomial 75, [38, 21, 9], ⟨125, true, (478173/1000000)⟩⟩, ⟨.polynomial 51, [78, 23, 68], ⟨138, true, (405187/1000000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (405187/1000000)⟩, ⟨125, true, (478173/1000000)⟩, ⟨235, true, (67629/200000)⟩, ⟨15, true, (199893/500000)⟩, ⟨48, true, (193399/500000)⟩, ⟨14, true, (221537/500000)⟩, ⟨24, true, (196709/500000)⟩, ⟨135, true, (737079/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [44, 15, 70], ⟨148, true, (391337/1000000)⟩⟩, ⟨.polynomial 53, [27, 16, 68], ⟨478, true, (6501/20000)⟩⟩, ⟨.polynomial 54, [20, 43, 72], ⟨158, true, (109013/250000)⟩⟩, ⟨.polynomial 55, [9, 4, 96, 90, 63], ⟨25, true, (244233/1000000)⟩⟩, ⟨.polynomial 56, [98, 11, 35, 6, 69], ⟨123, true, (229649/1000000)⟩⟩, ⟨.polynomial 58, [7, 40, 0, 85, 60], ⟨236, true, (158439/1000000)⟩⟩, ⟨.polynomial 6, [89, 41, 14, 86, 61], ⟨346, true, (123637/1000000)⟩⟩, ⟨.polynomial 7, [90, 7, 89, 14, 64], ⟨358, true, (135301/1000000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (135301/1000000)⟩, ⟨346, true, (123637/1000000)⟩, ⟨236, true, (158439/1000000)⟩, ⟨123, true, (229649/1000000)⟩, ⟨25, true, (244233/1000000)⟩, ⟨158, true, (109013/250000)⟩, ⟨478, true, (6501/20000)⟩, ⟨148, true, (391337/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [14, 84, 13, 95, 68], ⟨45, true, (24559/125000)⟩⟩, ⟨.polynomial 76, [41, 83, 96, 91, 39], ⟨248, true, (72247/500000)⟩⟩, ⟨.polynomial 9, [103, 56, 99, 20, 74], ⟨129, true, (100961/1000000)⟩⟩, ⟨.polynomial 10, [19, 83, 89, 87, 66], ⟨149, true, (113981/1000000)⟩⟩, ⟨.polynomial 11, [20, 81, 91, 11, 65], ⟨147, true, (21147/125000)⟩⟩, ⟨.polynomial 12, [20, 82, 92, 10, 66], ⟨157, true, (181237/1000000)⟩⟩, ⟨.polynomial 77, [42, 82, 98, 1, 36], ⟨127, true, (59519/500000)⟩⟩, ⟨.polynomial 16, [92, 11, 99, 107, 52, 105, 77], ⟨237, true, (35541/200000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (35541/200000)⟩, ⟨127, true, (59519/500000)⟩, ⟨157, true, (181237/1000000)⟩, ⟨147, true, (21147/125000)⟩, ⟨149, true, (113981/1000000)⟩, ⟨129, true, (100961/1000000)⟩, ⟨248, true, (72247/500000)⟩, ⟨45, true, (24559/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [51, 106, 87, 108, 95, 59, 79], ⟨367, true, (167691/1000000)⟩⟩, ⟨.polynomial 61, [88, 100, 43, 24, 4, 97, 30], ⟨146, true, (35461/200000)⟩⟩, ⟨.polynomial 62, [24, 53, 104, 49, 109, 13, 75], ⟨26, true, (111003/500000)⟩⟩, ⟨.polynomial 63, [10, 54, 94, 50, 110, 26, 76], ⟨56, true, (98879/500000)⟩⟩, ⟨.polynomial 64, [11, 99, 40, 51, 110, 28, 75], ⟨47, true, (15343/100000)⟩⟩, ⟨.polynomial 65, [0, 21, 19, 52, 25, 100, 78], ⟨78, true, (128773/500000)⟩⟩, ⟨.polynomial 66, [50, 22, 20, 17, 12, 101, 79], ⟨278, true, (67383/250000)⟩⟩, ⟨.polynomial 67, [22, 103, 23, 98, 105, 41, 80], ⟨568, true, (21977/200000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (21977/200000)⟩, ⟨278, true, (67383/250000)⟩, ⟨78, true, (128773/500000)⟩, ⟨47, true, (15343/100000)⟩, ⟨56, true, (98879/500000)⟩, ⟨26, true, (111003/500000)⟩, ⟨146, true, (35461/200000)⟩, ⟨367, true, (167691/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨568, true, (21977/200000)⟩, ⟨278, true, (67383/250000)⟩, ⟨78, true, (128773/500000)⟩, ⟨47, true, (15343/100000)⟩, ⟨56, true, (98879/500000)⟩, ⟨26, true, (111003/500000)⟩, ⟨146, true, (35461/200000)⟩, ⟨367, true, (167691/1000000)⟩, ⟨237, true, (35541/200000)⟩, ⟨127, true, (59519/500000)⟩, ⟨157, true, (181237/1000000)⟩, ⟨147, true, (21147/125000)⟩, ⟨149, true, (113981/1000000)⟩, ⟨129, true, (100961/1000000)⟩, ⟨358, true, (135301/1000000)⟩, ⟨346, true, (123637/1000000)⟩, ⟨236, true, (158439/1000000)⟩, ⟨123, true, (229649/1000000)⟩, ⟨478, true, (6501/20000)⟩, ⟨138, true, (405187/1000000)⟩, ⟨15, true, (199893/500000)⟩, ⟨24, true, (196709/500000)⟩, ⟨135, true, (737079/1000000)⟩, ⟨134, true, (351861/500000)⟩, ⟨249, true, (713487/1000000)⟩, ⟨124, true, (351861/500000)⟩, ⟨357, false, (292663/500000)⟩, ⟨169, true, (17049/125000)⟩, ⟨468, true, (64089/500000)⟩, ⟨36, true, (302983/1000000)⟩, ⟨156, true, (239107/1000000)⟩, ⟨457, true, (25863/200000)⟩, ⟨17, true, (130479/1000000)⟩, ⟨378, true, (219187/1000000)⟩, ⟨368, true, (62547/500000)⟩, ⟨467, true, (1623/15625)⟩, ⟨267, true, (30757/200000)⟩, ⟨247, true, (182827/500000)⟩, ⟨567, true, (137229/1000000)⟩, ⟨13, true, (392549/1000000)⟩, ⟨126, false, (76667/125000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (16107147/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 22, 24, 27, 30, 31, 32, 33, 34, 37, 38, 39, 41, 42, 44, 45, 48, 49, 50, 51, 52, 53, 55, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [21, 10, 25, 79, 82, 31, 53], ⟨257, true, (98789/500000)⟩⟩, ⟨.polynomial 78, [38, 28, 74, 7, 25, 61, 41], ⟨479, true, (216383/1000000)⟩⟩, ⟨.polynomial 26, [14, 38, 15, 37, 26, 62, 51], ⟨679, true, (107667/1000000)⟩⟩, ⟨.polynomial 68, [84, 62, 23, 37, 42, 3, 47], ⟨68, true, (35241/200000)⟩⟩, ⟨.polynomial 69, [16, 37, 71, 22, 74, 62, 50], ⟨789, true, (87747/500000)⟩⟩, ⟨.polynomial 28, [10, 85, 80], ⟨24, true, (204003/500000)⟩⟩, ⟨.polynomial 31, [85, 38, 16], ⟨15, true, (101179/250000)⟩⟩, ⟨.polynomial 70, [39, 9, 65], ⟨18, true, (19241/40000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (19241/40000)⟩, ⟨15, true, (101179/250000)⟩, ⟨24, true, (204003/500000)⟩, ⟨789, true, (87747/500000)⟩, ⟨68, true, (35241/200000)⟩, ⟨679, true, (107667/1000000)⟩, ⟨479, true, (216383/1000000)⟩, ⟨257, true, (98789/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [24, 82, 77], ⟨235, true, (344439/1000000)⟩⟩, ⟨.polynomial 34, [17, 82, 75], ⟨239, true, (72741/200000)⟩⟩, ⟨.polynomial 71, [59, 85, 16], ⟨126, false, (60619/100000)⟩⟩, ⟨.polynomial 35, [20, 47, 71], ⟨126, true, (365823/1000000)⟩⟩, ⟨.polynomial 79, [58, 57, 31], ⟨148, false, (145599/200000)⟩⟩, ⟨.polynomial 38, [82, 20, 51], ⟨357, true, (2487/6250)⟩⟩, ⟨.polynomial 39, [82, 21, 74], ⟨136, true, (353691/1000000)⟩⟩, ⟨.polynomial 41, [21, 43, 74], ⟨148, true, (398483/1000000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (398483/1000000)⟩, ⟨136, true, (353691/1000000)⟩, ⟨357, true, (2487/6250)⟩, ⟨148, false, (145599/200000)⟩, ⟨126, true, (365823/1000000)⟩, ⟨126, false, (60619/100000)⟩, ⟨239, true, (72741/200000)⟩, ⟨235, true, (344439/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [46, 16, 75], ⟨158, true, (55249/125000)⟩⟩, ⟨.polynomial 73, [8, 67], ⟨234, true, (20049/125000)⟩⟩, ⟨.polynomial 42, [11], ⟨13, true, (101179/250000)⟩⟩, ⟨.polynomial 74, [41], ⟨345, false, (262921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 35, 100, 49, 99, 6, 51], ⟨567, true, (140957/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 31, 53, 100, 15, 97, 46], ⟨247, true, (374273/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 32, 54, 101, 27, 96, 10], ⟨267, true, (166869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 33, 55, 102, 103, 87, 29], ⟨467, true, (104879/1000000)⟩⟩]
def state24 : List Endpoint := [⟨467, true, (104879/1000000)⟩, ⟨267, true, (166869/1000000)⟩, ⟨247, true, (374273/1000000)⟩, ⟨567, true, (140957/1000000)⟩, ⟨345, false, (262921/1000000)⟩, ⟨13, true, (101179/250000)⟩, ⟨234, true, (20049/125000)⟩, ⟨158, true, (55249/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 30, 12, 99, 101, 95, 43], ⟨368, true, (31531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 36, 34, 3, 102, 96, 44], ⟨378, true, (226307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [74, 24, 99, 4, 74], ⟨479, false, (204611/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [74, 22, 100, 28, 103, 90, 89], ⟨457, true, (130241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [69, 4, 35, 43, 50, 93, 38], ⟨156, true, (48881/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [73, 0, 14, 98, 110, 10], ⟨36, true, (308911/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [74, 1, 15, 99, 21, 47], ⟨236, true, (81679/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [75, 2, 16, 100, 103, 54], ⟨346, true, (62253/500000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (62253/500000)⟩, ⟨236, true, (81679/500000)⟩, ⟨36, true, (308911/1000000)⟩, ⟨156, true, (48881/200000)⟩, ⟨457, true, (130241/1000000)⟩, ⟨479, false, (204611/500000)⟩, ⟨378, true, (226307/1000000)⟩, ⟨368, true, (31531/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨346, true, (62253/500000)⟩, ⟨236, true, (81679/500000)⟩, ⟨36, true, (308911/1000000)⟩, ⟨156, true, (48881/200000)⟩, ⟨457, true, (130241/1000000)⟩, ⟨479, false, (204611/500000)⟩, ⟨378, true, (226307/1000000)⟩, ⟨368, true, (31531/250000)⟩, ⟨467, true, (104879/1000000)⟩, ⟨267, true, (166869/1000000)⟩, ⟨247, true, (374273/1000000)⟩, ⟨567, true, (140957/1000000)⟩, ⟨345, false, (262921/1000000)⟩, ⟨13, true, (101179/250000)⟩, ⟨234, true, (20049/125000)⟩, ⟨158, true, (55249/125000)⟩, ⟨148, true, (398483/1000000)⟩, ⟨136, true, (353691/1000000)⟩, ⟨148, false, (145599/200000)⟩, ⟨126, false, (60619/100000)⟩, ⟨239, true, (72741/200000)⟩, ⟨18, true, (19241/40000)⟩, ⟨24, true, (204003/500000)⟩, ⟨68, true, (35241/200000)⟩, ⟨679, true, (107667/1000000)⟩, ⟨257, true, (98789/500000)⟩, ⟨568, true, (21977/200000)⟩, ⟨78, true, (128773/500000)⟩, ⟨47, true, (15343/100000)⟩, ⟨56, true, (98879/500000)⟩, ⟨146, true, (35461/200000)⟩, ⟨367, true, (167691/1000000)⟩, ⟨127, true, (59519/500000)⟩, ⟨149, true, (113981/1000000)⟩, ⟨358, true, (135301/1000000)⟩, ⟨478, true, (6501/20000)⟩, ⟨135, true, (737079/1000000)⟩, ⟨134, true, (351861/500000)⟩, ⟨357, false, (292663/500000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 26, 28, 29, 31, 32, 34, 35, 36, 38, 39, 41, 44, 46, 50, 54, 55, 58, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [38, 11, 31, 66, 68, 60, 35], ⟨468, true, (129869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [39, 12, 32, 67, 65, 59, 55], ⟨169, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [42, 57, 8, 67, 15, 23], ⟨17, true, (68419/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [43, 58, 9, 68, 45, 37], ⟨357, false, (146193/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [44, 59, 10, 69, 41, 20], ⟨147, true, (4257/25000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [45, 60, 11, 70, 41, 20], ⟨157, true, (36431/200000)⟩⟩, ⟨.polynomial 43, [14, 63], ⟨124, true, (704729/1000000)⟩⟩, ⟨.polynomial 44, [15, 31], ⟨249, true, (179849/250000)⟩⟩]
def state26 : List Endpoint := [⟨249, true, (179849/250000)⟩, ⟨124, true, (704729/1000000)⟩, ⟨157, true, (36431/200000)⟩, ⟨147, true, (4257/25000)⟩, ⟨357, false, (146193/250000)⟩, ⟨17, true, (68419/500000)⟩, ⟨169, true, (2153/15625)⟩, ⟨468, true, (129869/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [16, 65], ⟨134, true, (704729/1000000)⟩⟩, ⟨.polynomial 46, [20, 66], ⟨135, true, (740807/1000000)⟩⟩, ⟨.polynomial 80, [12, 87, 10], ⟨34, true, (526417/1000000)⟩⟩, ⟨.polynomial 47, [39, 8, 6], ⟨14, true, (115137/250000)⟩⟩, ⟨.polynomial 48, [89, 35, 11], ⟨48, true, (199537/500000)⟩⟩, ⟨.polynomial 49, [89, 10, 7], ⟨15, true, (411993/1000000)⟩⟩, ⟨.polynomial 81, [11, 41, 69], ⟨18, true, (60923/125000)⟩⟩, ⟨.polynomial 50, [16, 86, 81], ⟨235, true, (174679/500000)⟩⟩]
def state27 : List Endpoint := [⟨235, true, (174679/500000)⟩, ⟨18, true, (60923/125000)⟩, ⟨15, true, (411993/1000000)⟩, ⟨48, true, (199537/500000)⟩, ⟨14, true, (115137/250000)⟩, ⟨34, true, (526417/1000000)⟩, ⟨135, true, (740807/1000000)⟩, ⟨134, true, (704729/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [41, 48, 10], ⟨125, true, (498771/1000000)⟩⟩, ⟨.polynomial 51, [82, 23, 72], ⟨138, true, (412307/1000000)⟩⟩, ⟨.polynomial 52, [48, 17, 74], ⟨148, true, (200087/500000)⟩⟩, ⟨.polynomial 53, [27, 18, 72], ⟨478, true, (81937/250000)⟩⟩, ⟨.polynomial 54, [23, 46, 76], ⟨158, true, (44729/100000)⟩⟩, ⟨.polynomial 55, [43, 4, 100, 94, 67], ⟨25, true, (261779/1000000)⟩⟩, ⟨.polynomial 56, [102, 12, 35, 6, 73], ⟨123, true, (239917/1000000)⟩⟩, ⟨.polynomial 58, [7, 40, 0, 89, 65], ⟨236, true, (5201/31250)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (5201/31250)⟩, ⟨123, true, (239917/1000000)⟩, ⟨25, true, (261779/1000000)⟩, ⟨158, true, (44729/100000)⟩, ⟨478, true, (81937/250000)⟩, ⟨148, true, (200087/500000)⟩, ⟨138, true, (412307/1000000)⟩, ⟨125, true, (498771/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [93, 41, 15, 90, 66], ⟨346, true, (124613/1000000)⟩⟩, ⟨.polynomial 7, [94, 7, 93, 15, 68], ⟨358, true, (1367/10000)⟩⟩, ⟨.polynomial 59, [48, 88, 14, 99, 72], ⟨45, true, (20409/100000)⟩⟩, ⟨.polynomial 76, [41, 87, 100, 95, 39], ⟨248, true, (155421/1000000)⟩⟩, ⟨.polynomial 82, [40, 46, 96, 90, 19], ⟨458, false, (255303/1000000)⟩⟩, ⟨.polynomial 9, [108, 62, 104, 22, 79], ⟨129, true, (101117/1000000)⟩⟩, ⟨.polynomial 83, [43, 85, 15, 95, 70], ⟨17, true, (137821/1000000)⟩⟩, ⟨.polynomial 10, [22, 89, 95, 93, 73], ⟨149, true, (14261/125000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (14261/125000)⟩, ⟨17, true, (137821/1000000)⟩, ⟨129, true, (101117/1000000)⟩, ⟨458, false, (255303/1000000)⟩, ⟨248, true, (155421/1000000)⟩, ⟨45, true, (20409/100000)⟩, ⟨358, true, (1367/10000)⟩, ⟨346, true, (124613/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 11, [23, 87, 97, 13, 72], ⟨147, true, (170697/1000000)⟩⟩, ⟨.polynomial 12, [23, 88, 98, 12, 73], ⟨157, true, (183549/1000000)⟩⟩, ⟨.polynomial 77, [44, 88, 104, 1, 39], ⟨127, true, (2477/20000)⟩⟩, ⟨.polynomial 16, [98, 13, 105, 113, 55, 111, 83], ⟨237, true, (181013/1000000)⟩⟩, ⟨.polynomial 17, [53, 112, 93, 114, 101, 65, 85], ⟨367, true, (170581/1000000)⟩⟩, ⟨.polynomial 62, [59, 54, 109, 50, 114, 14, 80], ⟨26, true, (2913/12500)⟩⟩, ⟨.polynomial 63, [11, 55, 99, 51, 115, 28, 81], ⟨56, true, (203901/1000000)⟩⟩, ⟨.polynomial 64, [12, 104, 43, 52, 115, 30, 81], ⟨47, true, (156567/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (156567/1000000)⟩, ⟨56, true, (203901/1000000)⟩, ⟨26, true, (2913/12500)⟩, ⟨367, true, (170581/1000000)⟩, ⟨237, true, (181013/1000000)⟩, ⟨127, true, (2477/20000)⟩, ⟨157, true, (183549/1000000)⟩, ⟨147, true, (170697/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨47, true, (156567/1000000)⟩, ⟨56, true, (203901/1000000)⟩, ⟨26, true, (2913/12500)⟩, ⟨367, true, (170581/1000000)⟩, ⟨237, true, (181013/1000000)⟩, ⟨127, true, (2477/20000)⟩, ⟨157, true, (183549/1000000)⟩, ⟨147, true, (170697/1000000)⟩, ⟨149, true, (14261/125000)⟩, ⟨17, true, (137821/1000000)⟩, ⟨129, true, (101117/1000000)⟩, ⟨458, false, (255303/1000000)⟩, ⟨248, true, (155421/1000000)⟩, ⟨358, true, (1367/10000)⟩, ⟨346, true, (124613/1000000)⟩, ⟨236, true, (5201/31250)⟩, ⟨123, true, (239917/1000000)⟩, ⟨478, true, (81937/250000)⟩, ⟨148, true, (200087/500000)⟩, ⟨138, true, (412307/1000000)⟩, ⟨15, true, (411993/1000000)⟩, ⟨48, true, (199537/500000)⟩, ⟨14, true, (115137/250000)⟩, ⟨34, true, (526417/1000000)⟩, ⟨135, true, (740807/1000000)⟩, ⟨134, true, (704729/1000000)⟩, ⟨249, true, (179849/250000)⟩, ⟨124, true, (704729/1000000)⟩, ⟨357, false, (146193/250000)⟩, ⟨169, true, (2153/15625)⟩, ⟨468, true, (129869/1000000)⟩, ⟨36, true, (308911/1000000)⟩, ⟨156, true, (48881/200000)⟩, ⟨457, true, (130241/1000000)⟩, ⟨378, true, (226307/1000000)⟩, ⟨368, true, (31531/250000)⟩, ⟨467, true, (104879/1000000)⟩, ⟨267, true, (166869/1000000)⟩, ⟨247, true, (374273/1000000)⟩, ⟨567, true, (140957/1000000)⟩, ⟨13, true, (101179/250000)⟩, ⟨126, false, (60619/100000)⟩, ⟨24, true, (204003/500000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 36, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 53, 59, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [0, 19, 17, 40, 21, 69, 47], ⟨78, true, (267329/1000000)⟩⟩, ⟨.polynomial 66, [39, 20, 18, 17, 13, 70, 48], ⟨278, true, (282263/1000000)⟩⟩, ⟨.polynomial 84, [26, 83, 22, 16, 42, 67, 57], ⟨146, true, (180119/1000000)⟩⟩, ⟨.polynomial 67, [21, 73, 22, 68, 75, 35, 50], ⟨568, true, (5607/50000)⟩⟩, ⟨.polynomial 23, [46, 10, 31, 84, 87, 37, 58], ⟨257, true, (202581/1000000)⟩⟩, ⟨.polynomial 78, [43, 34, 79, 2, 31, 66, 46], ⟨479, true, (55769/250000)⟩⟩, ⟨.polynomial 26, [14, 43, 16, 42, 32, 67, 56], ⟨679, true, (2203/20000)⟩⟩, ⟨.polynomial 85, [30, 67, 29, 42, 47, 37, 54], ⟨68, true, (45523/250000)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (45523/250000)⟩, ⟨679, true, (2203/20000)⟩, ⟨479, true, (55769/250000)⟩, ⟨257, true, (202581/1000000)⟩, ⟨568, true, (5607/50000)⟩, ⟨146, true, (180119/1000000)⟩, ⟨278, true, (282263/1000000)⟩, ⟨78, true, (267329/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 69, [16, 42, 76, 25, 79, 67, 55], ⟨789, true, (88653/500000)⟩⟩, ⟨.polynomial 28, [11, 90, 85], ⟨24, true, (2619/6250)⟩⟩, ⟨.polynomial 31, [90, 19, 16], ⟨15, true, (41437/100000)⟩⟩, ⟨.polynomial 70, [20, 10, 70], ⟨18, true, (9963/20000)⟩⟩, ⟨.polynomial 33, [27, 87, 82], ⟨235, true, (22027/62500)⟩⟩, ⟨.polynomial 34, [17, 87, 80], ⟨239, true, (367013/1000000)⟩⟩, ⟨.polynomial 71, [64, 90, 11], ⟨126, false, (37711/62500)⟩⟩, ⟨.polynomial 35, [20, 52, 76], ⟨126, true, (383719/1000000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (383719/1000000)⟩, ⟨126, false, (37711/62500)⟩, ⟨239, true, (367013/1000000)⟩, ⟨235, true, (22027/62500)⟩, ⟨18, true, (9963/20000)⟩, ⟨15, true, (41437/100000)⟩, ⟨24, true, (2619/6250)⟩, ⟨789, true, (88653/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [86, 19, 55], ⟨357, true, (202269/500000)⟩⟩, ⟨.polynomial 39, [86, 20, 78], ⟨136, true, (356581/1000000)⟩⟩, ⟨.polynomial 41, [15, 48, 78], ⟨148, true, (100747/250000)⟩⟩, ⟨.polynomial 72, [51, 15, 79], ⟨158, true, (89909/200000)⟩⟩, ⟨.polynomial 73, [7, 71], ⟨234, true, (82057/500000)⟩⟩, ⟨.polynomial 86, [32], ⟨348, false, (255303/1000000)⟩⟩, ⟨.polynomial 42, [11], ⟨13, true, (41437/100000)⟩⟩, ⟨.polynomial 74, [47], ⟨345, false, (259193/1000000)⟩⟩]
def state33 : List Endpoint := [⟨345, false, (259193/1000000)⟩, ⟨13, true, (41437/100000)⟩, ⟨348, false, (255303/1000000)⟩, ⟨234, true, (82057/500000)⟩, ⟨158, true, (89909/200000)⟩, ⟨148, true, (100747/250000)⟩, ⟨136, true, (356581/1000000)⟩, ⟨357, true, (202269/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 38, 105, 55, 104, 7, 57], ⟨567, true, (71159/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [78, 31, 34, 105, 15, 102, 52], ⟨247, true, (23621/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [79, 32, 35, 106, 28, 101, 10], ⟨267, true, (172911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 33, 36, 107, 108, 92, 24], ⟨467, true, (26319/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 25, 12, 104, 106, 100, 47], ⟨368, true, (126879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 36, 34, 3, 107, 101, 48], ⟨378, true, (115341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [79, 24, 104, 4, 79], ⟨479, false, (405559/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 22, 105, 29, 108, 95, 94], ⟨457, true, (209/1600)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (209/1600)⟩, ⟨479, false, (405559/1000000)⟩, ⟨378, true, (115341/500000)⟩, ⟨368, true, (126879/1000000)⟩, ⟨467, true, (26319/250000)⟩, ⟨267, true, (172911/1000000)⟩, ⟨247, true, (23621/62500)⟩, ⟨567, true, (71159/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨457, true, (209/1600)⟩, ⟨479, false, (405559/1000000)⟩, ⟨378, true, (115341/500000)⟩, ⟨368, true, (126879/1000000)⟩, ⟨467, true, (26319/250000)⟩, ⟨267, true, (172911/1000000)⟩, ⟨247, true, (23621/62500)⟩, ⟨567, true, (71159/500000)⟩, ⟨345, false, (259193/1000000)⟩, ⟨13, true, (41437/100000)⟩, ⟨348, false, (255303/1000000)⟩, ⟨234, true, (82057/500000)⟩, ⟨158, true, (89909/200000)⟩, ⟨148, true, (100747/250000)⟩, ⟨136, true, (356581/1000000)⟩, ⟨126, false, (37711/62500)⟩, ⟨239, true, (367013/1000000)⟩, ⟨235, true, (22027/62500)⟩, ⟨18, true, (9963/20000)⟩, ⟨24, true, (2619/6250)⟩, ⟨68, true, (45523/250000)⟩, ⟨679, true, (2203/20000)⟩, ⟨257, true, (202581/1000000)⟩, ⟨568, true, (5607/50000)⟩, ⟨146, true, (180119/1000000)⟩, ⟨78, true, (267329/1000000)⟩, ⟨47, true, (156567/1000000)⟩, ⟨56, true, (203901/1000000)⟩, ⟨367, true, (170581/1000000)⟩, ⟨127, true, (2477/20000)⟩, ⟨157, true, (183549/1000000)⟩, ⟨149, true, (14261/125000)⟩, ⟨358, true, (1367/10000)⟩, ⟨346, true, (124613/1000000)⟩, ⟨123, true, (239917/1000000)⟩, ⟨478, true, (81937/250000)⟩, ⟨135, true, (740807/1000000)⟩, ⟨134, true, (704729/1000000)⟩, ⟨357, false, (146193/250000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 27, 28, 29, 31, 32, 33, 35, 37, 38, 40, 45, 46, 48, 49, 56, 57, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [39, 4, 28, 33, 36, 62, 30], ⟨156, true, (246063/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 0, 15, 67, 79, 10], ⟨36, true, (312109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [44, 1, 16, 68, 19, 36], ⟨236, true, (84417/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [45, 2, 17, 69, 72, 40], ⟨346, true, (6251/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [42, 11, 32, 70, 72, 64, 39], ⟨468, true, (130333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [43, 12, 33, 71, 69, 63, 59], ⟨169, true, (138267/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [46, 61, 8, 71, 15, 24], ⟨17, true, (5639/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [47, 62, 9, 72, 49, 39], ⟨357, false, (116911/200000)⟩⟩]
def state35 : List Endpoint := [⟨357, false, (116911/200000)⟩, ⟨17, true, (5639/40000)⟩, ⟨169, true, (138267/1000000)⟩, ⟨468, true, (130333/1000000)⟩, ⟨346, true, (6251/50000)⟩, ⟨236, true, (84417/500000)⟩, ⟨36, true, (312109/1000000)⟩, ⟨156, true, (246063/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [48, 63, 10, 73, 45, 21], ⟨147, true, (171131/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [49, 64, 11, 74, 45, 21], ⟨157, true, (91949/500000)⟩⟩, ⟨.polynomial 43, [14, 67], ⟨124, true, (352563/500000)⟩⟩, ⟨.polynomial 44, [15, 32], ⟨249, true, (180569/250000)⟩⟩, ⟨.polynomial 45, [16, 69], ⟨134, true, (352563/500000)⟩⟩, ⟨.polynomial 46, [20, 70], ⟨135, true, (92771/125000)⟩⟩, ⟨.polynomial 80, [12, 91, 10], ⟨34, true, (530129/1000000)⟩⟩, ⟨.polynomial 47, [41, 8, 6], ⟨14, true, (468673/1000000)⟩⟩]
def state36 : List Endpoint := [⟨14, true, (468673/1000000)⟩, ⟨34, true, (530129/1000000)⟩, ⟨135, true, (92771/125000)⟩, ⟨134, true, (352563/500000)⟩, ⟨249, true, (180569/250000)⟩, ⟨124, true, (352563/500000)⟩, ⟨157, true, (91949/500000)⟩, ⟨147, true, (171131/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [93, 36, 11], ⟨48, true, (16217/40000)⟩⟩, ⟨.polynomial 49, [93, 10, 7], ⟨15, true, (417873/1000000)⟩⟩, ⟨.polynomial 81, [11, 43, 73], ⟨18, true, (62663/125000)⟩⟩, ⟨.polynomial 50, [16, 90, 85], ⟨235, true, (177417/500000)⟩⟩, ⟨.polynomial 75, [42, 49, 10], ⟨125, true, (510329/1000000)⟩⟩, ⟨.polynomial 51, [86, 23, 76], ⟨138, true, (208341/500000)⟩⟩, ⟨.polynomial 52, [46, 17, 78], ⟨148, true, (100863/250000)⟩⟩, ⟨.polynomial 53, [27, 18, 76], ⟨478, true, (328609/1000000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (328609/1000000)⟩, ⟨148, true, (100863/250000)⟩, ⟨138, true, (208341/500000)⟩, ⟨125, true, (510329/1000000)⟩, ⟨235, true, (177417/500000)⟩, ⟨18, true, (62663/125000)⟩, ⟨15, true, (417873/1000000)⟩, ⟨48, true, (16217/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [23, 47, 80], ⟨158, true, (451203/1000000)⟩⟩, ⟨.polynomial 55, [44, 4, 104, 98, 71], ⟨25, true, (17099/62500)⟩⟩, ⟨.polynomial 56, [106, 12, 35, 6, 77], ⟨123, true, (123249/500000)⟩⟩, ⟨.polynomial 58, [7, 41, 0, 93, 69], ⟨236, true, (17051/100000)⟩⟩, ⟨.polynomial 6, [97, 42, 15, 94, 70], ⟨346, true, (62531/500000)⟩⟩, ⟨.polynomial 7, [98, 7, 97, 15, 72], ⟨358, true, (137461/1000000)⟩⟩, ⟨.polynomial 59, [49, 92, 14, 103, 76], ⟨45, true, (208231/1000000)⟩⟩, ⟨.polynomial 76, [42, 91, 104, 99, 39], ⟨248, true, (158991/1000000)⟩⟩]
def state38 : List Endpoint := [⟨248, true, (158991/1000000)⟩, ⟨45, true, (208231/1000000)⟩, ⟨358, true, (137461/1000000)⟩, ⟨346, true, (62531/500000)⟩, ⟨236, true, (17051/100000)⟩, ⟨123, true, (123249/500000)⟩, ⟨25, true, (17099/62500)⟩, ⟨158, true, (451203/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 9, [111, 63, 107, 21, 82], ⟨129, true, (101179/1000000)⟩⟩, ⟨.polynomial 83, [42, 88, 14, 98, 73], ⟨17, true, (141463/1000000)⟩⟩, ⟨.polynomial 10, [21, 92, 98, 96, 76], ⟨149, true, (11413/100000)⟩⟩, ⟨.polynomial 11, [22, 90, 100, 12, 75], ⟨147, true, (2676/15625)⟩⟩, ⟨.polynomial 12, [22, 91, 101, 11, 76], ⟨157, true, (46091/250000)⟩⟩, ⟨.polynomial 77, [43, 91, 107, 1, 38], ⟨127, true, (62969/500000)⟩⟩, ⟨.polynomial 16, [101, 12, 108, 116, 54, 114, 86], ⟨237, true, (183143/1000000)⟩⟩, ⟨.polynomial 17, [53, 115, 96, 117, 104, 66, 88], ⟨367, true, (85927/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (85927/500000)⟩, ⟨237, true, (183143/1000000)⟩, ⟨127, true, (62969/500000)⟩, ⟨157, true, (46091/250000)⟩, ⟨147, true, (2676/15625)⟩, ⟨149, true, (11413/100000)⟩, ⟨17, true, (141463/1000000)⟩, ⟨129, true, (101179/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (85927/500000)⟩, ⟨237, true, (183143/1000000)⟩, ⟨127, true, (62969/500000)⟩, ⟨157, true, (46091/250000)⟩, ⟨147, true, (2676/15625)⟩, ⟨149, true, (11413/100000)⟩, ⟨17, true, (141463/1000000)⟩, ⟨129, true, (101179/1000000)⟩, ⟨248, true, (158991/1000000)⟩, ⟨45, true, (208231/1000000)⟩, ⟨358, true, (137461/1000000)⟩, ⟨346, true, (62531/500000)⟩, ⟨236, true, (17051/100000)⟩, ⟨123, true, (123249/500000)⟩, ⟨478, true, (328609/1000000)⟩, ⟨148, true, (100863/250000)⟩, ⟨138, true, (208341/500000)⟩, ⟨15, true, (417873/1000000)⟩, ⟨48, true, (16217/40000)⟩, ⟨14, true, (468673/1000000)⟩, ⟨34, true, (530129/1000000)⟩, ⟨135, true, (92771/125000)⟩, ⟨134, true, (352563/500000)⟩, ⟨249, true, (180569/250000)⟩, ⟨124, true, (352563/500000)⟩, ⟨357, false, (116911/200000)⟩, ⟨169, true, (138267/1000000)⟩, ⟨468, true, (130333/1000000)⟩, ⟨36, true, (312109/1000000)⟩, ⟨156, true, (246063/1000000)⟩, ⟨457, true, (209/1600)⟩, ⟨378, true, (115341/500000)⟩, ⟨368, true, (126879/1000000)⟩, ⟨467, true, (26319/250000)⟩, ⟨267, true, (172911/1000000)⟩, ⟨247, true, (23621/62500)⟩, ⟨567, true, (71159/500000)⟩, ⟨13, true, (41437/100000)⟩, ⟨348, false, (255303/1000000)⟩, ⟨136, true, (356581/1000000)⟩, ⟨126, false, (37711/62500)⟩, ⟨24, true, (2619/6250)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (857521811281/1568750000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 54, 55, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [41, 39, 75, 37, 80, 13, 46], ⟨26, true, (240597/1000000)⟩⟩, ⟨.polynomial 63, [10, 40, 65, 38, 81, 22, 47], ⟨56, true, (207427/1000000)⟩⟩, ⟨.polynomial 64, [11, 70, 32, 39, 81, 24, 47], ⟨47, true, (31733/200000)⟩⟩, ⟨.polynomial 65, [0, 19, 17, 40, 21, 71, 49], ⟨78, true, (136899/500000)⟩⟩, ⟨.polynomial 66, [39, 20, 18, 17, 12, 72, 50], ⟨278, true, (144477/500000)⟩⟩, ⟨.polynomial 84, [26, 85, 22, 16, 42, 69, 59], ⟨146, true, (182337/1000000)⟩⟩, ⟨.polynomial 67, [21, 75, 22, 70, 77, 35, 52], ⟨568, true, (14141/125000)⟩⟩, ⟨.polynomial 23, [48, 10, 31, 86, 89, 37, 60], ⟨257, true, (10291/50000)⟩⟩]
def state40 : List Endpoint := [⟨257, true, (10291/50000)⟩, ⟨568, true, (14141/125000)⟩, ⟨146, true, (182337/1000000)⟩, ⟨278, true, (144477/500000)⟩, ⟨78, true, (136899/500000)⟩, ⟨47, true, (31733/200000)⟩, ⟨56, true, (207427/1000000)⟩, ⟨26, true, (240597/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [43, 34, 81, 2, 31, 68, 48], ⟨479, true, (56509/250000)⟩⟩, ⟨.polynomial 26, [14, 43, 16, 42, 32, 69, 58], ⟨679, true, (13913/125000)⟩⟩, ⟨.polynomial 85, [30, 69, 29, 42, 47, 37, 56], ⟨68, true, (185709/1000000)⟩⟩, ⟨.polynomial 69, [16, 42, 78, 25, 81, 69, 57], ⟨789, true, (178161/1000000)⟩⟩, ⟨.polynomial 28, [11, 92, 87], ⟨24, true, (426597/1000000)⟩⟩, ⟨.polynomial 31, [92, 19, 16], ⟨15, true, (418827/1000000)⟩⟩, ⟨.polynomial 70, [20, 10, 72], ⟨18, true, (508261/1000000)⟩⟩, ⟨.polynomial 33, [27, 89, 84], ⟨235, true, (35651/100000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (35651/100000)⟩, ⟨18, true, (508261/1000000)⟩, ⟨15, true, (418827/1000000)⟩, ⟨24, true, (426597/1000000)⟩, ⟨789, true, (178161/1000000)⟩, ⟨68, true, (185709/1000000)⟩, ⟨679, true, (13913/125000)⟩, ⟨479, true, (56509/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [17, 89, 82], ⟨239, true, (369143/1000000)⟩⟩, ⟨.polynomial 71, [66, 92, 11], ⟨126, false, (300579/500000)⟩⟩, ⟨.polynomial 35, [20, 52, 78], ⟨126, true, (391849/1000000)⟩⟩, ⟨.polynomial 79, [65, 57, 35], ⟨148, false, (178779/250000)⟩⟩, ⟨.polynomial 38, [89, 20, 56], ⟨357, true, (101793/250000)⟩⟩, ⟨.polynomial 39, [89, 21, 81], ⟨136, true, (178927/500000)⟩⟩, ⟨.polynomial 41, [16, 49, 81], ⟨148, true, (40567/100000)⟩⟩, ⟨.polynomial 72, [52, 16, 82], ⟨158, true, (452191/1000000)⟩⟩]
def state42 : List Endpoint := [⟨158, true, (452191/1000000)⟩, ⟨148, true, (40567/100000)⟩, ⟨136, true, (178927/500000)⟩, ⟨357, true, (101793/250000)⟩, ⟨148, false, (178779/250000)⟩, ⟨126, true, (391849/1000000)⟩, ⟨126, false, (300579/500000)⟩, ⟨239, true, (369143/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [8, 74], ⟨234, true, (166013/1000000)⟩⟩, ⟨.polynomial 42, [11], ⟨13, true, (418827/1000000)⟩⟩, ⟨.polynomial 74, [47], ⟨345, false, (32229/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [82, 38, 107, 55, 106, 6, 57], ⟨567, true, (35727/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 31, 34, 107, 15, 104, 52], ⟨247, true, (95069/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 32, 35, 108, 28, 103, 10], ⟨267, true, (176341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [82, 33, 36, 109, 110, 94, 24], ⟨467, true, (26397/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 25, 12, 106, 108, 102, 47], ⟨368, true, (7959/62500)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (7959/62500)⟩, ⟨467, true, (26397/250000)⟩, ⟨267, true, (176341/1000000)⟩, ⟨247, true, (95069/250000)⟩, ⟨567, true, (35727/250000)⟩, ⟨345, false, (32229/125000)⟩, ⟨13, true, (418827/1000000)⟩, ⟨234, true, (166013/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨368, true, (7959/62500)⟩, ⟨467, true, (26397/250000)⟩, ⟨267, true, (176341/1000000)⟩, ⟨247, true, (95069/250000)⟩, ⟨567, true, (35727/250000)⟩, ⟨345, false, (32229/125000)⟩, ⟨13, true, (418827/1000000)⟩, ⟨234, true, (166013/1000000)⟩, ⟨158, true, (452191/1000000)⟩, ⟨148, true, (40567/100000)⟩, ⟨136, true, (178927/500000)⟩, ⟨148, false, (178779/250000)⟩, ⟨126, false, (300579/500000)⟩, ⟨239, true, (369143/1000000)⟩, ⟨235, true, (35651/100000)⟩, ⟨18, true, (508261/1000000)⟩, ⟨24, true, (426597/1000000)⟩, ⟨789, true, (178161/1000000)⟩, ⟨68, true, (185709/1000000)⟩, ⟨679, true, (13913/125000)⟩, ⟨479, true, (56509/250000)⟩, ⟨257, true, (10291/50000)⟩, ⟨568, true, (14141/125000)⟩, ⟨146, true, (182337/1000000)⟩, ⟨278, true, (144477/500000)⟩, ⟨78, true, (136899/500000)⟩, ⟨47, true, (31733/200000)⟩, ⟨56, true, (207427/1000000)⟩, ⟨367, true, (85927/500000)⟩, ⟨127, true, (62969/500000)⟩, ⟨157, true, (46091/250000)⟩, ⟨147, true, (2676/15625)⟩, ⟨149, true, (11413/100000)⟩, ⟨358, true, (137461/1000000)⟩, ⟨346, true, (62531/500000)⟩, ⟨123, true, (123249/500000)⟩, ⟨478, true, (328609/1000000)⟩, ⟨138, true, (208341/500000)⟩, ⟨135, true, (92771/125000)⟩, ⟨134, true, (352563/500000)⟩, ⟨357, false, (116911/200000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 42, 43, 45, 46, 48, 53, 54, 57, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 31, 29, 3, 75, 69, 37], ⟨378, true, (29179/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [48, 21, 72, 4, 48], ⟨479, false, (403219/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [48, 19, 73, 26, 76, 63, 62], ⟨457, true, (130807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [44, 4, 31, 37, 41, 66, 33], ⟨156, true, (4937/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [48, 0, 14, 71, 83, 10], ⟨36, true, (313539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [49, 1, 15, 72, 19, 40], ⟨236, true, (17171/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [50, 2, 16, 73, 76, 45], ⟨346, true, (125241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [47, 11, 35, 74, 76, 68, 43], ⟨468, true, (32621/250000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (32621/250000)⟩, ⟨346, true, (125241/1000000)⟩, ⟨236, true, (17171/100000)⟩, ⟨36, true, (313539/1000000)⟩, ⟨156, true, (4937/20000)⟩, ⟨457, true, (130807/1000000)⟩, ⟨479, false, (403219/1000000)⟩, ⟨378, true, (29179/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [48, 12, 36, 75, 73, 67, 63], ⟨169, true, (17309/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [51, 65, 8, 75, 15, 24], ⟨17, true, (71613/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [52, 66, 9, 76, 54, 43], ⟨357, false, (292219/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [53, 67, 10, 77, 50, 20], ⟨147, true, (171607/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [54, 68, 11, 78, 50, 20], ⟨157, true, (184517/1000000)⟩⟩, ⟨.polynomial 43, [14, 71], ⟨124, true, (352719/500000)⟩⟩, ⟨.polynomial 44, [15, 33], ⟨249, true, (361871/500000)⟩⟩, ⟨.polynomial 45, [16, 73], ⟨134, true, (352719/500000)⟩⟩]
def state45 : List Endpoint := [⟨134, true, (352719/500000)⟩, ⟨249, true, (361871/500000)⟩, ⟨124, true, (352719/500000)⟩, ⟨157, true, (184517/1000000)⟩, ⟨147, true, (171607/1000000)⟩, ⟨357, false, (292219/500000)⟩, ⟨17, true, (71613/500000)⟩, ⟨169, true, (17309/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [20, 74], ⟨135, true, (371379/500000)⟩⟩, ⟨.polynomial 80, [12, 95, 10], ⟨34, true, (26589/50000)⟩⟩, ⟨.polynomial 47, [44, 8, 6], ⟨14, true, (236749/500000)⟩⟩, ⟨.polynomial 48, [97, 37, 11], ⟨48, true, (409193/1000000)⟩⟩, ⟨.polynomial 49, [97, 10, 7], ⟨15, true, (420743/1000000)⟩⟩, ⟨.polynomial 81, [11, 46, 77], ⟨18, true, (63753/125000)⟩⟩, ⟨.polynomial 50, [16, 94, 89], ⟨235, true, (35771/100000)⟩⟩, ⟨.polynomial 75, [44, 52, 10], ⟨125, true, (20651/40000)⟩⟩]
def state46 : List Endpoint := [⟨125, true, (20651/40000)⟩, ⟨235, true, (35771/100000)⟩, ⟨18, true, (63753/125000)⟩, ⟨15, true, (420743/1000000)⟩, ⟨48, true, (409193/1000000)⟩, ⟨14, true, (236749/500000)⟩, ⟨34, true, (26589/50000)⟩, ⟨135, true, (371379/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [90, 23, 80], ⟨138, true, (52429/125000)⟩⟩, ⟨.polynomial 52, [48, 17, 82], ⟨148, true, (405821/1000000)⟩⟩, ⟨.polynomial 53, [27, 18, 80], ⟨478, true, (20567/62500)⟩⟩, ⟨.polynomial 54, [23, 49, 84], ⟨158, true, (226489/500000)⟩⟩, ⟨.polynomial 55, [44, 4, 108, 102, 76], ⟨25, true, (140439/500000)⟩⟩, ⟨.polynomial 56, [110, 12, 35, 6, 81], ⟨123, true, (249739/1000000)⟩⟩, ⟨.polynomial 58, [7, 40, 0, 97, 74], ⟨236, true, (172543/1000000)⟩⟩, ⟨.polynomial 6, [101, 41, 15, 98, 75], ⟨346, true, (5011/40000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (5011/40000)⟩, ⟨236, true, (172543/1000000)⟩, ⟨123, true, (249739/1000000)⟩, ⟨25, true, (140439/500000)⟩, ⟨158, true, (226489/500000)⟩, ⟨478, true, (20567/62500)⟩, ⟨148, true, (405821/1000000)⟩, ⟨138, true, (52429/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨346, true, (5011/40000)⟩, ⟨236, true, (172543/1000000)⟩, ⟨123, true, (249739/1000000)⟩, ⟨25, true, (140439/500000)⟩, ⟨158, true, (226489/500000)⟩, ⟨478, true, (20567/62500)⟩, ⟨148, true, (405821/1000000)⟩, ⟨138, true, (52429/125000)⟩, ⟨18, true, (63753/125000)⟩, ⟨15, true, (420743/1000000)⟩, ⟨48, true, (409193/1000000)⟩, ⟨14, true, (236749/500000)⟩, ⟨34, true, (26589/50000)⟩, ⟨135, true, (371379/500000)⟩, ⟨134, true, (352719/500000)⟩, ⟨249, true, (361871/500000)⟩, ⟨124, true, (352719/500000)⟩, ⟨357, false, (292219/500000)⟩, ⟨169, true, (17309/125000)⟩, ⟨468, true, (32621/250000)⟩, ⟨36, true, (313539/1000000)⟩, ⟨156, true, (4937/20000)⟩, ⟨457, true, (130807/1000000)⟩, ⟨479, false, (403219/1000000)⟩, ⟨378, true, (29179/125000)⟩, ⟨368, true, (7959/62500)⟩, ⟨467, true, (26397/250000)⟩, ⟨267, true, (176341/1000000)⟩, ⟨247, true, (95069/250000)⟩, ⟨567, true, (35727/250000)⟩, ⟨345, false, (32229/125000)⟩, ⟨13, true, (418827/1000000)⟩, ⟨234, true, (166013/1000000)⟩, ⟨136, true, (178927/500000)⟩, ⟨148, false, (178779/250000)⟩, ⟨126, false, (300579/500000)⟩, ⟨239, true, (369143/1000000)⟩, ⟨24, true, (426597/1000000)⟩, ⟨56, true, (207427/1000000)⟩, ⟨149, true, (11413/100000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (514788678679/1255000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 48, 59, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [69, 7, 68, 13, 44], ⟨358, true, (137911/1000000)⟩⟩, ⟨.polynomial 59, [38, 63, 12, 74, 48], ⟨45, true, (13177/62500)⟩⟩, ⟨.polynomial 76, [34, 62, 75, 70, 32], ⟨248, true, (40129/250000)⟩⟩, ⟨.polynomial 82, [33, 37, 71, 65, 17], ⟨458, false, (7659/31250)⟩⟩, ⟨.polynomial 9, [83, 43, 79, 20, 54], ⟨129, true, (101223/1000000)⟩⟩, ⟨.polynomial 83, [36, 60, 13, 70, 46], ⟨17, true, (71749/500000)⟩⟩, ⟨.polynomial 10, [20, 64, 70, 68, 49], ⟨149, true, (114163/1000000)⟩⟩, ⟨.polynomial 11, [21, 62, 72, 13, 48], ⟨147, true, (171679/1000000)⟩⟩]
def state48 : List Endpoint := [⟨147, true, (171679/1000000)⟩, ⟨149, true, (114163/1000000)⟩, ⟨17, true, (71749/500000)⟩, ⟨129, true, (101223/1000000)⟩, ⟨458, false, (7659/31250)⟩, ⟨248, true, (40129/250000)⟩, ⟨45, true, (13177/62500)⟩, ⟨358, true, (137911/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 12, [21, 63, 73, 12, 49], ⟨157, true, (18473/100000)⟩⟩, ⟨.polynomial 77, [37, 63, 79, 1, 32], ⟨127, true, (25461/200000)⟩⟩, ⟨.polynomial 16, [73, 13, 80, 88, 46, 86, 58], ⟨237, true, (184471/1000000)⟩⟩, ⟨.polynomial 17, [44, 87, 68, 89, 76, 49, 60], ⟨367, true, (17253/100000)⟩⟩, ⟨.polynomial 62, [49, 45, 84, 43, 89, 14, 56], ⟨26, true, (61277/250000)⟩⟩, ⟨.polynomial 63, [11, 46, 74, 44, 90, 26, 57], ⟨56, true, (209327/1000000)⟩⟩, ⟨.polynomial 64, [12, 79, 36, 45, 90, 28, 57], ⟨47, true, (6389/40000)⟩⟩, ⟨.polynomial 65, [0, 22, 20, 46, 25, 80, 59], ⟨78, true, (55419/200000)⟩⟩]
def state49 : List Endpoint := [⟨78, true, (55419/200000)⟩, ⟨47, true, (6389/40000)⟩, ⟨56, true, (209327/1000000)⟩, ⟨26, true, (61277/250000)⟩, ⟨367, true, (17253/100000)⟩, ⟨237, true, (184471/1000000)⟩, ⟨127, true, (25461/200000)⟩, ⟨157, true, (18473/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [44, 23, 21, 18, 13, 81, 60], ⟨278, true, (9149/31250)⟩⟩, ⟨.polynomial 84, [30, 94, 26, 17, 48, 78, 68], ⟨146, true, (36677/200000)⟩⟩, ⟨.polynomial 67, [24, 84, 25, 79, 86, 39, 62], ⟨568, true, (22751/200000)⟩⟩, ⟨.polynomial 23, [56, 10, 35, 95, 98, 41, 69], ⟨257, true, (207939/1000000)⟩⟩, ⟨.polynomial 78, [48, 38, 90, 2, 35, 77, 55], ⟨479, true, (227927/1000000)⟩⟩, ⟨.polynomial 26, [14, 48, 16, 47, 36, 78, 68], ⟨679, true, (55977/500000)⟩⟩, ⟨.polynomial 85, [34, 78, 33, 47, 53, 41, 66], ⟨68, true, (11723/62500)⟩⟩, ⟨.polynomial 69, [16, 47, 87, 28, 90, 78, 67], ⟨789, true, (7147/40000)⟩⟩]
def state50 : List Endpoint := [⟨789, true, (7147/40000)⟩, ⟨68, true, (11723/62500)⟩, ⟨679, true, (55977/500000)⟩, ⟨479, true, (227927/1000000)⟩, ⟨257, true, (207939/1000000)⟩, ⟨568, true, (22751/200000)⟩, ⟨146, true, (36677/200000)⟩, ⟨278, true, (9149/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 28, [11, 101, 96], ⟨24, true, (107777/250000)⟩⟩, ⟨.polynomial 31, [101, 19, 16], ⟨15, true, (105307/250000)⟩⟩, ⟨.polynomial 70, [20, 10, 81], ⟨18, true, (513593/1000000)⟩⟩, ⟨.polynomial 33, [28, 98, 93], ⟨235, true, (358543/1000000)⟩⟩, ⟨.polynomial 34, [17, 98, 91], ⟨239, true, (370471/1000000)⟩⟩, ⟨.polynomial 71, [76, 101, 11], ⟨126, false, (60011/100000)⟩⟩, ⟨.polynomial 35, [20, 57, 87], ⟨126, true, (198323/500000)⟩⟩, ⟨.polynomial 38, [97, 19, 60], ⟨357, true, (204219/500000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (204219/500000)⟩, ⟨126, true, (198323/500000)⟩, ⟨126, false, (60011/100000)⟩, ⟨239, true, (370471/1000000)⟩, ⟨235, true, (358543/1000000)⟩, ⟨18, true, (513593/1000000)⟩, ⟨15, true, (105307/250000)⟩, ⟨24, true, (107777/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨357, true, (204219/500000)⟩, ⟨126, true, (198323/500000)⟩, ⟨126, false, (60011/100000)⟩, ⟨239, true, (370471/1000000)⟩, ⟨235, true, (358543/1000000)⟩, ⟨18, true, (513593/1000000)⟩, ⟨15, true, (105307/250000)⟩, ⟨24, true, (107777/250000)⟩, ⟨789, true, (7147/40000)⟩, ⟨68, true, (11723/62500)⟩, ⟨679, true, (55977/500000)⟩, ⟨479, true, (227927/1000000)⟩, ⟨257, true, (207939/1000000)⟩, ⟨568, true, (22751/200000)⟩, ⟨146, true, (36677/200000)⟩, ⟨278, true, (9149/31250)⟩, ⟨78, true, (55419/200000)⟩, ⟨47, true, (6389/40000)⟩, ⟨56, true, (209327/1000000)⟩, ⟨26, true, (61277/250000)⟩, ⟨367, true, (17253/100000)⟩, ⟨127, true, (25461/200000)⟩, ⟨157, true, (18473/100000)⟩, ⟨147, true, (171679/1000000)⟩, ⟨149, true, (114163/1000000)⟩, ⟨17, true, (71749/500000)⟩, ⟨458, false, (7659/31250)⟩, ⟨358, true, (137911/1000000)⟩, ⟨346, true, (5011/40000)⟩, ⟨123, true, (249739/1000000)⟩, ⟨478, true, (20567/62500)⟩, ⟨138, true, (52429/125000)⟩, ⟨135, true, (371379/500000)⟩, ⟨134, true, (352719/500000)⟩, ⟨124, true, (352719/500000)⟩, ⟨357, false, (292219/500000)⟩, ⟨468, true, (32621/250000)⟩, ⟨36, true, (313539/1000000)⟩, ⟨156, true, (4937/20000)⟩, ⟨457, true, (130807/1000000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 31, 32, 34, 37, 39, 45, 46, 48, 49, 51, 52, 53, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [65, 20, 57], ⟨136, true, (35853/100000)⟩⟩, ⟨.polynomial 41, [15, 37, 57], ⟨148, true, (406869/1000000)⟩⟩, ⟨.polynomial 72, [40, 15, 58], ⟨158, true, (90721/200000)⟩⟩, ⟨.polynomial 86, [29], ⟨348, false, (7659/31250)⟩⟩, ⟨.polynomial 42, [10], ⟨13, true, (105307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 33, 81, 42, 80, 5, 44], ⟨567, true, (71593/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 28, 31, 81, 13, 78, 40], ⟨247, true, (11927/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 29, 32, 82, 26, 77, 8], ⟨267, true, (178361/1000000)⟩⟩]
def state52 : List Endpoint := [⟨267, true, (178361/1000000)⟩, ⟨247, true, (11927/31250)⟩, ⟨567, true, (71593/500000)⟩, ⟨13, true, (105307/250000)⟩, ⟨348, false, (7659/31250)⟩, ⟨158, true, (90721/200000)⟩, ⟨148, true, (406869/1000000)⟩, ⟨136, true, (35853/100000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 30, 33, 83, 84, 69, 22], ⟨467, true, (13217/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 23, 10, 80, 82, 76, 40], ⟨368, true, (25527/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 33, 31, 3, 83, 77, 41], ⟨378, true, (117571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [57, 22, 80, 4, 57], ⟨479, false, (401831/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 20, 81, 27, 84, 72, 71], ⟨457, true, (32729/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [53, 4, 33, 41, 45, 75, 35], ⟨156, true, (24721/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [57, 0, 13, 80, 91, 9], ⟨36, true, (157151/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [58, 1, 14, 81, 19, 44], ⟨236, true, (4329/25000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (4329/25000)⟩, ⟨36, true, (157151/500000)⟩, ⟨156, true, (24721/100000)⟩, ⟨457, true, (32729/250000)⟩, ⟨479, false, (401831/1000000)⟩, ⟨378, true, (117571/500000)⟩, ⟨368, true, (25527/200000)⟩, ⟨467, true, (13217/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [59, 2, 15, 82, 84, 49], ⟨346, true, (12537/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [52, 11, 37, 83, 84, 77, 47], ⟨468, true, (26113/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [53, 12, 38, 84, 82, 76, 72], ⟨169, true, (138569/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [60, 74, 8, 84, 14, 24], ⟨17, true, (144421/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [61, 75, 9, 85, 63, 47], ⟨357, false, (36523/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [62, 76, 10, 86, 54, 19], ⟨147, true, (171841/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [63, 77, 11, 87, 54, 19], ⟨157, true, (92413/500000)⟩⟩, ⟨.polynomial 43, [14, 80], ⟨124, true, (352793/500000)⟩⟩]
def state54 : List Endpoint := [⟨124, true, (352793/500000)⟩, ⟨157, true, (92413/500000)⟩, ⟨147, true, (171841/1000000)⟩, ⟨357, false, (36523/62500)⟩, ⟨17, true, (144421/1000000)⟩, ⟨169, true, (138569/1000000)⟩, ⟨468, true, (26113/200000)⟩, ⟨346, true, (12537/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 44, [15, 34], ⟨249, true, (36227/50000)⟩⟩, ⟨.polynomial 45, [16, 82], ⟨134, true, (352793/500000)⟩⟩, ⟨.polynomial 46, [20, 83], ⟨135, true, (185759/250000)⟩⟩, ⟨.polynomial 80, [12, 103, 10], ⟨34, true, (8323/15625)⟩⟩, ⟨.polynomial 47, [45, 8, 6], ⟨14, true, (475987/1000000)⟩⟩, ⟨.polynomial 48, [105, 38, 11], ⟨48, true, (411133/1000000)⟩⟩, ⟨.polynomial 49, [105, 10, 7], ⟨15, true, (422247/1000000)⟩⟩, ⟨.polynomial 81, [11, 47, 86], ⟨18, true, (128629/250000)⟩⟩]
def state55 : List Endpoint := [⟨18, true, (128629/250000)⟩, ⟨15, true, (422247/1000000)⟩, ⟨48, true, (411133/1000000)⟩, ⟨14, true, (475987/1000000)⟩, ⟨34, true, (8323/15625)⟩, ⟨135, true, (185759/250000)⟩, ⟨134, true, (352793/500000)⟩, ⟨249, true, (36227/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨18, true, (128629/250000)⟩, ⟨15, true, (422247/1000000)⟩, ⟨48, true, (411133/1000000)⟩, ⟨14, true, (475987/1000000)⟩, ⟨34, true, (8323/15625)⟩, ⟨135, true, (185759/250000)⟩, ⟨134, true, (352793/500000)⟩, ⟨249, true, (36227/50000)⟩, ⟨124, true, (352793/500000)⟩, ⟨157, true, (92413/500000)⟩, ⟨357, false, (36523/62500)⟩, ⟨169, true, (138569/1000000)⟩, ⟨468, true, (26113/200000)⟩, ⟨236, true, (4329/25000)⟩, ⟨36, true, (157151/500000)⟩, ⟨156, true, (24721/100000)⟩, ⟨457, true, (32729/250000)⟩, ⟨479, false, (401831/1000000)⟩, ⟨378, true, (117571/500000)⟩, ⟨368, true, (25527/200000)⟩, ⟨467, true, (13217/125000)⟩, ⟨267, true, (178361/1000000)⟩, ⟨247, true, (11927/31250)⟩, ⟨567, true, (71593/500000)⟩, ⟨13, true, (105307/250000)⟩, ⟨348, false, (7659/31250)⟩, ⟨136, true, (35853/100000)⟩, ⟨126, false, (60011/100000)⟩, ⟨239, true, (370471/1000000)⟩, ⟨24, true, (107777/250000)⟩, ⟨257, true, (207939/1000000)⟩, ⟨568, true, (22751/200000)⟩, ⟨146, true, (36677/200000)⟩, ⟨56, true, (209327/1000000)⟩, ⟨127, true, (25461/200000)⟩, ⟨149, true, (114163/1000000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 34, 35, 39, 44, 45, 46, 50, 53, 56, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 50, [13, 64, 60], ⟨235, true, (8979/25000)⟩⟩, ⟨.polynomial 75, [31, 35, 10], ⟨125, true, (52007/100000)⟩⟩, ⟨.polynomial 51, [61, 20, 52], ⟨138, true, (210571/500000)⟩⟩, ⟨.polynomial 52, [35, 15, 54], ⟨148, true, (8139/20000)⟩⟩, ⟨.polynomial 53, [24, 16, 52], ⟨478, true, (329301/1000000)⟩⟩, ⟨.polynomial 54, [20, 36, 56], ⟨158, true, (90793/200000)⟩⟩, ⟨.polynomial 55, [35, 4, 78, 72, 48], ⟨25, true, (142701/500000)⟩⟩, ⟨.polynomial 56, [80, 12, 31, 6, 53], ⟨123, true, (50289/200000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (50289/200000)⟩, ⟨25, true, (142701/500000)⟩, ⟨158, true, (90793/200000)⟩, ⟨478, true, (329301/1000000)⟩, ⟨148, true, (8139/20000)⟩, ⟨138, true, (210571/500000)⟩, ⟨125, true, (52007/100000)⟩, ⟨235, true, (8979/25000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [7, 34, 0, 68, 47], ⟨236, true, (173593/1000000)⟩⟩, ⟨.polynomial 6, [71, 35, 15, 69, 48], ⟨346, true, (62693/500000)⟩⟩, ⟨.polynomial 7, [72, 7, 71, 15, 50], ⟨358, true, (69091/500000)⟩⟩, ⟨.polynomial 59, [40, 67, 14, 77, 53], ⟨45, true, (10613/50000)⟩⟩, ⟨.polynomial 9, [84, 47, 80, 20, 57], ⟨129, true, (20249/200000)⟩⟩, ⟨.polynomial 83, [37, 63, 13, 72, 50], ⟨17, true, (144563/1000000)⟩⟩, ⟨.polynomial 10, [20, 67, 72, 70, 53], ⟨149, true, (114179/1000000)⟩⟩, ⟨.polynomial 11, [21, 65, 74, 11, 52], ⟨147, true, (42969/250000)⟩⟩]
def state57 : List Endpoint := [⟨147, true, (42969/250000)⟩, ⟨149, true, (114179/1000000)⟩, ⟨17, true, (144563/1000000)⟩, ⟨129, true, (20249/200000)⟩, ⟨45, true, (10613/50000)⟩, ⟨358, true, (69091/500000)⟩, ⟨346, true, (62693/500000)⟩, ⟨236, true, (173593/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 12, [21, 66, 75, 10, 53], ⟨157, true, (7397/40000)⟩⟩, ⟨.polynomial 77, [39, 66, 80, 1, 34], ⟨127, true, (128111/1000000)⟩⟩, ⟨.polynomial 16, [75, 11, 81, 89, 46, 87, 61], ⟨237, true, (37059/200000)⟩⟩, ⟨.polynomial 17, [45, 88, 71, 90, 78, 52, 63], ⟨367, true, (172893/1000000)⟩⟩, ⟨.polynomial 62, [49, 46, 85, 44, 90, 12, 60], ⟨26, true, (123859/500000)⟩⟩, ⟨.polynomial 63, [9, 47, 76, 45, 91, 26, 61], ⟨56, true, (105179/500000)⟩⟩, ⟨.polynomial 64, [10, 81, 38, 46, 91, 28, 61], ⟨47, true, (160303/1000000)⟩⟩, ⟨.polynomial 65, [0, 20, 18, 47, 25, 82, 63], ⟨78, true, (139451/500000)⟩⟩]
def state58 : List Endpoint := [⟨78, true, (139451/500000)⟩, ⟨47, true, (160303/1000000)⟩, ⟨56, true, (105179/500000)⟩, ⟨26, true, (123859/500000)⟩, ⟨367, true, (172893/1000000)⟩, ⟨237, true, (37059/200000)⟩, ⟨127, true, (128111/1000000)⟩, ⟨157, true, (7397/40000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 84, [29, 94, 25, 14, 48, 79, 70], ⟨146, true, (183937/1000000)⟩⟩, ⟨.polynomial 67, [21, 85, 22, 80, 86, 40, 65], ⟨568, true, (57047/500000)⟩⟩, ⟨.polynomial 23, [55, 9, 34, 95, 98, 42, 71], ⟨257, true, (209189/1000000)⟩⟩, ⟨.polynomial 78, [49, 38, 90, 2, 34, 79, 54], ⟨479, true, (57229/250000)⟩⟩, ⟨.polynomial 26, [13, 49, 15, 48, 35, 80, 70], ⟨679, true, (4493/40000)⟩⟩, ⟨.polynomial 85, [33, 80, 32, 48, 53, 41, 69], ⟨68, true, (188579/1000000)⟩⟩, ⟨.polynomial 28, [9, 100, 95], ⟨24, true, (216859/500000)⟩⟩, ⟨.polynomial 31, [100, 17, 14], ⟨15, true, (52811/125000)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (52811/125000)⟩, ⟨24, true, (216859/500000)⟩, ⟨68, true, (188579/1000000)⟩, ⟨679, true, (4493/40000)⟩, ⟨479, true, (57229/250000)⟩, ⟨257, true, (209189/1000000)⟩, ⟨568, true, (57047/500000)⟩, ⟨146, true, (183937/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨15, true, (52811/125000)⟩, ⟨24, true, (216859/500000)⟩, ⟨68, true, (188579/1000000)⟩, ⟨679, true, (4493/40000)⟩, ⟨479, true, (57229/250000)⟩, ⟨257, true, (209189/1000000)⟩, ⟨568, true, (57047/500000)⟩, ⟨146, true, (183937/1000000)⟩, ⟨78, true, (139451/500000)⟩, ⟨47, true, (160303/1000000)⟩, ⟨56, true, (105179/500000)⟩, ⟨26, true, (123859/500000)⟩, ⟨367, true, (172893/1000000)⟩, ⟨237, true, (37059/200000)⟩, ⟨127, true, (128111/1000000)⟩, ⟨157, true, (7397/40000)⟩, ⟨147, true, (42969/250000)⟩, ⟨149, true, (114179/1000000)⟩, ⟨17, true, (144563/1000000)⟩, ⟨358, true, (69091/500000)⟩, ⟨346, true, (62693/500000)⟩, ⟨236, true, (173593/1000000)⟩, ⟨123, true, (50289/200000)⟩, ⟨478, true, (329301/1000000)⟩, ⟨138, true, (210571/500000)⟩, ⟨135, true, (185759/250000)⟩, ⟨134, true, (352793/500000)⟩, ⟨124, true, (352793/500000)⟩, ⟨357, false, (36523/62500)⟩, ⟨468, true, (26113/200000)⟩, ⟨36, true, (157151/500000)⟩, ⟨156, true, (24721/100000)⟩, ⟨457, true, (32729/250000)⟩, ⟨267, true, (178361/1000000)⟩, ⟨567, true, (71593/500000)⟩, ⟨348, false, (7659/31250)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 27, 29, 37, 38, 40, 42, 44, 46, 47, 48, 53, 55, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [18, 8, 50], ⟨18, true, (103293/200000)⟩⟩, ⟨.polynomial 33, [22, 65, 61], ⟨235, true, (359593/1000000)⟩⟩, ⟨.polynomial 34, [15, 65, 59], ⟨239, true, (74259/200000)⟩⟩, ⟨.polynomial 71, [45, 68, 10], ⟨126, false, (299779/500000)⟩⟩, ⟨.polynomial 35, [18, 37, 56], ⟨126, true, (24967/62500)⟩⟩, ⟨.polynomial 79, [45, 40, 29], ⟨148, false, (700441/1000000)⟩⟩, ⟨.polynomial 38, [66, 18, 40], ⟨357, true, (409079/1000000)⟩⟩, ⟨.polynomial 39, [66, 19, 59], ⟨136, true, (358893/1000000)⟩⟩]
def state60 : List Endpoint := [⟨136, true, (358893/1000000)⟩, ⟨357, true, (409079/1000000)⟩, ⟨148, false, (700441/1000000)⟩, ⟨126, true, (24967/62500)⟩, ⟨126, false, (299779/500000)⟩, ⟨239, true, (74259/200000)⟩, ⟨235, true, (359593/1000000)⟩, ⟨18, true, (103293/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [15, 37, 59], ⟨148, true, (203751/500000)⟩⟩, ⟨.polynomial 72, [40, 15, 60], ⟨158, true, (14197/31250)⟩⟩, ⟨.polynomial 42, [10], ⟨13, true, (52811/125000)⟩⟩, ⟨.polynomial 74, [36], ⟨345, false, (64241/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 32, 82, 42, 81, 5, 44], ⟨567, true, (17917/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 28, 31, 82, 14, 79, 40], ⟨247, true, (382461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 29, 32, 83, 25, 78, 9], ⟨267, true, (11221/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 30, 33, 84, 85, 70, 22], ⟨467, true, (52907/500000)⟩⟩]
def state61 : List Endpoint := [⟨467, true, (52907/500000)⟩, ⟨267, true, (11221/62500)⟩, ⟨247, true, (382461/1000000)⟩, ⟨567, true, (17917/125000)⟩, ⟨345, false, (64241/250000)⟩, ⟨13, true, (52811/125000)⟩, ⟨158, true, (14197/31250)⟩, ⟨148, true, (203751/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 23, 11, 81, 83, 77, 40], ⟨368, true, (127817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 33, 31, 3, 84, 78, 41], ⟨378, true, (47237/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [59, 22, 81, 4, 59], ⟨479, false, (200517/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [15, 71, 4, 33, 85, 75, 74], ⟨457, true, (65493/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [56, 4, 32, 40, 45, 76, 35], ⟨156, true, (123697/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 0, 13, 81, 92, 10], ⟨36, true, (314709/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [61, 1, 14, 82, 20, 44], ⟨236, true, (173919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [62, 2, 15, 83, 85, 49], ⟨346, true, (125437/1000000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (125437/1000000)⟩, ⟨236, true, (173919/1000000)⟩, ⟨36, true, (314709/1000000)⟩, ⟨156, true, (123697/500000)⟩, ⟨457, true, (65493/500000)⟩, ⟨479, false, (200517/500000)⟩, ⟨378, true, (47237/200000)⟩, ⟨368, true, (127817/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [52, 11, 36, 84, 85, 78, 47], ⟨468, true, (65303/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [53, 12, 37, 85, 83, 78, 74], ⟨169, true, (69311/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [63, 76, 8, 85, 15, 25], ⟨17, true, (145059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [64, 77, 9, 86, 66, 46], ⟨357, false, (292163/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [65, 78, 10, 87, 54, 19], ⟨147, true, (171961/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [66, 79, 11, 88, 54, 19], ⟨157, true, (184977/1000000)⟩⟩, ⟨.polynomial 43, [14, 82], ⟨124, true, (11026/15625)⟩⟩, ⟨.polynomial 44, [15, 34], ⟨249, true, (724989/1000000)⟩⟩]
def state63 : List Endpoint := [⟨249, true, (724989/1000000)⟩, ⟨124, true, (11026/15625)⟩, ⟨157, true, (184977/1000000)⟩, ⟨147, true, (171961/1000000)⟩, ⟨357, false, (292163/500000)⟩, ⟨17, true, (145059/1000000)⟩, ⟨169, true, (69311/500000)⟩, ⟨468, true, (65303/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨249, true, (724989/1000000)⟩, ⟨124, true, (11026/15625)⟩, ⟨157, true, (184977/1000000)⟩, ⟨147, true, (171961/1000000)⟩, ⟨357, false, (292163/500000)⟩, ⟨17, true, (145059/1000000)⟩, ⟨169, true, (69311/500000)⟩, ⟨468, true, (65303/500000)⟩, ⟨346, true, (125437/1000000)⟩, ⟨236, true, (173919/1000000)⟩, ⟨36, true, (314709/1000000)⟩, ⟨156, true, (123697/500000)⟩, ⟨457, true, (65493/500000)⟩, ⟨479, false, (200517/500000)⟩, ⟨378, true, (47237/200000)⟩, ⟨368, true, (127817/1000000)⟩, ⟨467, true, (52907/500000)⟩, ⟨267, true, (11221/62500)⟩, ⟨247, true, (382461/1000000)⟩, ⟨567, true, (17917/125000)⟩, ⟨345, false, (64241/250000)⟩, ⟨13, true, (52811/125000)⟩, ⟨136, true, (358893/1000000)⟩, ⟨148, false, (700441/1000000)⟩, ⟨126, false, (299779/500000)⟩, ⟨239, true, (74259/200000)⟩, ⟨24, true, (216859/500000)⟩, ⟨68, true, (188579/1000000)⟩, ⟨257, true, (209189/1000000)⟩, ⟨568, true, (57047/500000)⟩, ⟨146, true, (183937/1000000)⟩, ⟨78, true, (139451/500000)⟩, ⟨47, true, (160303/1000000)⟩, ⟨56, true, (105179/500000)⟩, ⟨127, true, (128111/1000000)⟩, ⟨149, true, (114179/1000000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 29, 33, 34, 37, 38, 39, 40, 41, 42, 46, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 45, [16, 52], ⟨134, true, (11026/15625)⟩⟩, ⟨.polynomial 46, [20, 53], ⟨135, true, (371593/500000)⟩⟩, ⟨.polynomial 80, [12, 72, 10], ⟨34, true, (266573/500000)⟩⟩, ⟨.polynomial 47, [35, 8, 6], ⟨14, true, (477323/1000000)⟩⟩, ⟨.polynomial 48, [74, 31, 11], ⟨48, true, (82437/200000)⟩⟩, ⟨.polynomial 49, [74, 10, 7], ⟨15, true, (105759/250000)⟩⟩, ⟨.polynomial 81, [11, 37, 56], ⟨18, true, (516961/1000000)⟩⟩, ⟨.polynomial 50, [16, 71, 67], ⟨235, true, (359919/1000000)⟩⟩]
def state64 : List Endpoint := [⟨235, true, (359919/1000000)⟩, ⟨18, true, (516961/1000000)⟩, ⟨15, true, (105759/250000)⟩, ⟨48, true, (82437/200000)⟩, ⟨14, true, (477323/1000000)⟩, ⟨34, true, (266573/500000)⟩, ⟨135, true, (371593/500000)⟩, ⟨134, true, (11026/15625)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 75, [36, 42, 10], ⟨125, true, (522277/1000000)⟩⟩, ⟨.polynomial 51, [68, 23, 59], ⟨138, true, (84437/200000)⟩⟩, ⟨.polynomial 52, [40, 17, 61], ⟨148, true, (407543/1000000)⟩⟩, ⟨.polynomial 53, [27, 18, 59], ⟨478, true, (16471/50000)⟩⟩, ⟨.polynomial 54, [23, 41, 63], ⟨158, true, (56811/125000)⟩⟩, ⟨.polynomial 55, [39, 4, 85, 79, 55], ⟨25, true, (144021/500000)⟩⟩, ⟨.polynomial 56, [87, 12, 35, 6, 60], ⟨123, true, (252343/1000000)⟩⟩, ⟨.polynomial 58, [7, 37, 0, 75, 54], ⟨236, true, (43537/250000)⟩⟩]
def state65 : List Endpoint := [⟨236, true, (43537/250000)⟩, ⟨123, true, (252343/1000000)⟩, ⟨25, true, (144021/500000)⟩, ⟨158, true, (56811/125000)⟩, ⟨478, true, (16471/50000)⟩, ⟨148, true, (407543/1000000)⟩, ⟨138, true, (84437/200000)⟩, ⟨125, true, (522277/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 6, [78, 38, 15, 76, 55], ⟨346, true, (25089/200000)⟩⟩, ⟨.polynomial 7, [79, 7, 78, 15, 57], ⟨358, true, (27669/200000)⟩⟩, ⟨.polynomial 59, [44, 74, 14, 84, 60], ⟨45, true, (213053/1000000)⟩⟩, ⟨.polynomial 82, [39, 42, 80, 75, 18], ⟨458, false, (119393/500000)⟩⟩, ⟨.polynomial 9, [92, 55, 88, 21, 65], ⟨129, true, (101257/1000000)⟩⟩, ⟨.polynomial 83, [42, 71, 14, 80, 58], ⟨17, true, (9071/62500)⟩⟩, ⟨.polynomial 10, [21, 75, 80, 78, 61], ⟨149, true, (114187/1000000)⟩⟩, ⟨.polynomial 11, [22, 73, 82, 12, 60], ⟨147, true, (8599/50000)⟩⟩]
def state66 : List Endpoint := [⟨147, true, (8599/50000)⟩, ⟨149, true, (114187/1000000)⟩, ⟨17, true, (9071/62500)⟩, ⟨129, true, (101257/1000000)⟩, ⟨458, false, (119393/500000)⟩, ⟨45, true, (213053/1000000)⟩, ⟨358, true, (27669/200000)⟩, ⟨346, true, (25089/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 12, [22, 74, 83, 11, 61], ⟨157, true, (185029/1000000)⟩⟩, ⟨.polynomial 77, [43, 74, 88, 1, 38], ⟨127, true, (5143/40000)⟩⟩, ⟨.polynomial 16, [83, 12, 89, 97, 51, 95, 69], ⟨237, true, (185783/1000000)⟩⟩, ⟨.polynomial 17, [49, 96, 79, 98, 86, 60, 71], ⟨367, true, (173089/1000000)⟩⟩, ⟨.polynomial 62, [54, 50, 93, 49, 98, 13, 68], ⟨26, true, (124597/500000)⟩⟩, ⟨.polynomial 63, [10, 51, 84, 50, 99, 27, 69], ⟨56, true, (5273/25000)⟩⟩, ⟨.polynomial 64, [11, 89, 42, 51, 99, 29, 69], ⟨47, true, (160617/1000000)⟩⟩, ⟨.polynomial 65, [0, 21, 19, 52, 26, 90, 71], ⟨78, true, (279887/1000000)⟩⟩]
def state67 : List Endpoint := [⟨78, true, (279887/1000000)⟩, ⟨47, true, (160617/1000000)⟩, ⟨56, true, (5273/25000)⟩, ⟨26, true, (124597/500000)⟩, ⟨367, true, (173089/1000000)⟩, ⟨237, true, (185783/1000000)⟩, ⟨127, true, (5143/40000)⟩, ⟨157, true, (185029/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 84, [30, 102, 26, 15, 53, 87, 78], ⟨146, true, (46057/250000)⟩⟩, ⟨.polynomial 67, [22, 93, 23, 88, 94, 44, 73], ⟨568, true, (114287/1000000)⟩⟩, ⟨.polynomial 23, [60, 9, 35, 103, 106, 46, 79], ⟨257, true, (52477/250000)⟩⟩, ⟨.polynomial 78, [53, 41, 98, 2, 35, 87, 59], ⟨479, true, (11473/50000)⟩⟩, ⟨.polynomial 26, [13, 53, 15, 52, 36, 88, 78], ⟨679, true, (56269/500000)⟩⟩, ⟨.polynomial 85, [34, 88, 33, 52, 58, 44, 77], ⟨68, true, (18913/100000)⟩⟩, ⟨.polynomial 28, [9, 108, 103], ⟨24, true, (217597/500000)⟩⟩, ⟨.polynomial 31, [108, 17, 14], ⟨15, true, (84633/200000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (84633/200000)⟩, ⟨24, true, (217597/500000)⟩, ⟨68, true, (18913/100000)⟩, ⟨679, true, (56269/500000)⟩, ⟨479, true, (11473/50000)⟩, ⟨257, true, (52477/250000)⟩, ⟨568, true, (114287/1000000)⟩, ⟨146, true, (46057/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨15, true, (84633/200000)⟩, ⟨24, true, (217597/500000)⟩, ⟨68, true, (18913/100000)⟩, ⟨679, true, (56269/500000)⟩, ⟨479, true, (11473/50000)⟩, ⟨257, true, (52477/250000)⟩, ⟨568, true, (114287/1000000)⟩, ⟨146, true, (46057/250000)⟩, ⟨78, true, (279887/1000000)⟩, ⟨47, true, (160617/1000000)⟩, ⟨56, true, (5273/25000)⟩, ⟨26, true, (124597/500000)⟩, ⟨367, true, (173089/1000000)⟩, ⟨237, true, (185783/1000000)⟩, ⟨127, true, (5143/40000)⟩, ⟨157, true, (185029/1000000)⟩, ⟨147, true, (8599/50000)⟩, ⟨149, true, (114187/1000000)⟩, ⟨17, true, (9071/62500)⟩, ⟨458, false, (119393/500000)⟩, ⟨358, true, (27669/200000)⟩, ⟨346, true, (25089/200000)⟩, ⟨236, true, (43537/250000)⟩, ⟨123, true, (252343/1000000)⟩, ⟨478, true, (16471/50000)⟩, ⟨138, true, (84437/200000)⟩, ⟨135, true, (371593/500000)⟩, ⟨134, true, (11026/15625)⟩, ⟨124, true, (11026/15625)⟩, ⟨357, false, (292163/500000)⟩, ⟨468, true, (65303/500000)⟩, ⟨36, true, (314709/1000000)⟩, ⟨156, true, (123697/500000)⟩, ⟨457, true, (65493/500000)⟩, ⟨267, true, (11221/62500)⟩, ⟨567, true, (17917/125000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 28, 30, 38, 39, 41, 44, 47, 50, 51, 52, 57, 59, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 70, [18, 8, 50], ⟨18, true, (518023/1000000)⟩⟩, ⟨.polynomial 33, [23, 65, 61], ⟨235, true, (90037/250000)⟩⟩, ⟨.polynomial 34, [15, 65, 59], ⟨239, true, (371783/1000000)⟩⟩, ⟨.polynomial 71, [45, 68, 10], ⟨126, false, (599267/1000000)⟩⟩, ⟨.polynomial 35, [18, 38, 56], ⟨126, true, (401111/1000000)⟩⟩, ⟨.polynomial 38, [65, 17, 40], ⟨357, true, (16377/40000)⟩⟩, ⟨.polynomial 39, [65, 18, 58], ⟨136, true, (359089/1000000)⟩⟩, ⟨.polynomial 41, [14, 37, 58], ⟨148, true, (203917/500000)⟩⟩]
def state69 : List Endpoint := [⟨148, true, (203917/500000)⟩, ⟨136, true, (359089/1000000)⟩, ⟨357, true, (16377/40000)⟩, ⟨126, true, (401111/1000000)⟩, ⟨126, false, (599267/1000000)⟩, ⟨239, true, (371783/1000000)⟩, ⟨235, true, (90037/250000)⟩, ⟨18, true, (518023/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 72, [40, 14, 59], ⟨158, true, (454681/1000000)⟩⟩, ⟨.polynomial 86, [28], ⟨348, false, (119393/500000)⟩⟩, ⟨.polynomial 42, [10], ⟨13, true, (84633/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 32, 81, 42, 80, 5, 44], ⟨567, true, (143421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 27, 30, 81, 13, 78, 40], ⟨247, true, (382911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 28, 31, 82, 24, 77, 8], ⟨267, true, (36041/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 29, 32, 83, 84, 69, 21], ⟨467, true, (21171/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 22, 10, 80, 82, 76, 40], ⟨368, true, (15991/125000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (15991/125000)⟩, ⟨467, true, (21171/200000)⟩, ⟨267, true, (36041/200000)⟩, ⟨247, true, (382911/1000000)⟩, ⟨567, true, (143421/1000000)⟩, ⟨13, true, (84633/200000)⟩, ⟨348, false, (119393/500000)⟩, ⟨158, true, (454681/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 32, 30, 3, 83, 77, 41], ⟨378, true, (236809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [58, 21, 80, 4, 58], ⟨479, false, (50073/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [14, 70, 4, 32, 84, 74, 73], ⟨457, true, (65519/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [55, 4, 31, 40, 45, 75, 34], ⟨156, true, (61873/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 0, 13, 80, 91, 9], ⟨36, true, (19683/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [60, 1, 14, 81, 19, 44], ⟨236, true, (174323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [61, 2, 15, 82, 84, 49], ⟨346, true, (125473/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [52, 11, 35, 83, 84, 77, 47], ⟨468, true, (32657/250000)⟩⟩]
def state71 : List Endpoint := [⟨468, true, (32657/250000)⟩, ⟨346, true, (125473/1000000)⟩, ⟨236, true, (174323/1000000)⟩, ⟨36, true, (19683/62500)⟩, ⟨156, true, (61873/250000)⟩, ⟨457, true, (65519/500000)⟩, ⟨479, false, (50073/125000)⟩, ⟨378, true, (236809/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [53, 12, 36, 84, 82, 77, 73], ⟨169, true, (138653/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [62, 75, 8, 84, 14, 24], ⟨17, true, (36351/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [63, 76, 9, 85, 65, 46], ⟨357, false, (584301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [64, 77, 10, 86, 54, 19], ⟨147, true, (6881/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [65, 78, 11, 87, 54, 19], ⟨157, true, (185059/1000000)⟩⟩, ⟨.polynomial 43, [14, 81], ⟨124, true, (141141/200000)⟩⟩, ⟨.polynomial 44, [15, 33], ⟨249, true, (725243/1000000)⟩⟩, ⟨.polynomial 45, [16, 83], ⟨134, true, (141141/200000)⟩⟩]
def state72 : List Endpoint := [⟨134, true, (141141/200000)⟩, ⟨249, true, (725243/1000000)⟩, ⟨124, true, (141141/200000)⟩, ⟨157, true, (185059/1000000)⟩, ⟨147, true, (6881/40000)⟩, ⟨357, false, (584301/1000000)⟩, ⟨17, true, (36351/250000)⟩, ⟨169, true, (138653/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨134, true, (141141/200000)⟩, ⟨249, true, (725243/1000000)⟩, ⟨124, true, (141141/200000)⟩, ⟨157, true, (185059/1000000)⟩, ⟨147, true, (6881/40000)⟩, ⟨357, false, (584301/1000000)⟩, ⟨17, true, (36351/250000)⟩, ⟨169, true, (138653/1000000)⟩, ⟨468, true, (32657/250000)⟩, ⟨346, true, (125473/1000000)⟩, ⟨236, true, (174323/1000000)⟩, ⟨36, true, (19683/62500)⟩, ⟨156, true, (61873/250000)⟩, ⟨457, true, (65519/500000)⟩, ⟨479, false, (50073/125000)⟩, ⟨378, true, (236809/1000000)⟩, ⟨368, true, (15991/125000)⟩, ⟨467, true, (21171/200000)⟩, ⟨267, true, (36041/200000)⟩, ⟨247, true, (382911/1000000)⟩, ⟨567, true, (143421/1000000)⟩, ⟨13, true, (84633/200000)⟩, ⟨348, false, (119393/500000)⟩, ⟨136, true, (359089/1000000)⟩, ⟨126, false, (599267/1000000)⟩, ⟨239, true, (371783/1000000)⟩, ⟨24, true, (217597/500000)⟩, ⟨68, true, (18913/100000)⟩, ⟨257, true, (52477/250000)⟩, ⟨568, true, (114287/1000000)⟩, ⟨146, true, (46057/250000)⟩, ⟨78, true, (279887/1000000)⟩, ⟨47, true, (160617/1000000)⟩, ⟨56, true, (5273/25000)⟩, ⟨127, true, (5143/40000)⟩, ⟨149, true, (114187/1000000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 33, 34, 37, 38, 39, 40, 41, 42, 46, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 46, [20, 52], ⟨135, true, (743271/1000000)⟩⟩, ⟨.polynomial 80, [12, 71, 10], ⟨34, true, (533401/1000000)⟩⟩, ⟨.polynomial 47, [34, 8, 6], ⟨14, true, (239023/500000)⟩⟩, ⟨.polynomial 48, [73, 30, 11], ⟨48, true, (206379/500000)⟩⟩, ⟨.polynomial 49, [73, 10, 7], ⟨15, true, (423463/1000000)⟩⟩, ⟨.polynomial 81, [11, 36, 55], ⟨18, true, (518291/1000000)⟩⟩, ⟨.polynomial 50, [16, 70, 66], ⟨235, true, (360323/1000000)⟩⟩, ⟨.polynomial 75, [35, 41, 10], ⟨125, true, (261771/500000)⟩⟩]
def state73 : List Endpoint := [⟨125, true, (261771/500000)⟩, ⟨235, true, (360323/1000000)⟩, ⟨18, true, (518291/1000000)⟩, ⟨15, true, (423463/1000000)⟩, ⟨48, true, (206379/500000)⟩, ⟨14, true, (239023/500000)⟩, ⟨34, true, (533401/1000000)⟩, ⟨135, true, (743271/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 51, [67, 23, 58], ⟨138, true, (422809/1000000)⟩⟩, ⟨.polynomial 52, [39, 17, 60], ⟨148, true, (25491/62500)⟩⟩, ⟨.polynomial 53, [27, 18, 58], ⟨478, true, (329483/1000000)⟩⟩, ⟨.polynomial 54, [23, 40, 62], ⟨158, true, (454779/1000000)⟩⟩, ⟨.polynomial 55, [38, 4, 84, 78, 54], ⟨25, true, (5791/20000)⟩⟩, ⟨.polynomial 56, [86, 12, 34, 6, 59], ⟨123, true, (10113/40000)⟩⟩, ⟨.polynomial 58, [7, 37, 0, 74, 53], ⟨236, true, (34889/200000)⟩⟩, ⟨.polynomial 6, [77, 38, 15, 75, 54], ⟨346, true, (125477/1000000)⟩⟩]
def state74 : List Endpoint := [⟨346, true, (125477/1000000)⟩, ⟨236, true, (34889/200000)⟩, ⟨123, true, (10113/40000)⟩, ⟨25, true, (5791/20000)⟩, ⟨158, true, (454779/1000000)⟩, ⟨478, true, (329483/1000000)⟩, ⟨148, true, (25491/62500)⟩, ⟨138, true, (422809/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 59, [42, 72, 13, 82, 58], ⟨45, true, (213491/1000000)⟩⟩, ⟨.polynomial 9, [89, 52, 85, 19, 62], ⟨129, true, (101263/1000000)⟩⟩, ⟨.polynomial 83, [39, 68, 12, 77, 55], ⟨17, true, (72723/500000)⟩⟩, ⟨.polynomial 10, [19, 72, 77, 75, 58], ⟨149, true, (7137/62500)⟩⟩, ⟨.polynomial 11, [20, 70, 79, 10, 57], ⟨147, true, (86017/500000)⟩⟩, ⟨.polynomial 12, [20, 71, 80, 9, 58], ⟨157, true, (185087/1000000)⟩⟩, ⟨.polynomial 77, [41, 71, 85, 1, 36], ⟨127, true, (32209/250000)⟩⟩, ⟨.polynomial 16, [80, 10, 86, 94, 48, 92, 66], ⟨237, true, (37213/200000)⟩⟩]
def state75 : List Endpoint := [⟨237, true, (37213/200000)⟩, ⟨127, true, (32209/250000)⟩, ⟨157, true, (185087/1000000)⟩, ⟨147, true, (86017/500000)⟩, ⟨149, true, (7137/62500)⟩, ⟨17, true, (72723/500000)⟩, ⟨129, true, (101263/1000000)⟩, ⟨45, true, (213491/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 17, [47, 93, 76, 95, 83, 57, 68], ⟨367, true, (43299/250000)⟩⟩, ⟨.polynomial 62, [51, 48, 90, 46, 95, 11, 65], ⟨26, true, (250019/1000000)⟩⟩, ⟨.polynomial 63, [9, 49, 81, 47, 96, 25, 66], ⟨56, true, (52807/250000)⟩⟩, ⟨.polynomial 64, [10, 86, 40, 48, 96, 27, 66], ⟨47, true, (32159/200000)⟩⟩, ⟨.polynomial 65, [0, 19, 17, 49, 24, 87, 68], ⟨78, true, (17527/62500)⟩⟩, ⟨.polynomial 84, [28, 99, 24, 13, 50, 84, 75], ⟨146, true, (92193/500000)⟩⟩, ⟨.polynomial 67, [20, 90, 21, 85, 91, 42, 70], ⟨568, true, (114397/1000000)⟩⟩, ⟨.polynomial 23, [57, 9, 33, 100, 103, 44, 76], ⟨257, true, (52579/250000)⟩⟩]
def state76 : List Endpoint := [⟨257, true, (52579/250000)⟩, ⟨568, true, (114397/1000000)⟩, ⟨146, true, (92193/500000)⟩, ⟨78, true, (17527/62500)⟩, ⟨47, true, (32159/200000)⟩, ⟨56, true, (52807/250000)⟩, ⟨26, true, (250019/1000000)⟩, ⟨367, true, (43299/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [51, 39, 95, 2, 33, 84, 56], ⟨479, true, (229759/1000000)⟩⟩, ⟨.polynomial 26, [13, 51, 15, 50, 34, 85, 75], ⟨679, true, (56329/500000)⟩⟩, ⟨.polynomial 85, [32, 85, 31, 50, 55, 42, 74], ⟨68, true, (37887/200000)⟩⟩, ⟨.polynomial 28, [9, 105, 100], ⟨24, true, (436019/1000000)⟩⟩, ⟨.polynomial 31, [105, 17, 14], ⟨15, true, (423533/1000000)⟩⟩, ⟨.polynomial 70, [18, 8, 87], ⟨18, true, (259439/500000)⟩⟩, ⟨.polynomial 33, [23, 102, 98], ⟨235, true, (72089/200000)⟩⟩, ⟨.polynomial 34, [15, 102, 96], ⟨239, true, (74413/200000)⟩⟩]
def state77 : List Endpoint := [⟨239, true, (74413/200000)⟩, ⟨235, true, (72089/200000)⟩, ⟨18, true, (259439/500000)⟩, ⟨15, true, (423533/1000000)⟩, ⟨24, true, (436019/1000000)⟩, ⟨68, true, (37887/200000)⟩, ⟨679, true, (56329/500000)⟩, ⟨479, true, (229759/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨239, true, (74413/200000)⟩, ⟨235, true, (72089/200000)⟩, ⟨18, true, (259439/500000)⟩, ⟨15, true, (423533/1000000)⟩, ⟨24, true, (436019/1000000)⟩, ⟨68, true, (37887/200000)⟩, ⟨679, true, (56329/500000)⟩, ⟨479, true, (229759/1000000)⟩, ⟨257, true, (52579/250000)⟩, ⟨568, true, (114397/1000000)⟩, ⟨146, true, (92193/500000)⟩, ⟨78, true, (17527/62500)⟩, ⟨47, true, (32159/200000)⟩, ⟨56, true, (52807/250000)⟩, ⟨26, true, (250019/1000000)⟩, ⟨367, true, (43299/250000)⟩, ⟨127, true, (32209/250000)⟩, ⟨157, true, (185087/1000000)⟩, ⟨147, true, (86017/500000)⟩, ⟨149, true, (7137/62500)⟩, ⟨17, true, (72723/500000)⟩, ⟨346, true, (125477/1000000)⟩, ⟨123, true, (10113/40000)⟩, ⟨478, true, (329483/1000000)⟩, ⟨138, true, (422809/1000000)⟩, ⟨135, true, (743271/1000000)⟩, ⟨134, true, (141141/200000)⟩, ⟨124, true, (141141/200000)⟩, ⟨357, false, (584301/1000000)⟩, ⟨468, true, (32657/250000)⟩, ⟨36, true, (19683/62500)⟩, ⟨156, true, (61873/250000)⟩, ⟨457, true, (65519/500000)⟩, ⟨267, true, (36041/200000)⟩, ⟨567, true, (143421/1000000)⟩, ⟨348, false, (119393/500000)⟩, ⟨347, false, (591307/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51706621541/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 29, 31, 39, 40, 42, 45, 48, 51, 52, 53, 58, 60, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 71, [42, 65, 10], ⟨126, false, (599109/1000000)⟩⟩, ⟨.polynomial 35, [17, 34, 53], ⟨126, true, (402041/1000000)⟩⟩, ⟨.polynomial 79, [42, 37, 26], ⟨148, false, (86559/125000)⟩⟩, ⟨.polynomial 38, [63, 18, 37], ⟨357, true, (409617/1000000)⟩⟩, ⟨.polynomial 39, [63, 19, 56], ⟨136, true, (89799/250000)⟩⟩, ⟨.polynomial 41, [15, 34, 56], ⟨148, true, (204007/500000)⟩⟩, ⟨.polynomial 72, [37, 15, 57], ⟨158, true, (454889/1000000)⟩⟩, ⟨.polynomial 42, [10], ⟨13, true, (423533/1000000)⟩⟩]
def state78 : List Endpoint := [⟨13, true, (423533/1000000)⟩, ⟨158, true, (454889/1000000)⟩, ⟨148, true, (204007/500000)⟩, ⟨136, true, (89799/250000)⟩, ⟨357, true, (409617/1000000)⟩, ⟨148, false, (86559/125000)⟩, ⟨126, true, (402041/1000000)⟩, ⟨126, false, (599109/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 87, [34], ⟨145, false, (58859/200000)⟩⟩, ⟨.polynomial 74, [34], ⟨345, false, (256729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 31, 80, 40, 79, 6, 42], ⟨567, true, (143473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 28, 31, 80, 15, 77, 38], ⟨247, true, (383161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 29, 32, 81, 26, 76, 10], ⟨267, true, (180581/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 30, 33, 82, 83, 68, 23], ⟨467, true, (105877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 24, 12, 79, 81, 75, 38], ⟨368, true, (63997/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 33, 31, 3, 82, 76, 39], ⟨378, true, (29647/125000)⟩⟩]
def state79 : List Endpoint := [⟨378, true, (29647/125000)⟩, ⟨368, true, (63997/500000)⟩, ⟨467, true, (105877/1000000)⟩, ⟨267, true, (180581/1000000)⟩, ⟨247, true, (383161/1000000)⟩, ⟨567, true, (143473/1000000)⟩, ⟨345, false, (256729/1000000)⟩, ⟨145, false, (58859/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [57, 23, 79, 4, 57], ⟨479, false, (200167/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 69, 4, 33, 83, 73, 72], ⟨457, true, (131067/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [54, 4, 33, 39, 43, 74, 35], ⟨156, true, (123773/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 0, 14, 79, 90, 11], ⟨36, true, (315047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [59, 1, 15, 80, 21, 42], ⟨236, true, (174539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [60, 2, 16, 81, 83, 47], ⟨346, true, (31373/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [50, 11, 37, 82, 83, 76, 45], ⟨468, true, (130639/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [60, 73, 7, 82, 15, 25], ⟨17, true, (145593/1000000)⟩⟩]
def state80 : List Endpoint := [⟨17, true, (145593/1000000)⟩, ⟨468, true, (130639/1000000)⟩, ⟨346, true, (31373/250000)⟩, ⟨236, true, (174539/1000000)⟩, ⟨36, true, (315047/1000000)⟩, ⟨156, true, (123773/500000)⟩, ⟨457, true, (131067/1000000)⟩, ⟨479, false, (200167/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [61, 74, 8, 83, 50, 18], ⟨147, true, (172059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [62, 75, 9, 84, 50, 18], ⟨157, true, (11569/62500)⟩⟩, ⟨.polynomial 43, [12, 78], ⟨124, true, (705727/1000000)⟩⟩, ⟨.polynomial 44, [13, 33], ⟨249, true, (145077/200000)⟩⟩, ⟨.polynomial 45, [14, 80], ⟨134, true, (705727/1000000)⟩⟩, ⟨.polynomial 46, [18, 81], ⟨135, true, (743323/1000000)⟩⟩, ⟨.polynomial 80, [10, 100, 8], ⟨34, true, (533539/1000000)⟩⟩, ⟨.polynomial 47, [43, 7, 6], ⟨14, true, (478447/1000000)⟩⟩]
def state81 : List Endpoint := [⟨14, true, (478447/1000000)⟩, ⟨34, true, (533539/1000000)⟩, ⟨135, true, (743323/1000000)⟩, ⟨134, true, (705727/1000000)⟩, ⟨249, true, (145077/200000)⟩, ⟨124, true, (705727/1000000)⟩, ⟨157, true, (11569/62500)⟩, ⟨147, true, (172059/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨14, true, (478447/1000000)⟩, ⟨34, true, (533539/1000000)⟩, ⟨135, true, (743323/1000000)⟩, ⟨134, true, (705727/1000000)⟩, ⟨249, true, (145077/200000)⟩, ⟨124, true, (705727/1000000)⟩, ⟨157, true, (11569/62500)⟩, ⟨17, true, (145593/1000000)⟩, ⟨468, true, (130639/1000000)⟩, ⟨236, true, (174539/1000000)⟩, ⟨156, true, (123773/500000)⟩, ⟨457, true, (131067/1000000)⟩, ⟨479, false, (200167/500000)⟩, ⟨378, true, (29647/125000)⟩, ⟨368, true, (63997/500000)⟩, ⟨467, true, (105877/1000000)⟩, ⟨267, true, (180581/1000000)⟩, ⟨247, true, (383161/1000000)⟩, ⟨567, true, (143473/1000000)⟩, ⟨345, false, (256729/1000000)⟩, ⟨145, false, (58859/200000)⟩, ⟨13, true, (423533/1000000)⟩, ⟨136, true, (89799/250000)⟩, ⟨148, false, (86559/125000)⟩, ⟨239, true, (74413/200000)⟩, ⟨24, true, (436019/1000000)⟩, ⟨68, true, (37887/200000)⟩, ⟨257, true, (52579/250000)⟩, ⟨568, true, (114397/1000000)⟩, ⟨146, true, (92193/500000)⟩, ⟨78, true, (17527/62500)⟩, ⟨56, true, (52807/250000)⟩, ⟨127, true, (32209/250000)⟩, ⟨149, true, (7137/62500)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (164777/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 32, 36, 37, 40, 41, 42, 43, 45, 48, 51, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 48, [64, 26, 8], ⟨48, true, (206537/500000)⟩⟩, ⟨.polynomial 49, [64, 8, 7], ⟨15, true, (423697/1000000)⟩⟩, ⟨.polynomial 81, [9, 32, 47], ⟨18, true, (20761/40000)⟩⟩, ⟨.polynomial 50, [12, 61, 57], ⟨235, true, (360539/1000000)⟩⟩, ⟨.polynomial 75, [31, 36, 10], ⟨125, true, (16383/31250)⟩⟩, ⟨.polynomial 51, [58, 18, 50], ⟨138, true, (52897/125000)⟩⟩, ⟨.polynomial 52, [35, 14, 52], ⟨148, true, (16321/40000)⟩⟩, ⟨.polynomial 53, [22, 15, 50], ⟨478, true, (82379/250000)⟩⟩]
def state82 : List Endpoint := [⟨478, true, (82379/250000)⟩, ⟨148, true, (16321/40000)⟩, ⟨138, true, (52897/125000)⟩, ⟨125, true, (16383/31250)⟩, ⟨235, true, (360539/1000000)⟩, ⟨18, true, (20761/40000)⟩, ⟨15, true, (423697/1000000)⟩, ⟨48, true, (206537/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [18, 36, 54], ⟨158, true, (454943/1000000)⟩⟩, ⟨.polynomial 55, [34, 4, 75, 69, 47], ⟨25, true, (145199/500000)⟩⟩, ⟨.polynomial 56, [77, 12, 31, 6, 52], ⟨123, true, (126543/500000)⟩⟩, ⟨.polynomial 58, [7, 33, 0, 65, 47], ⟨236, true, (87303/500000)⟩⟩, ⟨.polynomial 6, [68, 34, 15, 66, 48], ⟨346, true, (62747/500000)⟩⟩, ⟨.polynomial 59, [38, 63, 13, 73, 51], ⟨45, true, (42747/200000)⟩⟩, ⟨.polynomial 82, [33, 37, 69, 64, 17], ⟨458, false, (14727/62500)⟩⟩, ⟨.polynomial 88, [50, 35, 71, 63, 17], ⟨459, false, (28267/100000)⟩⟩]
def state83 : List Endpoint := [⟨459, false, (28267/100000)⟩, ⟨458, false, (14727/62500)⟩, ⟨45, true, (42747/200000)⟩, ⟨346, true, (62747/500000)⟩, ⟨236, true, (87303/500000)⟩, ⟨123, true, (126543/500000)⟩, ⟨25, true, (145199/500000)⟩, ⟨158, true, (454943/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 9, [82, 49, 78, 21, 57], ⟨129, true, (50633/500000)⟩⟩, ⟨.polynomial 83, [38, 62, 14, 70, 51], ⟨17, true, (9101/62500)⟩⟩, ⟨.polynomial 10, [21, 66, 70, 68, 54], ⟨149, true, (57097/500000)⟩⟩, ⟨.polynomial 11, [22, 64, 72, 12, 53], ⟨147, true, (5377/31250)⟩⟩, ⟨.polynomial 12, [22, 65, 73, 11, 54], ⟨157, true, (1157/6250)⟩⟩, ⟨.polynomial 77, [38, 65, 78, 1, 33], ⟨127, true, (64491/500000)⟩⟩, ⟨.polynomial 16, [73, 12, 79, 87, 46, 85, 61], ⟨237, true, (11639/62500)⟩⟩, ⟨.polynomial 17, [45, 86, 70, 88, 76, 54, 63], ⟨367, true, (86627/500000)⟩⟩]
def state84 : List Endpoint := [⟨367, true, (86627/500000)⟩, ⟨237, true, (11639/62500)⟩, ⟨127, true, (64491/500000)⟩, ⟨157, true, (1157/6250)⟩, ⟨147, true, (5377/31250)⟩, ⟨149, true, (57097/500000)⟩, ⟨17, true, (9101/62500)⟩, ⟨129, true, (50633/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨367, true, (86627/500000)⟩, ⟨237, true, (11639/62500)⟩, ⟨127, true, (64491/500000)⟩, ⟨157, true, (1157/6250)⟩, ⟨147, true, (5377/31250)⟩, ⟨149, true, (57097/500000)⟩, ⟨17, true, (9101/62500)⟩, ⟨129, true, (50633/500000)⟩, ⟨459, false, (28267/100000)⟩, ⟨458, false, (14727/62500)⟩, ⟨45, true, (42747/200000)⟩, ⟨346, true, (62747/500000)⟩, ⟨236, true, (87303/500000)⟩, ⟨123, true, (126543/500000)⟩, ⟨478, true, (82379/250000)⟩, ⟨138, true, (52897/125000)⟩, ⟨15, true, (423697/1000000)⟩, ⟨48, true, (206537/500000)⟩, ⟨14, true, (478447/1000000)⟩, ⟨34, true, (533539/1000000)⟩, ⟨135, true, (743323/1000000)⟩, ⟨134, true, (705727/1000000)⟩, ⟨249, true, (145077/200000)⟩, ⟨124, true, (705727/1000000)⟩, ⟨468, true, (130639/1000000)⟩, ⟨457, true, (131067/1000000)⟩, ⟨368, true, (63997/500000)⟩, ⟨467, true, (105877/1000000)⟩, ⟨267, true, (180581/1000000)⟩, ⟨567, true, (143473/1000000)⟩, ⟨13, true, (423533/1000000)⟩, ⟨136, true, (89799/250000)⟩, ⟨24, true, (436019/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 38, 39, 40, 42, 45, 46, 49, 58, 60, 61, 62, 64, 66, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 62, [32, 31, 50, 30, 55, 13, 35], ⟨26, true, (250477/1000000)⟩⟩, ⟨.polynomial 64, [11, 46, 26, 31, 55, 22, 35], ⟨47, true, (40223/250000)⟩⟩, ⟨.polynomial 65, [0, 17, 16, 32, 19, 47, 37], ⟨78, true, (140367/500000)⟩⟩, ⟨.polynomial 84, [23, 58, 19, 14, 33, 46, 41], ⟨146, true, (23059/125000)⟩⟩, ⟨.polynomial 26, [9, 32, 11, 31, 26, 45, 40], ⟨679, true, (56363/500000)⟩⟩, ⟨.polynomial 85, [24, 45, 23, 31, 35, 29, 40], ⟨68, true, (47401/250000)⟩⟩, ⟨.polynomial 28, [5, 61, 56], ⟨24, true, (436477/1000000)⟩⟩, ⟨.polynomial 89, [62, 1, 31], ⟨48, true, (413243/1000000)⟩⟩]
def state85 : List Endpoint := [⟨48, true, (413243/1000000)⟩, ⟨24, true, (436477/1000000)⟩, ⟨68, true, (47401/250000)⟩, ⟨679, true, (56363/500000)⟩, ⟨146, true, (23059/125000)⟩, ⟨78, true, (140367/500000)⟩, ⟨47, true, (40223/250000)⟩, ⟨26, true, (250477/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 31, [62, 14, 11], ⟨15, true, (52967/125000)⟩⟩, ⟨.polynomial 70, [15, 6, 48], ⟨18, true, (10387/20000)⟩⟩, ⟨.polynomial 33, [22, 59, 56], ⟨235, true, (180303/500000)⟩⟩, ⟨.polynomial 34, [12, 59, 55], ⟨239, true, (5816/15625)⟩⟩, ⟨.polynomial 90, [40, 60, 7], ⟨269, true, (386307/1000000)⟩⟩, ⟨.polynomial 38, [59, 13, 42], ⟨357, true, (409727/1000000)⟩⟩, ⟨.polynomial 39, [59, 14, 55], ⟨136, true, (179627/500000)⟩⟩, ⟨.polynomial 41, [11, 39, 55], ⟨148, true, (408111/1000000)⟩⟩]
def state86 : List Endpoint := [⟨148, true, (408111/1000000)⟩, ⟨136, true, (179627/500000)⟩, ⟨357, true, (409727/1000000)⟩, ⟨269, true, (386307/1000000)⟩, ⟨239, true, (5816/15625)⟩, ⟨235, true, (180303/500000)⟩, ⟨18, true, (10387/20000)⟩, ⟨15, true, (52967/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨148, true, (408111/1000000)⟩, ⟨136, true, (179627/500000)⟩, ⟨357, true, (409727/1000000)⟩, ⟨269, true, (386307/1000000)⟩, ⟨239, true, (5816/15625)⟩, ⟨235, true, (180303/500000)⟩, ⟨18, true, (10387/20000)⟩, ⟨15, true, (52967/125000)⟩, ⟨48, true, (413243/1000000)⟩, ⟨24, true, (436477/1000000)⟩, ⟨127, true, (64491/500000)⟩, ⟨157, true, (1157/6250)⟩, ⟨147, true, (5377/31250)⟩, ⟨17, true, (9101/62500)⟩, ⟨459, false, (28267/100000)⟩, ⟨458, false, (14727/62500)⟩, ⟨478, true, (82379/250000)⟩, ⟨138, true, (52897/125000)⟩, ⟨135, true, (743323/1000000)⟩, ⟨134, true, (705727/1000000)⟩, ⟨249, true, (145077/200000)⟩, ⟨124, true, (705727/1000000)⟩, ⟨138, false, (18887064850973/31375000000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20, 22, 24, 25, 30, 31, 36, 37, 38, 39, 49, 52, 53, 55, 58, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 42, [7], ⟨13, true, (52967/125000)⟩⟩, ⟨.polynomial 87, [20], ⟨145, false, (294273/1000000)⟩⟩, ⟨.polynomial 74, [20], ⟨345, false, (256677/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 14, 16, 37, 12, 34, 24], ⟨247, true, (383301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [27, 16, 14, 0, 36, 33, 21], ⟨378, true, (237389/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [27, 30, 0, 32, 24, 5], ⟨147, true, (172077/1000000)⟩⟩]
def state87 : List Endpoint := [⟨147, true, (172077/1000000)⟩, ⟨378, true, (237389/1000000)⟩, ⟨247, true, (383301/1000000)⟩, ⟨345, false, (256677/1000000)⟩, ⟨145, false, (294273/1000000)⟩, ⟨13, true, (52967/125000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-52967/125000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-10387/20000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-5816/15625),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-145077/200000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-52897/125000),[])]
def factor5 : Polynomial := [((-743323/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-705727/1000000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-743323/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-705727/1000000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-179627/500000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-82379/250000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-172077/1000000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-386307/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-409727/1000000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[10]), ((-107171/125000),[])]
def factor18 : Polynomial := [(1,[13]), ((-81033/100000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-436477/1000000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-413243/1000000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]), (-1,[1]), ((-180303/500000),[])]
def factor31 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (52967/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((52967/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (10387/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((10387/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (5816/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((5816/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (145077/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((145077/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (52897/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((52897/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (256677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((256677/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (705727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((705727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (743323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((743323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (294273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((294273/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (179627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((179627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (82379/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((82379/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (172077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((172077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (386307/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((386307/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (409727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((409727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (14727/62500)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((14727/62500):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (28267/100000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((28267/100000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (436477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((436477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (413243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((413243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (180303/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((180303/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((66613/500000),(14171/40000)), ((80501/500000),(3049/6250)), ((681409/1000000),(857163/1000000)), ((313613/500000),(857163/1000000)), ((681409/1000000),(857163/1000000)), ((162873/250000),(436453/500000)), ((67287/125000),(153343/200000)), ((102473/250000),(325617/500000)), ((9187/40000),(219749/500000)), ((58671/125000),(679433/1000000)), ((86087/100000),1), ((104487/500000),(216881/500000)), ((12573/100000),(85663/250000)), ((405223/500000),1)]

def box0 : Box := [((31/251),(71429/200000)), ((31/251),(504271/1000000)), ((164777/250000),(220/251)), ((123481/200000),(220/251)), ((132053/200000),(220/251)), ((128571/200000),(220/251)), ((500869/1000000),(156699/200000)), ((377731/1000000),(342869/500000)), ((43301/200000),(234371/500000)), ((89223/200000),(705087/1000000)), ((208561/250000),1), ((94359/500000),(229999/500000)), ((31/251),(368861/1000000)), ((202263/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(7861/20000)⟩, ⟨1,0,false,(71429/200000)⟩, ⟨1,5,true,(128571/200000)⟩, ⟨2,1,false,(504271/1000000)⟩, ⟨3,12,false,(368861/1000000)⟩, ⟨4,11,true,(94359/500000)⟩, ⟨5,4,true,(132053/200000)⟩, ⟨6,3,true,(123481/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmppmpppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(71429/200000)), ((31/251),(504271/1000000)), ((164777/250000),(220/251)), ((124273/200000),(220/251)), ((334669/500000),(220/251)), ((128571/200000),(220/251)), ((127453/250000),(156699/200000)), ((5932/15625),(671053/1000000)), ((43301/200000),(234371/500000)), ((89223/200000),(692439/1000000)), ((208561/250000),1), ((94359/500000),(455923/1000000)), ((31/251),(368861/1000000)), ((202263/250000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(334669/500000)⟩, ⟨8,3,true,(124273/200000)⟩, ⟨9,7,true,(5932/15625)⟩, ⟨10,11,false,(455923/1000000)⟩, ⟨11,9,false,(352209/500000)⟩, ⟨12,7,false,(671053/1000000)⟩, ⟨13,9,false,(692439/1000000)⟩, ⟨14,6,true,(127453/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(71429/200000)), ((31/251),(504271/1000000)), ((334669/500000),(432391/500000)), ((124273/200000),(874541/1000000)), ((334669/500000),(432391/500000)), ((128571/200000),(874541/1000000)), ((127453/250000),(156699/200000)), ((5932/15625),(671053/1000000)), ((43301/200000),(29173/62500)), ((89223/200000),(692439/1000000)), ((107171/125000),1), ((94359/500000),(455923/1000000)), ((31/251),(368861/1000000)), ((81033/100000),1)]
def cutGroup2 : List Cut := [⟨15,8,false,(29173/62500)⟩, ⟨16,2,true,(334669/500000)⟩, ⟨17,10,true,(107171/125000)⟩, ⟨18,13,true,(81033/100000)⟩, ⟨19,2,false,(432391/500000)⟩, ⟨20,4,false,(432391/500000)⟩, ⟨21,3,false,(874541/1000000)⟩, ⟨22,5,false,(874541/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62757/500000),(355191/1000000)), ((156277/1000000),(504271/1000000)), ((334669/500000),(432391/500000)), ((124273/200000),(432391/500000)), ((334669/500000),(432391/500000)), ((10076/15625),(874541/1000000)), ((127453/250000),(156699/200000)), ((5932/15625),(671053/1000000)), ((43301/200000),(29173/62500)), ((89223/200000),(692439/1000000)), ((107171/125000),1), ((94359/500000),(451539/1000000)), ((123829/1000000),(368861/1000000)), ((81033/100000),1)]
def cutGroup3 : List Cut := [⟨23,12,true,(123829/1000000)⟩, ⟨24,1,true,(123829/1000000)⟩, ⟨25,3,false,(432391/500000)⟩, ⟨26,0,true,(62757/500000)⟩, ⟨27,1,true,(156277/1000000)⟩, ⟨28,11,false,(451539/1000000)⟩, ⟨1,0,false,(355191/1000000)⟩, ⟨1,5,true,(10076/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62757/500000),(355191/1000000)), ((156277/1000000),(246279/500000)), ((334669/500000),(21561/25000)), ((62233/100000),(432391/500000)), ((670737/1000000),(432391/500000)), ((10076/15625),(874541/1000000)), ((127453/250000),(156699/200000)), ((5932/15625),(671053/1000000)), ((43301/200000),(29173/62500)), ((89223/200000),(692439/1000000)), ((107171/125000),1), ((40039/200000),(451539/1000000)), ((124161/1000000),(173363/500000)), ((81033/100000),1)]
def cutGroup4 : List Cut := [⟨29,12,true,(124161/1000000)⟩, ⟨30,1,false,(31511/62500)⟩, ⟨2,1,false,(246279/500000)⟩, ⟨3,12,false,(173363/500000)⟩, ⟨31,2,false,(21561/25000)⟩, ⟨4,11,true,(40039/200000)⟩, ⟨5,4,true,(670737/1000000)⟩, ⟨6,3,true,(62233/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62757/500000),(355191/1000000)), ((156277/1000000),(246279/500000)), ((334669/500000),(21561/25000)), ((625451/1000000),(432391/500000)), ((677723/1000000),(432391/500000)), ((10076/15625),(87443/100000)), ((20883/40000),(156699/200000)), ((193797/500000),(671053/1000000)), ((43301/200000),(227143/500000)), ((45199/100000),(692439/1000000)), ((107171/125000),1), ((40039/200000),(444211/1000000)), ((124161/1000000),(173363/500000)), ((81033/100000),1)]
def cutGroup5 : List Cut := [⟨7,4,true,(677723/1000000)⟩, ⟨8,3,true,(625451/1000000)⟩, ⟨32,5,false,(87443/100000)⟩, ⟨9,6,true,(20883/40000)⟩, ⟨9,7,true,(193797/500000)⟩, ⟨10,11,false,(444211/1000000)⟩, ⟨33,8,false,(227143/500000)⟩, ⟨33,9,true,(45199/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((131697/1000000),(355191/1000000)), ((156277/1000000),(246279/500000)), ((677723/1000000),(26877/31250)), ((625451/1000000),(432391/500000)), ((677723/1000000),(21561/25000)), ((10076/15625),(87443/100000)), ((20883/40000),(77099/100000)), ((193797/500000),(330727/500000)), ((113519/500000),(227143/500000)), ((45199/100000),(341877/500000)), ((107171/125000),1), ((40039/200000),(444211/1000000)), ((124161/1000000),(173363/500000)), ((81033/100000),1)]
def cutGroup6 : List Cut := [⟨12,7,false,(330727/500000)⟩, ⟨34,8,true,(113519/500000)⟩, ⟨35,6,false,(77099/100000)⟩, ⟨13,9,false,(341877/500000)⟩, ⟨16,2,true,(677723/1000000)⟩, ⟨16,4,false,(21561/25000)⟩, ⟨36,0,true,(131697/1000000)⟩, ⟨19,2,false,(26877/31250)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((66071/500000),(14171/40000)), ((80501/500000),(246279/500000)), ((677723/1000000),(26877/31250)), ((625451/1000000),(26877/31250)), ((677723/1000000),(26877/31250)), ((162873/250000),(6989/8000)), ((20883/40000),(77099/100000)), ((193797/500000),(330727/500000)), ((113519/500000),(227143/500000)), ((45199/100000),(341877/500000)), ((107171/125000),1), ((40039/200000),(444211/1000000)), ((125349/1000000),(173363/500000)), ((81033/100000),1)]
def cutGroup7 : List Cut := [⟨20,4,false,(26877/31250)⟩, ⟨22,5,false,(6989/8000)⟩, ⟨23,12,true,(125349/1000000)⟩, ⟨25,3,false,(26877/31250)⟩, ⟨26,0,true,(66071/500000)⟩, ⟨27,1,true,(80501/500000)⟩, ⟨1,0,false,(14171/40000)⟩, ⟨1,5,true,(162873/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66071/500000),(14171/40000)), ((80501/500000),(3049/6250)), ((677723/1000000),(859063/1000000)), ((312943/500000),(26877/31250)), ((681409/1000000),(26877/31250)), ((162873/250000),(6989/8000)), ((20883/40000),(77099/100000)), ((193797/500000),(330727/500000)), ((113519/500000),(227143/500000)), ((45199/100000),(341877/500000)), ((86087/100000),1), ((104487/500000),(444211/1000000)), ((7839/62500),(85663/250000)), ((81033/100000),1)]
def cutGroup8 : List Cut := [⟨29,12,true,(7839/62500)⟩, ⟨2,1,false,(3049/6250)⟩, ⟨3,12,false,(85663/250000)⟩, ⟨31,2,false,(859063/1000000)⟩, ⟨31,10,true,(86087/100000)⟩, ⟨4,11,true,(104487/500000)⟩, ⟨6,3,true,(312943/500000)⟩, ⟨7,4,true,(681409/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66071/500000),(14171/40000)), ((80501/500000),(3049/6250)), ((677723/1000000),(859063/1000000)), ((313613/500000),(26877/31250)), ((681409/1000000),(26877/31250)), ((162873/250000),(13647/15625)), ((67287/125000),(77099/100000)), ((102473/250000),(330727/500000)), ((113519/500000),(219749/500000)), ((58671/125000),(341877/500000)), ((86087/100000),1), ((104487/500000),(216881/500000)), ((7839/62500),(85663/250000)), ((405223/500000),1)]
def cutGroup9 : List Cut := [⟨8,3,true,(313613/500000)⟩, ⟨32,5,false,(13647/15625)⟩, ⟨32,13,true,(405223/500000)⟩, ⟨9,6,true,(67287/125000)⟩, ⟨9,7,true,(102473/250000)⟩, ⟨10,11,false,(216881/500000)⟩, ⟨33,8,false,(219749/500000)⟩, ⟨33,9,true,(58671/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((66613/500000),(14171/40000)), ((80501/500000),(3049/6250)), ((681409/1000000),(857163/1000000)), ((313613/500000),(26877/31250)), ((681409/1000000),(859063/1000000)), ((162873/250000),(13647/15625)), ((67287/125000),(153343/200000)), ((102473/250000),(325617/500000)), ((9187/40000),(219749/500000)), ((58671/125000),(679433/1000000)), ((86087/100000),1), ((104487/500000),(216881/500000)), ((7839/62500),(85663/250000)), ((405223/500000),1)]
def cutGroup10 : List Cut := [⟨12,7,false,(325617/500000)⟩, ⟨34,8,true,(9187/40000)⟩, ⟨35,6,false,(153343/200000)⟩, ⟨13,9,false,(679433/1000000)⟩, ⟨16,2,true,(681409/1000000)⟩, ⟨16,4,false,(859063/1000000)⟩, ⟨36,0,true,(66613/500000)⟩, ⟨19,2,false,(857163/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,4,false,(857163/1000000)⟩, ⟨22,5,false,(436453/500000)⟩, ⟨23,12,true,(12573/100000)⟩, ⟨25,3,false,(857163/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true] ++ base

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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-228602739753/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-79896758331/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-35950357337/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-9692646651/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((4279200903/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-7276043551/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-362270763/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-482700239/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-3137601971/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-46297641537/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-241911/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1087650177/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1141043251/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((488936883/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-38901695041/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((23102442419/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨158, false, (363909028217/500000000000)⟩, ⟨148, false, (65037932359/100000000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨358, false, (318591/1000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨128, false, (50137683607/62500000000)⟩, ⟨259, false, (731433/1000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨239, false, (696161/1000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (95908543083/500000000000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (102162021419/250000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (13180855523/125000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (338757/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (109619087947/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (46297641537/250000000000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (487751965369/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (297217/1000000)⟩, ⟨45, true, (26833501657/125000000000)⟩, ⟨36, true, (228602739753/1000000000000)⟩, ⟨13, true, (202526338753/1000000000000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (29064700557/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (115166871491/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (363909028217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((363909028217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (65037932359/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((65037932359/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (71708665763/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((71708665763/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (318591/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((318591/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (857163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((857163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (206507181699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((206507181699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (862178578113/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((862178578113/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (50137683607/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((50137683607/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (731433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((731433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (108653981667/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((108653981667/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (435185672757/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((435185672757/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (696161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((696161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (316993553571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((316993553571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (3962664549/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((3962664549/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (4623/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((4623/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (857163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((857163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (98166498343/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((98166498343/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1873762131/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1873762131/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (95908543083/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-95908543083/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (102162021419/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-102162021419/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (13180855523/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-13180855523/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (137821421887/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-137821421887/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (338757/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-338757/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (109619087947/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-109619087947/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (142837/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-142837/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (46297641537/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-46297641537/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (487751965369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-487751965369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (297217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-297217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (26833501657/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-26833501657/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (228602739753/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-228602739753/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (202526338753/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-202526338753/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (681409/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-681409/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (29064700557/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-29064700557/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (115166871491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-115166871491/500000000000))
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
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(-1,[137, 58]), (-1,[178, 35]), (1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 9 3 1 7 8
def clause : Clause := [[(-1,[137, 589]), (-1,[178, 359]), (-1,[378, 159]), (1,[138, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (-1,[46, 128]), (1,[26, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 2 3 5 6
def clause : Clause := [[(-1,[235, 168]), (-1,[356, 128]), (-1,[256, 138]), (1,[236, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 5 6 3 4 7 8
def clause : Clause := [[(1,[347, 568]), (-1,[478, 356]), (-1,[378, 456]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (1,[17, 138]), (-1,[18, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 3 4 7 8
def clause : Clause := [[(1,[347, 58]), (-1,[478, 35]), (-1,[378, 45]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    signed_clause hs C88.terms (by
      have h := p.upper_area.2
      norm_num [C88.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    signed_clause hs C95.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [C95.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C107.terms (by
      have h := p.upper_area.1
      norm_num [C107.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 69, 56], ⟨24, true, (151129/500000)⟩⟩, ⟨.polynomial 1, [53, 51, 21], ⟨128, true, (37119/100000)⟩⟩, ⟨.polynomial 2, [76, 71, 74, 73, 18], ⟨56, true, (143181/1000000)⟩⟩, ⟨.polynomial 3, [60, 52, 58, 54, 12], ⟨127, true, (52051/500000)⟩⟩, ⟨.polynomial 4, [78, 45, 77, 47, 8], ⟨36, true, (243767/1000000)⟩⟩, ⟨.polynomial 5, [53, 46, 52, 48, 9], ⟨346, true, (121789/1000000)⟩⟩, ⟨.polynomial 6, [54, 45, 52, 50, 12], ⟨358, true, (121081/1000000)⟩⟩, ⟨.polynomial 7, [84, 37, 70, 64, 21], ⟨129, true, (98949/1000000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (98949/1000000)⟩, ⟨358, true, (121081/1000000)⟩, ⟨346, true, (121789/1000000)⟩, ⟨36, true, (243767/1000000)⟩, ⟨127, true, (52051/500000)⟩, ⟨56, true, (143181/1000000)⟩, ⟨128, true, (37119/100000)⟩, ⟨24, true, (151129/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 33, 46, 44, 12], ⟨149, true, (120157/1000000)⟩⟩, ⟨.polynomial 9, [56, 29, 49, 40, 11], ⟨147, true, (157737/1000000)⟩⟩, ⟨.polynomial 10, [54, 30, 50, 36, 12], ⟨157, true, (35751/200000)⟩⟩, ⟨.polynomial 11, [50, 36, 49, 37, 15], ⟨189, true, (81641/500000)⟩⟩, ⟨.polynomial 12, [49, 90, 61, 86, 71, 80, 24], ⟨237, true, (17467/100000)⟩⟩, ⟨.polynomial 13, [54, 81, 35, 87, 53, 10, 26], ⟨367, true, (40469/250000)⟩⟩, ⟨.polynomial 14, [54, 81, 34, 88, 53, 82, 27], ⟨378, true, (106209/500000)⟩⟩, ⟨.polynomial 15, [73, 77, 47, 90, 69, 83, 23], ⟨47, true, (135539/1000000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (135539/1000000)⟩, ⟨378, true, (106209/500000)⟩, ⟨367, true, (40469/250000)⟩, ⟨237, true, (17467/100000)⟩, ⟨189, true, (81641/500000)⟩, ⟨157, true, (35751/200000)⟩, ⟨147, true, (157737/1000000)⟩, ⟨149, true, (120157/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 59, 82, 64, 85, 60, 31], ⟨146, true, (38509/250000)⟩⟩, ⟨.polynomial 17, [83, 10, 38, 91, 81, 60, 21], ⟨68, true, (35903/250000)⟩⟩, ⟨.polynomial 18, [17, 7, 75, 86, 95, 52, 32], ⟨257, true, (173559/1000000)⟩⟩, ⟨.polynomial 19, [59, 42, 39, 61, 4, 44, 21], ⟨579, true, (120449/1000000)⟩⟩, ⟨.polynomial 20, [19, 41, 76, 84, 89, 18, 21], ⟨26, true, (136193/1000000)⟩⟩, ⟨.polynomial 21, [82, 42, 64, 19, 74, 60, 21], ⟨236, true, (118731/1000000)⟩⟩, ⟨.polynomial 22, [78, 42, 51, 20, 77, 43, 23], ⟨267, true, (106271/1000000)⟩⟩, ⟨.polynomial 23, [78, 11, 72, 54, 77, 43, 30], ⟨479, true, (42397/250000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (42397/250000)⟩, ⟨267, true, (106271/1000000)⟩, ⟨236, true, (118731/1000000)⟩, ⟨26, true, (136193/1000000)⟩, ⟨579, true, (120449/1000000)⟩, ⟨257, true, (173559/1000000)⟩, ⟨68, true, (35903/250000)⟩, ⟨146, true, (38509/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [72, 46, 60, 10, 68, 53, 30], ⟨567, true, (58071/500000)⟩⟩, ⟨.polynomial 25, [16, 11, 63, 54, 70, 47, 31], ⟨679, true, (99951/1000000)⟩⟩, ⟨.polynomial 26, [5, 95, 82], ⟨24, true, (322193/1000000)⟩⟩, ⟨.polynomial 27, [11, 92, 17], ⟨14, true, (96569/250000)⟩⟩, ⟨.polynomial 28, [12, 90, 4], ⟨49, true, (398127/1000000)⟩⟩, ⟨.polynomial 29, [97, 94, 18], ⟨15, true, (72951/200000)⟩⟩, ⟨.polynomial 30, [98, 92, 10], ⟨59, true, (306449/1000000)⟩⟩, ⟨.polynomial 31, [9, 84, 74], ⟨235, true, (304731/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (304731/1000000)⟩, ⟨59, true, (306449/1000000)⟩, ⟨15, true, (72951/200000)⟩, ⟨49, true, (398127/1000000)⟩, ⟨14, true, (96569/250000)⟩, ⟨24, true, (322193/1000000)⟩, ⟨679, true, (99951/1000000)⟩, ⟨567, true, (58071/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨235, true, (304731/1000000)⟩, ⟨59, true, (306449/1000000)⟩, ⟨15, true, (72951/200000)⟩, ⟨49, true, (398127/1000000)⟩, ⟨14, true, (96569/250000)⟩, ⟨24, true, (322193/1000000)⟩, ⟨679, true, (99951/1000000)⟩, ⟨567, true, (58071/500000)⟩, ⟨267, true, (106271/1000000)⟩, ⟨26, true, (136193/1000000)⟩, ⟨579, true, (120449/1000000)⟩, ⟨257, true, (173559/1000000)⟩, ⟨68, true, (35903/250000)⟩, ⟨146, true, (38509/250000)⟩, ⟨47, true, (135539/1000000)⟩, ⟨378, true, (106209/500000)⟩, ⟨367, true, (40469/250000)⟩, ⟨237, true, (17467/100000)⟩, ⟨157, true, (35751/200000)⟩, ⟨147, true, (157737/1000000)⟩, ⟨149, true, (120157/1000000)⟩, ⟨129, true, (98949/1000000)⟩, ⟨358, true, (121081/1000000)⟩, ⟨346, true, (121789/1000000)⟩, ⟨36, true, (243767/1000000)⟩, ⟨127, true, (52051/500000)⟩, ⟨158, false, (363909028217/500000000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨358, false, (318591/1000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨239, false, (696161/1000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (13180855523/125000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (487751965369/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (26833501657/125000000000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 32, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 64, 65, 66, 67, 68, 69, 70, 72, 75, 76, 78, 79, 80, 81, 85, 86, 88, 89, 90, 92, 94, 95, 97, 99, 100, 101, 103, 106, 109, 111] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 63, 10], ⟨259, true, (6047/15625)⟩⟩, ⟨.polynomial 33, [26, 9, 46], ⟨126, true, (303373/1000000)⟩⟩, ⟨.polynomial 34, [33, 59, 21], ⟨347, false, (305721/500000)⟩⟩, ⟨.polynomial 35, [32, 60, 21], ⟨357, false, (9147/15625)⟩⟩, ⟨.polynomial 36, [62, 20, 11], ⟨357, true, (185509/500000)⟩⟩, ⟨.polynomial 37, [62, 21, 50], ⟨136, true, (86969/250000)⟩⟩, ⟨.polynomial 38, [63, 21, 49], ⟨138, true, (199209/500000)⟩⟩, ⟨.polynomial 39, [20, 56, 51], ⟨148, true, (85009/250000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (85009/250000)⟩, ⟨138, true, (199209/500000)⟩, ⟨136, true, (86969/250000)⟩, ⟨357, true, (185509/500000)⟩, ⟨357, false, (9147/15625)⟩, ⟨347, false, (305721/500000)⟩, ⟨126, true, (303373/1000000)⟩, ⟨259, true, (6047/15625)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10], ⟨13, true, (72951/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [49, 75, 84, 18, 87, 42], ⟨126, false, (292977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [50, 76, 85, 19, 14, 77], ⟨146, true, (167553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 77, 86, 20, 14, 76], ⟨469, true, (169391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [52, 78, 87, 21, 13, 11, 62], ⟨569, true, (171707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 36, 88, 37, 87, 8, 65], ⟨567, true, (64893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 33, 86, 28, 15, 64, 61], ⟨579, true, (69259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 33, 87, 89, 20, 83, 82], ⟨247, true, (7041/20000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (7041/20000)⟩, ⟨579, true, (69259/500000)⟩, ⟨567, true, (64893/500000)⟩, ⟨569, true, (171707/1000000)⟩, ⟨469, true, (169391/1000000)⟩, ⟨146, true, (167553/1000000)⟩, ⟨126, false, (292977/500000)⟩, ⟨13, true, (72951/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 34, 88, 90, 25, 80, 14], ⟨267, true, (27207/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 2, 87, 91, 92, 70, 5], ⟨467, true, (20841/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [52, 73, 81, 35, 96, 9, 89], ⟨17, true, (129303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 8, 17, 85, 88, 79, 12], ⟨368, true, (62817/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 39, 45, 4, 89, 80, 13], ⟨378, true, (27067/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 40, 46, 5, 86, 41], ⟨479, true, (87187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [54, 0, 85, 6, 89, 43], ⟨127, true, (114327/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [13, 68, 6, 0, 91, 77, 76], ⟨457, true, (66463/500000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (66463/500000)⟩, ⟨127, true, (114327/1000000)⟩, ⟨479, true, (87187/500000)⟩, ⟨378, true, (27067/125000)⟩, ⟨368, true, (62817/500000)⟩, ⟨17, true, (129303/1000000)⟩, ⟨467, true, (20841/200000)⟩, ⟨267, true, (27207/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [14, 69, 7, 1, 23, 71, 11], ⟨579, true, (7751/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [56, 14, 19, 48, 104, 30, 103], ⟨26, true, (7419/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [23, 8, 42, 49, 85, 80, 44], ⟨156, true, (240761/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [56, 0, 21, 85, 104, 18], ⟨36, true, (316121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [24, 14, 44, 86, 88, 79, 76], ⟨468, true, (30637/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [25, 15, 45, 87, 85, 76, 71], ⟨169, true, (33559/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [57, 73, 9, 87, 61, 90], ⟨347, false, (567559/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [58, 74, 10, 88, 60, 53], ⟨357, false, (279809/500000)⟩⟩]
def state7 : List Endpoint := [⟨357, false, (279809/500000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨169, true, (33559/250000)⟩, ⟨468, true, (30637/250000)⟩, ⟨36, true, (316121/1000000)⟩, ⟨156, true, (240761/1000000)⟩, ⟨26, true, (7419/40000)⟩, ⟨579, true, (7751/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨357, false, (279809/500000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨169, true, (33559/250000)⟩, ⟨468, true, (30637/250000)⟩, ⟨36, true, (316121/1000000)⟩, ⟨156, true, (240761/1000000)⟩, ⟨26, true, (7419/40000)⟩, ⟨579, true, (7751/50000)⟩, ⟨457, true, (66463/500000)⟩, ⟨378, true, (27067/125000)⟩, ⟨368, true, (62817/500000)⟩, ⟨17, true, (129303/1000000)⟩, ⟨467, true, (20841/200000)⟩, ⟨267, true, (27207/200000)⟩, ⟨247, true, (7041/20000)⟩, ⟨567, true, (64893/500000)⟩, ⟨146, true, (167553/1000000)⟩, ⟨126, false, (292977/500000)⟩, ⟨13, true, (72951/200000)⟩, ⟨148, true, (85009/250000)⟩, ⟨136, true, (86969/250000)⟩, ⟨235, true, (304731/1000000)⟩, ⟨679, true, (99951/1000000)⟩, ⟨68, true, (35903/250000)⟩, ⟨47, true, (135539/1000000)⟩, ⟨367, true, (40469/250000)⟩, ⟨237, true, (17467/100000)⟩, ⟨149, true, (120157/1000000)⟩, ⟨158, false, (363909028217/500000000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨358, false, (318591/1000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (487751965369/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (26833501657/125000000000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 26, 32, 38, 44, 46, 48, 49, 52, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [29, 44, 9, 55, 58, 19], ⟨147, true, (10477/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,8, false⟩, [30, 45, 10, 56, 31, 29], ⟨578, false, (543487/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 44, 49, 17, 23, 28, 66], ⟨236, true, (28641/200000)⟩⟩, ⟨.polynomial 41, [15, 49], ⟨124, true, (140811/200000)⟩⟩, ⟨.polynomial 42, [16, 26], ⟨249, true, (355503/500000)⟩⟩, ⟨.polynomial 43, [17, 51], ⟨134, true, (140811/200000)⟩⟩, ⟨.polynomial 44, [21, 52], ⟨135, true, (182409/250000)⟩⟩, ⟨.polynomial 0, [13, 75, 69], ⟨24, true, (14859/40000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (14859/40000)⟩, ⟨135, true, (182409/250000)⟩, ⟨134, true, (140811/200000)⟩, ⟨249, true, (355503/500000)⟩, ⟨124, true, (140811/200000)⟩, ⟨236, true, (28641/200000)⟩, ⟨578, false, (543487/1000000)⟩, ⟨147, true, (10477/62500)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [32, 19, 7], ⟨14, true, (216237/500000)⟩⟩, ⟨.polynomial 46, [77, 32, 12], ⟨48, true, (8979/25000)⟩⟩, ⟨.polynomial 47, [7, 71, 66], ⟨235, true, (65841/200000)⟩⟩, ⟨.polynomial 48, [67, 36, 26], ⟨357, true, (192331/500000)⟩⟩, ⟨.polynomial 49, [67, 21, 56], ⟨138, true, (50317/125000)⟩⟩, ⟨.polynomial 50, [29, 16, 58], ⟨148, true, (383101/1000000)⟩⟩, ⟨.polynomial 51, [26, 17, 56], ⟨478, true, (319753/1000000)⟩⟩, ⟨.polynomial 52, [20, 62, 60], ⟨158, true, (426761/1000000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (426761/1000000)⟩, ⟨478, true, (319753/1000000)⟩, ⟨148, true, (383101/1000000)⟩, ⟨138, true, (50317/125000)⟩, ⟨357, true, (192331/500000)⟩, ⟨235, true, (65841/200000)⟩, ⟨48, true, (8979/25000)⟩, ⟨14, true, (216237/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [86, 84, 20, 85, 56], ⟨56, true, (167103/1000000)⟩⟩, ⟨.polynomial 53, [89, 10, 35, 6, 56], ⟨123, true, (54813/250000)⟩⟩, ⟨.polynomial 54, [88, 73, 36, 6, 49], ⟨37, true, (237619/1000000)⟩⟩, ⟨.polynomial 55, [8, 39, 1, 75, 50], ⟨236, true, (78697/500000)⟩⟩, ⟨.polynomial 5, [79, 40, 14, 76, 51], ⟨346, true, (134357/1000000)⟩⟩, ⟨.polynomial 6, [80, 8, 78, 14, 54], ⟨358, true, (145391/1000000)⟩⟩, ⟨.polynomial 7, [93, 49, 87, 18, 60], ⟨129, true, (25907/250000)⟩⟩, ⟨.polynomial 56, [5, 22, 19, 78, 56], ⟨127, true, (29643/250000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (29643/250000)⟩, ⟨129, true, (25907/250000)⟩, ⟨358, true, (145391/1000000)⟩, ⟨346, true, (134357/1000000)⟩, ⟨236, true, (78697/500000)⟩, ⟨37, true, (237619/1000000)⟩, ⟨123, true, (54813/250000)⟩, ⟨56, true, (167103/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [18, 72, 78, 76, 55], ⟨149, true, (121247/1000000)⟩⟩, ⟨.polynomial 9, [19, 69, 80, 11, 54], ⟨147, true, (176243/1000000)⟩⟩, ⟨.polynomial 10, [19, 70, 81, 10, 55], ⟨157, true, (46867/250000)⟩⟩, ⟨.polynomial 13, [47, 94, 73, 97, 82, 10, 64], ⟨367, true, (2742/15625)⟩⟩, ⟨.polynomial 14, [83, 94, 72, 98, 15, 95, 65], ⟨378, true, (230539/1000000)⟩⟩, ⟨.polynomial 57, [75, 88, 41, 22, 3, 85, 29], ⟨146, true, (188889/1000000)⟩⟩, ⟨.polynomial 58, [22, 50, 92, 48, 98, 12, 63], ⟨26, true, (212879/1000000)⟩⟩, ⟨.polynomial 59, [100, 51, 82, 49, 99, 24, 64], ⟨56, true, (204663/1000000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (204663/1000000)⟩, ⟨26, true, (212879/1000000)⟩, ⟨146, true, (188889/1000000)⟩, ⟨378, true, (230539/1000000)⟩, ⟨367, true, (2742/15625)⟩, ⟨157, true, (46867/250000)⟩, ⟨147, true, (176243/1000000)⟩, ⟨149, true, (121247/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [101, 87, 40, 50, 99, 26, 63], ⟨47, true, (39061/250000)⟩⟩, ⟨.polynomial 61, [0, 20, 18, 51, 23, 88, 66], ⟨78, true, (61741/250000)⟩⟩, ⟨.polynomial 62, [27, 46, 54, 42, 90, 8, 35], ⟨156, true, (61079/250000)⟩⟩, ⟨.polynomial 63, [20, 91, 6, 86, 92, 50, 36], ⟨568, true, (111437/1000000)⟩⟩, ⟨.polynomial 18, [28, 9, 32, 103, 107, 44, 74], ⟨257, true, (99691/500000)⟩⟩, ⟨.polynomial 64, [51, 39, 97, 7, 32, 83, 54], ⟨479, true, (111739/500000)⟩⟩, ⟨.polynomial 65, [13, 51, 15, 50, 33, 84, 73], ⟨679, true, (1677/15625)⟩⟩, ⟨.polynomial 24, [98, 85, 91, 11, 32, 51, 72], ⟨567, true, (26329/200000)⟩⟩]
def state12 : List Endpoint := [⟨567, true, (26329/200000)⟩, ⟨679, true, (1677/15625)⟩, ⟨479, true, (111739/500000)⟩, ⟨257, true, (99691/500000)⟩, ⟨568, true, (111437/1000000)⟩, ⟨156, true, (61079/250000)⟩, ⟨78, true, (61741/250000)⟩, ⟨47, true, (39061/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨567, true, (26329/200000)⟩, ⟨679, true, (1677/15625)⟩, ⟨479, true, (111739/500000)⟩, ⟨257, true, (99691/500000)⟩, ⟨568, true, (111437/1000000)⟩, ⟨156, true, (61079/250000)⟩, ⟨78, true, (61741/250000)⟩, ⟨47, true, (39061/250000)⟩, ⟨56, true, (204663/1000000)⟩, ⟨26, true, (212879/1000000)⟩, ⟨146, true, (188889/1000000)⟩, ⟨378, true, (230539/1000000)⟩, ⟨367, true, (2742/15625)⟩, ⟨157, true, (46867/250000)⟩, ⟨147, true, (176243/1000000)⟩, ⟨149, true, (121247/1000000)⟩, ⟨127, true, (29643/250000)⟩, ⟨129, true, (25907/250000)⟩, ⟨358, true, (145391/1000000)⟩, ⟨346, true, (134357/1000000)⟩, ⟨236, true, (78697/500000)⟩, ⟨37, true, (237619/1000000)⟩, ⟨123, true, (54813/250000)⟩, ⟨478, true, (319753/1000000)⟩, ⟨14, true, (216237/500000)⟩, ⟨24, true, (14859/40000)⟩, ⟨135, true, (182409/250000)⟩, ⟨134, true, (140811/200000)⟩, ⟨124, true, (140811/200000)⟩, ⟨357, false, (279809/500000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨468, true, (30637/250000)⟩, ⟨36, true, (316121/1000000)⟩, ⟨579, true, (7751/50000)⟩, ⟨457, true, (66463/500000)⟩, ⟨368, true, (62817/500000)⟩, ⟨17, true, (129303/1000000)⟩, ⟨267, true, (27207/200000)⟩, ⟨126, false, (292977/500000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 31, 32, 33, 34, 36, 40, 41, 43, 44, 47, 48, 50, 51, 53, 57, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [75, 51, 73, 35, 21, 4, 29], ⟨68, true, (36287/200000)⟩⟩, ⟨.polynomial 67, [26, 53, 25, 68, 77, 3, 45], ⟨79, true, (109781/1000000)⟩⟩, ⟨.polynomial 26, [11, 76, 71], ⟨24, true, (398879/1000000)⟩⟩, ⟨.polynomial 29, [76, 39, 16], ⟨15, true, (409771/1000000)⟩⟩, ⟨.polynomial 30, [77, 2, 37], ⟨59, true, (357801/1000000)⟩⟩, ⟨.polynomial 68, [41, 11, 58], ⟨18, true, (469267/1000000)⟩⟩, ⟨.polynomial 31, [26, 74, 70], ⟨235, true, (171697/500000)⟩⟩, ⟨.polynomial 32, [10, 74, 40], ⟨259, true, (223701/500000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (223701/500000)⟩, ⟨235, true, (171697/500000)⟩, ⟨18, true, (469267/1000000)⟩, ⟨59, true, (357801/1000000)⟩, ⟨15, true, (409771/1000000)⟩, ⟨24, true, (398879/1000000)⟩, ⟨79, true, (109781/1000000)⟩, ⟨68, true, (36287/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [24, 45, 63], ⟨126, true, (347607/1000000)⟩⟩, ⟨.polynomial 36, [73, 21, 9], ⟨357, true, (400133/1000000)⟩⟩, ⟨.polynomial 37, [73, 22, 65], ⟨136, true, (22593/62500)⟩⟩, ⟨.polynomial 38, [74, 22, 64], ⟨138, true, (416539/1000000)⟩⟩, ⟨.polynomial 39, [22, 43, 66], ⟨148, true, (404437/1000000)⟩⟩, ⟨.polynomial 69, [18, 17, 67], ⟨158, true, (448753/1000000)⟩⟩, ⟨.polynomial 40, [10], ⟨13, true, (409771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [65, 84, 89, 24, 10, 7, 72], ⟨569, true, (189039/1000000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (189039/1000000)⟩, ⟨13, true, (409771/1000000)⟩, ⟨158, true, (448753/1000000)⟩, ⟨148, true, (404437/1000000)⟩, ⟨138, true, (416539/1000000)⟩, ⟨136, true, (22593/62500)⟩, ⟨357, true, (400133/1000000)⟩, ⟨126, true, (347607/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 35, 90, 48, 89, 6, 50], ⟨567, true, (72721/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 30, 53, 90, 14, 87, 45], ⟨247, true, (376793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 31, 54, 91, 27, 86, 9], ⟨267, true, (165791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 32, 55, 92, 93, 78, 29], ⟨467, true, (21413/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 30, 11, 89, 91, 85, 8], ⟨368, true, (12757/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 35, 37, 3, 92, 86, 9], ⟨378, true, (233063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [65, 24, 89, 4, 50, 39], ⟨127, true, (15031/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [66, 25, 90, 5, 66], ⟨479, false, (399439/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, false, (399439/1000000)⟩, ⟨127, true, (15031/125000)⟩, ⟨378, true, (233063/1000000)⟩, ⟨368, true, (12757/100000)⟩, ⟨467, true, (21413/200000)⟩, ⟨267, true, (165791/1000000)⟩, ⟨247, true, (376793/1000000)⟩, ⟨567, true, (72721/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [62, 79, 5, 1, 94, 84, 83], ⟨457, true, (67601/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [63, 80, 6, 2, 17, 81, 9], ⟨579, true, (168957/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [68, 36, 15, 45, 103, 23, 102], ⟨26, true, (110623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [57, 7, 39, 46, 53, 87, 40], ⟨156, true, (130607/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [68, 0, 17, 92, 103, 13], ⟨36, true, (331827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [69, 1, 18, 93, 22, 51], ⟨236, true, (84303/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [59, 13, 42, 94, 95, 88, 53], ⟨468, true, (65341/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [60, 14, 43, 95, 93, 87, 83], ⟨169, true, (7067/50000)⟩⟩]
def state16 : List Endpoint := [⟨169, true, (7067/50000)⟩, ⟨468, true, (65341/500000)⟩, ⟨236, true, (84303/500000)⟩, ⟨36, true, (331827/1000000)⟩, ⟨156, true, (130607/500000)⟩, ⟨26, true, (110623/500000)⟩, ⟨579, true, (168957/1000000)⟩, ⟨457, true, (67601/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨169, true, (7067/50000)⟩, ⟨468, true, (65341/500000)⟩, ⟨236, true, (84303/500000)⟩, ⟨36, true, (331827/1000000)⟩, ⟨156, true, (130607/500000)⟩, ⟨26, true, (110623/500000)⟩, ⟨579, true, (168957/1000000)⟩, ⟨457, true, (67601/500000)⟩, ⟨479, false, (399439/1000000)⟩, ⟨378, true, (233063/1000000)⟩, ⟨368, true, (12757/100000)⟩, ⟨467, true, (21413/200000)⟩, ⟨267, true, (165791/1000000)⟩, ⟨247, true, (376793/1000000)⟩, ⟨567, true, (72721/500000)⟩, ⟨13, true, (409771/1000000)⟩, ⟨158, true, (448753/1000000)⟩, ⟨148, true, (404437/1000000)⟩, ⟨136, true, (22593/62500)⟩, ⟨18, true, (469267/1000000)⟩, ⟨68, true, (36287/200000)⟩, ⟨679, true, (1677/15625)⟩, ⟨568, true, (111437/1000000)⟩, ⟨78, true, (61741/250000)⟩, ⟨47, true, (39061/250000)⟩, ⟨56, true, (204663/1000000)⟩, ⟨146, true, (188889/1000000)⟩, ⟨149, true, (121247/1000000)⟩, ⟨358, true, (145391/1000000)⟩, ⟨135, true, (182409/250000)⟩, ⟨134, true, (140811/200000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨126, false, (292977/500000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 26, 31, 33, 36, 38, 39, 40, 42, 47, 50, 58, 59, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [33, 47, 9, 57, 15, 19], ⟨17, true, (17813/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [34, 48, 10, 58, 35, 29], ⟨357, false, (555677/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [35, 49, 11, 59, 32, 19], ⟨147, true, (89851/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [36, 50, 12, 60, 32, 19], ⟨157, true, (191033/1000000)⟩⟩, ⟨.polynomial 41, [15, 53], ⟨124, true, (141383/200000)⟩⟩, ⟨.polynomial 42, [16, 26], ⟨249, true, (721243/1000000)⟩⟩, ⟨.polynomial 43, [17, 55], ⟨134, true, (141383/200000)⟩⟩, ⟨.polynomial 44, [21, 56], ⟨135, true, (186323/250000)⟩⟩]
def state17 : List Endpoint := [⟨135, true, (186323/250000)⟩, ⟨134, true, (141383/200000)⟩, ⟨249, true, (721243/1000000)⟩, ⟨124, true, (141383/200000)⟩, ⟨157, true, (191033/1000000)⟩, ⟨147, true, (89851/500000)⟩, ⟨357, false, (555677/1000000)⟩, ⟨17, true, (17813/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [13, 76, 71], ⟨24, true, (203623/500000)⟩⟩, ⟨.polynomial 45, [33, 8, 6], ⟨14, true, (9569/20000)⟩⟩, ⟨.polynomial 46, [78, 30, 11], ⟨48, true, (405117/1000000)⟩⟩, ⟨.polynomial 70, [78, 10, 7], ⟨15, true, (426537/1000000)⟩⟩, ⟨.polynomial 71, [11, 35, 59], ⟨18, true, (120617/250000)⟩⟩, ⟨.polynomial 47, [15, 75, 71], ⟨235, true, (177303/500000)⟩⟩, ⟨.polynomial 49, [71, 23, 61], ⟨138, true, (419063/1000000)⟩⟩, ⟨.polynomial 50, [41, 16, 63], ⟨148, true, (412571/1000000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (412571/1000000)⟩, ⟨138, true, (419063/1000000)⟩, ⟨235, true, (177303/500000)⟩, ⟨18, true, (120617/250000)⟩, ⟨15, true, (426537/1000000)⟩, ⟨48, true, (405117/1000000)⟩, ⟨14, true, (9569/20000)⟩, ⟨24, true, (203623/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [27, 17, 61], ⟨478, true, (330747/1000000)⟩⟩, ⟨.polynomial 52, [21, 39, 65], ⟨158, true, (465651/1000000)⟩⟩, ⟨.polynomial 53, [89, 10, 33, 4, 60], ⟨123, true, (250383/1000000)⟩⟩, ⟨.polynomial 55, [5, 37, 0, 77, 53], ⟨236, true, (22089/125000)⟩⟩, ⟨.polynomial 5, [80, 38, 13, 78, 54], ⟨346, true, (17117/125000)⟩⟩, ⟨.polynomial 6, [81, 6, 80, 13, 57], ⟨358, true, (149817/1000000)⟩⟩, ⟨.polynomial 72, [13, 76, 12, 86, 60], ⟨45, true, (43571/200000)⟩⟩, ⟨.polynomial 7, [93, 50, 89, 18, 64], ⟨129, true, (26031/250000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (26031/250000)⟩, ⟨45, true, (43571/200000)⟩, ⟨358, true, (149817/1000000)⟩, ⟨346, true, (17117/125000)⟩, ⟨236, true, (22089/125000)⟩, ⟨123, true, (250383/1000000)⟩, ⟨158, true, (465651/1000000)⟩, ⟨478, true, (330747/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 73, [39, 71, 11, 81, 57], ⟨17, true, (36161/250000)⟩⟩, ⟨.polynomial 8, [18, 75, 81, 79, 59], ⟨149, true, (60779/500000)⟩⟩, ⟨.polynomial 9, [19, 73, 83, 10, 59], ⟨147, true, (45371/250000)⟩⟩, ⟨.polynomial 10, [19, 74, 84, 9, 60], ⟨157, true, (196311/1000000)⟩⟩, ⟨.polynomial 74, [41, 74, 89, 1, 36], ⟨127, true, (129981/1000000)⟩⟩, ⟨.polynomial 75, [12, 98, 38, 6, 88, 96, 60], ⟨58, true, (15681/31250)⟩⟩, ⟨.polynomial 13, [48, 97, 79, 99, 87, 55, 70], ⟨367, true, (91497/500000)⟩⟩, ⟨.polynomial 14, [88, 1, 78, 100, 16, 98, 71], ⟨378, true, (117511/500000)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (117511/500000)⟩, ⟨367, true, (91497/500000)⟩, ⟨58, true, (15681/31250)⟩, ⟨127, true, (129981/1000000)⟩, ⟨157, true, (196311/1000000)⟩, ⟨147, true, (45371/250000)⟩, ⟨149, true, (60779/500000)⟩, ⟨17, true, (36161/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [81, 92, 43, 24, 5, 90, 30], ⟨146, true, (98939/500000)⟩⟩, ⟨.polynomial 58, [24, 51, 96, 48, 101, 14, 69], ⟨26, true, (48391/200000)⟩⟩, ⟨.polynomial 59, [11, 52, 87, 49, 102, 26, 70], ⟨56, true, (215933/1000000)⟩⟩, ⟨.polynomial 60, [12, 92, 42, 50, 102, 28, 69], ⟨47, true, (164969/1000000)⟩⟩, ⟨.polynomial 61, [0, 21, 19, 51, 25, 93, 72], ⟨78, true, (281077/1000000)⟩⟩, ⟨.polynomial 76, [21, 95, 22, 90, 96, 41, 73], ⟨568, true, (117881/1000000)⟩⟩, ⟨.polynomial 18, [29, 10, 33, 105, 108, 45, 79], ⟨257, true, (106981/500000)⟩⟩, ⟨.polynomial 64, [52, 39, 100, 6, 33, 88, 71], ⟨479, true, (118383/500000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (118383/500000)⟩, ⟨257, true, (106981/500000)⟩, ⟨568, true, (117881/1000000)⟩, ⟨78, true, (281077/1000000)⟩, ⟨47, true, (164969/1000000)⟩, ⟨56, true, (215933/1000000)⟩, ⟨26, true, (48391/200000)⟩, ⟨146, true, (98939/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (118383/500000)⟩, ⟨257, true, (106981/500000)⟩, ⟨568, true, (117881/1000000)⟩, ⟨78, true, (281077/1000000)⟩, ⟨47, true, (164969/1000000)⟩, ⟨56, true, (215933/1000000)⟩, ⟨26, true, (48391/200000)⟩, ⟨146, true, (98939/500000)⟩, ⟨378, true, (117511/500000)⟩, ⟨367, true, (91497/500000)⟩, ⟨127, true, (129981/1000000)⟩, ⟨157, true, (196311/1000000)⟩, ⟨147, true, (45371/250000)⟩, ⟨149, true, (60779/500000)⟩, ⟨17, true, (36161/250000)⟩, ⟨129, true, (26031/250000)⟩, ⟨358, true, (149817/1000000)⟩, ⟨346, true, (17117/125000)⟩, ⟨236, true, (22089/125000)⟩, ⟨123, true, (250383/1000000)⟩, ⟨478, true, (330747/1000000)⟩, ⟨15, true, (426537/1000000)⟩, ⟨14, true, (9569/20000)⟩, ⟨24, true, (203623/500000)⟩, ⟨135, true, (186323/250000)⟩, ⟨134, true, (141383/200000)⟩, ⟨249, true, (721243/1000000)⟩, ⟨124, true, (141383/200000)⟩, ⟨357, false, (555677/1000000)⟩, ⟨468, true, (65341/500000)⟩, ⟨36, true, (331827/1000000)⟩, ⟨579, true, (168957/1000000)⟩, ⟨457, true, (67601/500000)⟩, ⟨368, true, (12757/100000)⟩, ⟨467, true, (21413/200000)⟩, ⟨267, true, (165791/1000000)⟩, ⟨567, true, (72721/500000)⟩, ⟨13, true, (409771/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 28, 30, 31, 32, 33, 34, 35, 38, 41, 43, 46, 47, 50, 51, 52, 54, 55, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [13, 35, 15, 34, 26, 55, 44], ⟨679, true, (28257/250000)⟩⟩, ⟨.polynomial 77, [76, 55, 22, 34, 38, 3, 41], ⟨68, true, (38753/200000)⟩⟩, ⟨.polynomial 67, [25, 54, 24, 69, 78, 2, 46], ⟨79, true, (1874/15625)⟩⟩, ⟨.polynomial 26, [9, 77, 72], ⟨24, true, (85591/200000)⟩⟩, ⟨.polynomial 29, [77, 18, 15], ⟨15, true, (86791/200000)⟩⟩, ⟨.polynomial 78, [10, 3, 7], ⟨58, true, (527579/1000000)⟩⟩, ⟨.polynomial 30, [79, 3, 37], ⟨59, true, (381893/1000000)⟩⟩, ⟨.polynomial 68, [21, 10, 60], ⟨18, true, (518721/1000000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (518721/1000000)⟩, ⟨59, true, (381893/1000000)⟩, ⟨58, true, (527579/1000000)⟩, ⟨15, true, (86791/200000)⟩, ⟨24, true, (85591/200000)⟩, ⟨79, true, (1874/15625)⟩, ⟨68, true, (38753/200000)⟩, ⟨679, true, (28257/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [26, 76, 72], ⟨235, true, (45339/125000)⟩⟩, ⟨.polynomial 79, [53, 78, 16], ⟨126, false, (289747/500000)⟩⟩, ⟨.polynomial 32, [11, 77, 41], ⟨259, true, (475919/1000000)⟩⟩, ⟨.polynomial 33, [21, 46, 66], ⟨126, true, (97193/250000)⟩⟩, ⟨.polynomial 36, [76, 21, 48], ⟨357, true, (105359/250000)⟩⟩, ⟨.polynomial 37, [76, 22, 68], ⟨136, true, (184497/500000)⟩⟩, ⟨.polynomial 38, [77, 22, 67], ⟨138, true, (210511/500000)⟩⟩, ⟨.polynomial 39, [22, 44, 69], ⟨148, true, (10539/25000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (10539/25000)⟩, ⟨138, true, (210511/500000)⟩, ⟨136, true, (184497/500000)⟩, ⟨357, true, (105359/250000)⟩, ⟨126, true, (97193/250000)⟩, ⟨259, true, (475919/1000000)⟩, ⟨126, false, (289747/500000)⟩, ⟨235, true, (45339/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [11], ⟨13, true, (86791/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [67, 86, 91, 23, 10, 6, 74], ⟨569, true, (197199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 35, 92, 48, 91, 5, 50], ⟨567, true, (5989/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 30, 33, 92, 15, 89, 46], ⟨247, true, (387887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 31, 34, 93, 26, 88, 8], ⟨267, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 32, 35, 94, 95, 80, 28], ⟨467, true, (108383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 34, 32, 2, 93, 87, 7], ⟨378, true, (47837/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [66, 23, 90, 3, 66], ⟨479, false, (77669/200000)⟩⟩]
def state24 : List Endpoint := [⟨479, false, (77669/200000)⟩, ⟨378, true, (47837/200000)⟩, ⟨467, true, (108383/1000000)⟩, ⟨267, true, (22813/125000)⟩, ⟨247, true, (387887/1000000)⟩, ⟨567, true, (5989/40000)⟩, ⟨569, true, (197199/1000000)⟩, ⟨13, true, (86791/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [14, 79, 3, 34, 94, 84, 83], ⟨457, true, (68483/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 80, 4, 35, 14, 81, 7], ⟨579, true, (5557/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [64, 4, 35, 43, 50, 86, 37], ⟨156, true, (267937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [67, 0, 13, 91, 102, 10], ⟨36, true, (340417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [68, 1, 14, 92, 19, 47], ⟨236, true, (183307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [57, 10, 38, 93, 94, 87, 49], ⟨468, true, (13279/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [58, 11, 39, 94, 92, 86, 82], ⟨169, true, (35779/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [70, 84, 8, 94, 14, 23], ⟨17, true, (77221/500000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (77221/500000)⟩, ⟨169, true, (35779/250000)⟩, ⟨468, true, (13279/100000)⟩, ⟨236, true, (183307/1000000)⟩, ⟨36, true, (340417/1000000)⟩, ⟨156, true, (267937/1000000)⟩, ⟨579, true, (5557/31250)⟩, ⟨457, true, (68483/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨17, true, (77221/500000)⟩, ⟨169, true, (35779/250000)⟩, ⟨468, true, (13279/100000)⟩, ⟨236, true, (183307/1000000)⟩, ⟨36, true, (340417/1000000)⟩, ⟨156, true, (267937/1000000)⟩, ⟨579, true, (5557/31250)⟩, ⟨457, true, (68483/500000)⟩, ⟨479, false, (77669/200000)⟩, ⟨378, true, (47837/200000)⟩, ⟨467, true, (108383/1000000)⟩, ⟨267, true, (22813/125000)⟩, ⟨247, true, (387887/1000000)⟩, ⟨567, true, (5989/40000)⟩, ⟨13, true, (86791/200000)⟩, ⟨148, true, (10539/25000)⟩, ⟨136, true, (184497/500000)⟩, ⟨126, false, (289747/500000)⟩, ⟨58, true, (527579/1000000)⟩, ⟨24, true, (85591/200000)⟩, ⟨68, true, (38753/200000)⟩, ⟨679, true, (28257/250000)⟩, ⟨568, true, (117881/1000000)⟩, ⟨78, true, (281077/1000000)⟩, ⟨47, true, (164969/1000000)⟩, ⟨56, true, (215933/1000000)⟩, ⟨146, true, (98939/500000)⟩, ⟨149, true, (60779/500000)⟩, ⟨358, true, (149817/1000000)⟩, ⟨134, true, (141383/200000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 22, 26, 28, 30, 31, 34, 35, 36, 37, 39, 45, 48, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [31, 45, 9, 55, 32, 28], ⟨357, false, (554959/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [32, 46, 10, 56, 30, 16], ⟨147, true, (182941/1000000)⟩⟩, ⟨.polynomial 41, [12, 49], ⟨124, true, (708233/1000000)⟩⟩, ⟨.polynomial 42, [13, 24], ⟨249, true, (728261/1000000)⟩⟩, ⟨.polynomial 43, [14, 51], ⟨134, true, (708233/1000000)⟩⟩, ⟨.polynomial 44, [18, 52], ⟨135, true, (29983/40000)⟩⟩, ⟨.polynomial 45, [30, 6, 4], ⟨14, true, (31397/62500)⟩⟩, ⟨.polynomial 46, [73, 27, 9], ⟨48, true, (83911/200000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (83911/200000)⟩, ⟨14, true, (31397/62500)⟩, ⟨135, true, (29983/40000)⟩, ⟨134, true, (708233/1000000)⟩, ⟨249, true, (728261/1000000)⟩, ⟨124, true, (708233/1000000)⟩, ⟨147, true, (182941/1000000)⟩, ⟨357, false, (554959/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [8, 31, 53], ⟨18, true, (528519/1000000)⟩⟩, ⟨.polynomial 47, [12, 69, 65], ⟨235, true, (369307/1000000)⟩⟩, ⟨.polynomial 49, [65, 19, 55], ⟨138, true, (85037/200000)⟩⟩, ⟨.polynomial 50, [37, 13, 57], ⟨148, true, (105917/250000)⟩⟩, ⟨.polynomial 51, [22, 14, 55], ⟨478, true, (334173/1000000)⟩⟩, ⟨.polynomial 52, [18, 35, 59], ⟨158, true, (239409/500000)⟩⟩, ⟨.polynomial 53, [83, 8, 28, 4, 54], ⟨123, true, (53659/200000)⟩⟩, ⟨.polynomial 55, [5, 31, 0, 71, 47], ⟨236, true, (188089/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (188089/1000000)⟩, ⟨123, true, (53659/200000)⟩, ⟨158, true, (239409/500000)⟩, ⟨478, true, (334173/1000000)⟩, ⟨148, true, (105917/250000)⟩, ⟨138, true, (85037/200000)⟩, ⟨235, true, (369307/1000000)⟩, ⟨18, true, (528519/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [74, 32, 11, 72, 48], ⟨346, true, (13833/100000)⟩⟩, ⟨.polynomial 6, [75, 6, 74, 11, 51], ⟨358, true, (75647/500000)⟩⟩, ⟨.polynomial 72, [37, 70, 11, 80, 54], ⟨45, true, (57199/250000)⟩⟩, ⟨.polynomial 7, [87, 46, 83, 16, 58], ⟨129, true, (104329/1000000)⟩⟩, ⟨.polynomial 73, [34, 65, 11, 75, 51], ⟨17, true, (15603/100000)⟩⟩, ⟨.polynomial 8, [16, 69, 75, 73, 53], ⟨149, true, (121701/1000000)⟩⟩, ⟨.polynomial 9, [17, 67, 77, 10, 53], ⟨147, true, (183497/1000000)⟩⟩, ⟨.polynomial 10, [17, 68, 78, 9, 54], ⟨157, true, (9957/50000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (9957/50000)⟩, ⟨147, true, (183497/1000000)⟩, ⟨149, true, (121701/1000000)⟩, ⟨17, true, (15603/100000)⟩, ⟨129, true, (104329/1000000)⟩, ⟨45, true, (57199/250000)⟩, ⟨358, true, (75647/500000)⟩, ⟨346, true, (13833/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [36, 68, 83, 1, 32], ⟨127, true, (136833/1000000)⟩⟩, ⟨.polynomial 13, [41, 90, 72, 92, 80, 50, 63], ⟨367, true, (46437/250000)⟩⟩, ⟨.polynomial 14, [81, 44, 71, 93, 15, 91, 64], ⟨378, true, (239703/1000000)⟩⟩, ⟨.polynomial 57, [74, 85, 37, 21, 4, 83, 26], ⟨146, true, (100539/500000)⟩⟩, ⟨.polynomial 58, [47, 44, 89, 42, 94, 13, 62], ⟨26, true, (32363/125000)⟩⟩, ⟨.polynomial 59, [10, 45, 80, 43, 95, 23, 63], ⟨56, true, (112791/500000)⟩⟩, ⟨.polynomial 60, [11, 85, 37, 44, 95, 25, 62], ⟨47, true, (85503/500000)⟩⟩, ⟨.polynomial 61, [0, 20, 18, 45, 23, 86, 65], ⟨78, true, (37223/125000)⟩⟩]
def state29 : List Endpoint := [⟨78, true, (37223/125000)⟩, ⟨47, true, (85503/500000)⟩, ⟨56, true, (112791/500000)⟩, ⟨26, true, (32363/125000)⟩, ⟨146, true, (100539/500000)⟩, ⟨378, true, (239703/1000000)⟩, ⟨367, true, (46437/250000)⟩, ⟨127, true, (136833/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 76, [20, 88, 21, 83, 89, 37, 66], ⟨568, true, (120463/1000000)⟩⟩, ⟨.polynomial 18, [52, 9, 30, 98, 101, 40, 72], ⟨257, true, (110741/500000)⟩⟩, ⟨.polynomial 64, [46, 35, 93, 6, 30, 81, 51], ⟨479, true, (12247/50000)⟩⟩, ⟨.polynomial 65, [13, 46, 15, 45, 31, 82, 71], ⟨679, true, (4653/40000)⟩⟩, ⟨.polynomial 67, [55, 80, 29, 95, 104, 1, 72], ⟨79, true, (15697/125000)⟩⟩, ⟨.polynomial 26, [8, 103, 98], ⟨24, true, (55613/125000)⟩⟩, ⟨.polynomial 29, [103, 17, 14], ⟨15, true, (44817/100000)⟩⟩, ⟨.polynomial 30, [104, 2, 45], ⟨59, true, (991/2500)⟩⟩]
def state30 : List Endpoint := [⟨59, true, (991/2500)⟩, ⟨15, true, (44817/100000)⟩, ⟨24, true, (55613/125000)⟩, ⟨79, true, (15697/125000)⟩, ⟨679, true, (4653/40000)⟩, ⟨479, true, (12247/50000)⟩, ⟨257, true, (110741/500000)⟩, ⟨568, true, (120463/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨59, true, (991/2500)⟩, ⟨15, true, (44817/100000)⟩, ⟨24, true, (55613/125000)⟩, ⟨679, true, (4653/40000)⟩, ⟨479, true, (12247/50000)⟩, ⟨257, true, (110741/500000)⟩, ⟨568, true, (120463/1000000)⟩, ⟨78, true, (37223/125000)⟩, ⟨47, true, (85503/500000)⟩, ⟨56, true, (112791/500000)⟩, ⟨26, true, (32363/125000)⟩, ⟨146, true, (100539/500000)⟩, ⟨378, true, (239703/1000000)⟩, ⟨367, true, (46437/250000)⟩, ⟨127, true, (136833/1000000)⟩, ⟨157, true, (9957/50000)⟩, ⟨147, true, (183497/1000000)⟩, ⟨17, true, (15603/100000)⟩, ⟨358, true, (75647/500000)⟩, ⟨346, true, (13833/100000)⟩, ⟨236, true, (188089/1000000)⟩, ⟨123, true, (53659/200000)⟩, ⟨478, true, (334173/1000000)⟩, ⟨135, true, (29983/40000)⟩, ⟨124, true, (708233/1000000)⟩, ⟨357, false, (554959/1000000)⟩, ⟨468, true, (13279/100000)⟩, ⟨36, true, (340417/1000000)⟩, ⟨156, true, (267937/1000000)⟩, ⟨579, true, (5557/31250)⟩, ⟨457, true, (68483/500000)⟩, ⟨267, true, (22813/125000)⟩, ⟨567, true, (5989/40000)⟩, ⟨136, true, (184497/500000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 27, 34, 37, 39, 42, 44, 45, 46, 47, 51, 53, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 68, [17, 7, 49], ⟨18, true, (273407/500000)⟩⟩, ⟨.polynomial 31, [21, 65, 61], ⟨235, true, (374089/1000000)⟩⟩, ⟨.polynomial 79, [42, 67, 13], ⟨126, false, (288147/500000)⟩⟩, ⟨.polynomial 32, [8, 66, 32], ⟨259, true, (246153/500000)⟩⟩, ⟨.polynomial 33, [18, 35, 55], ⟨126, true, (412337/1000000)⟩⟩, ⟨.polynomial 80, [24, 38, 16], ⟨134, true, (354201/500000)⟩⟩, ⟨.polynomial 36, [66, 19, 38], ⟨357, true, (428473/1000000)⟩⟩, ⟨.polynomial 37, [66, 20, 58], ⟨136, true, (92937/250000)⟩⟩]
def state31 : List Endpoint := [⟨136, true, (92937/250000)⟩, ⟨357, true, (428473/1000000)⟩, ⟨134, true, (354201/500000)⟩, ⟨126, true, (412337/1000000)⟩, ⟨259, true, (246153/500000)⟩, ⟨126, false, (288147/500000)⟩, ⟨235, true, (374089/1000000)⟩, ⟨18, true, (273407/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [67, 20, 57], ⟨138, true, (425703/1000000)⟩⟩, ⟨.polynomial 39, [20, 35, 59], ⟨148, true, (106717/250000)⟩⟩, ⟨.polynomial 69, [38, 16, 60], ⟨158, true, (2407/5000)⟩⟩, ⟨.polynomial 40, [12], ⟨13, true, (44817/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [58, 77, 82, 22, 12, 8, 65], ⟨569, true, (201991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 32, 83, 40, 82, 6, 43], ⟨567, true, (30357/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 29, 31, 83, 16, 80, 38], ⟨247, true, (394069/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 30, 32, 84, 25, 79, 10], ⟨267, true, (191949/1000000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (191949/1000000)⟩, ⟨247, true, (394069/1000000)⟩, ⟨567, true, (30357/200000)⟩, ⟨569, true, (201991/1000000)⟩, ⟨13, true, (44817/100000)⟩, ⟨158, true, (2407/5000)⟩, ⟨148, true, (106717/250000)⟩, ⟨138, true, (425703/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 31, 33, 85, 86, 71, 27], ⟨467, true, (108853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 33, 31, 2, 84, 78, 8], ⟨378, true, (121817/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [57, 22, 81, 3, 57], ⟨479, false, (382163/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 70, 3, 33, 85, 75, 74], ⟨457, true, (17243/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 71, 4, 34, 16, 72, 7], ⟨579, true, (45829/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [55, 4, 34, 40, 44, 77, 36], ⟨156, true, (54019/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 0, 14, 82, 93, 10], ⟨36, true, (344149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [59, 1, 15, 83, 21, 44], ⟨236, true, (3827/20000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (3827/20000)⟩, ⟨36, true, (344149/1000000)⟩, ⟨156, true, (54019/200000)⟩, ⟨579, true, (45829/250000)⟩, ⟨457, true, (17243/125000)⟩, ⟨479, false, (382163/1000000)⟩, ⟨378, true, (121817/500000)⟩, ⟨467, true, (108853/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [60, 2, 16, 84, 86, 18], ⟨346, true, (138807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [50, 11, 38, 85, 86, 79, 47], ⟨468, true, (26683/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [51, 12, 39, 86, 84, 78, 74], ⟨169, true, (2248/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,1, true⟩, [62, 76, 9, 86, 15, 26], ⟨17, true, (161301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [63, 77, 10, 87, 64, 46], ⟨357, false, (3467/6250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [64, 78, 11, 88, 23, 19], ⟨147, true, (184043/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [65, 79, 12, 89, 53, 19], ⟨157, true, (99779/500000)⟩⟩, ⟨.polynomial 42, [14, 34], ⟨249, true, (183007/250000)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (183007/250000)⟩, ⟨157, true, (99779/500000)⟩, ⟨147, true, (184043/1000000)⟩, ⟨357, false, (3467/6250)⟩, ⟨17, true, (161301/1000000)⟩, ⟨169, true, (2248/15625)⟩, ⟨468, true, (26683/200000)⟩, ⟨346, true, (138807/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨249, true, (183007/250000)⟩, ⟨157, true, (99779/500000)⟩, ⟨147, true, (184043/1000000)⟩, ⟨357, false, (3467/6250)⟩, ⟨17, true, (161301/1000000)⟩, ⟨169, true, (2248/15625)⟩, ⟨468, true, (26683/200000)⟩, ⟨346, true, (138807/1000000)⟩, ⟨236, true, (3827/20000)⟩, ⟨36, true, (344149/1000000)⟩, ⟨156, true, (54019/200000)⟩, ⟨579, true, (45829/250000)⟩, ⟨457, true, (17243/125000)⟩, ⟨479, false, (382163/1000000)⟩, ⟨378, true, (121817/500000)⟩, ⟨467, true, (108853/1000000)⟩, ⟨267, true, (191949/1000000)⟩, ⟨247, true, (394069/1000000)⟩, ⟨567, true, (30357/200000)⟩, ⟨13, true, (44817/100000)⟩, ⟨136, true, (92937/250000)⟩, ⟨126, false, (288147/500000)⟩, ⟨24, true, (55613/125000)⟩, ⟨568, true, (120463/1000000)⟩, ⟨78, true, (37223/125000)⟩, ⟨47, true, (85503/500000)⟩, ⟨56, true, (112791/500000)⟩, ⟨146, true, (100539/500000)⟩, ⟨127, true, (136833/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 29, 34, 38, 39, 40, 41, 43, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [18, 46], ⟨135, true, (150327/200000)⟩⟩, ⟨.polynomial 45, [26, 5, 3], ⟨14, true, (10327/20000)⟩⟩, ⟨.polynomial 70, [66, 6, 3], ⟨15, true, (453859/1000000)⟩⟩, ⟨.polynomial 71, [7, 27, 47], ⟨18, true, (110417/200000)⟩⟩, ⟨.polynomial 47, [12, 63, 59], ⟨235, true, (7547/20000)⟩⟩, ⟨.polynomial 81, [22, 33, 7], ⟨124, true, (142989/200000)⟩⟩, ⟨.polynomial 82, [13, 26, 33], ⟨134, true, (711633/1000000)⟩⟩, ⟨.polynomial 49, [61, 21, 51], ⟨138, true, (214817/500000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (214817/500000)⟩, ⟨134, true, (711633/1000000)⟩, ⟨124, true, (142989/200000)⟩, ⟨235, true, (7547/20000)⟩, ⟨18, true, (110417/200000)⟩, ⟨15, true, (453859/1000000)⟩, ⟨14, true, (10327/20000)⟩, ⟨135, true, (150327/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 50, [35, 14, 53], ⟨148, true, (427493/1000000)⟩⟩, ⟨.polynomial 51, [24, 15, 51], ⟨478, true, (83817/250000)⟩⟩, ⟨.polynomial 52, [20, 33, 55], ⟨158, true, (241779/500000)⟩⟩, ⟨.polynomial 53, [79, 10, 30, 6, 50], ⟨123, true, (4357/15625)⟩⟩, ⟨.polynomial 55, [7, 32, 0, 67, 43], ⟨236, true, (193909/1000000)⟩⟩, ⟨.polynomial 5, [70, 33, 6, 68, 44], ⟨346, true, (69579/500000)⟩⟩, ⟨.polynomial 6, [71, 6, 70, 13, 47], ⟨358, true, (152253/1000000)⟩⟩, ⟨.polynomial 72, [37, 66, 13, 76, 50], ⟨45, true, (235967/1000000)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (235967/1000000)⟩, ⟨358, true, (152253/1000000)⟩, ⟨346, true, (69579/500000)⟩, ⟨236, true, (193909/1000000)⟩, ⟨123, true, (4357/15625)⟩, ⟨158, true, (241779/500000)⟩, ⟨478, true, (83817/250000)⟩, ⟨148, true, (427493/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 73, [35, 60, 12, 70, 46], ⟨17, true, (32431/200000)⟩⟩, ⟨.polynomial 9, [10, 61, 71, 8, 47], ⟨147, true, (46167/250000)⟩⟩, ⟨.polynomial 10, [17, 62, 72, 7, 48], ⟨157, true, (100121/500000)⟩⟩, ⟨.polynomial 74, [36, 62, 77, 1, 32], ⟨127, true, (35209/250000)⟩⟩, ⟨.polynomial 13, [40, 84, 66, 86, 74, 46, 57], ⟨367, true, (187567/1000000)⟩⟩, ⟨.polynomial 58, [43, 41, 81, 40, 86, 9, 54], ⟨26, true, (270251/1000000)⟩⟩, ⟨.polynomial 59, [6, 42, 72, 41, 87, 21, 55], ⟨56, true, (231161/1000000)⟩⟩, ⟨.polynomial 60, [7, 77, 35, 42, 87, 16, 54], ⟨47, true, (21867/125000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (21867/125000)⟩, ⟨56, true, (231161/1000000)⟩, ⟨26, true, (270251/1000000)⟩, ⟨367, true, (187567/1000000)⟩, ⟨127, true, (35209/250000)⟩, ⟨157, true, (100121/500000)⟩, ⟨147, true, (46167/250000)⟩, ⟨17, true, (32431/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 83, [1, 78, 42, 43, 88, 44, 55], ⟨67, true, (5791/40000)⟩⟩, ⟨.polynomial 84, [24, 90, 22, 11, 44, 75, 64], ⟨146, true, (101929/500000)⟩⟩, ⟨.polynomial 76, [17, 81, 18, 76, 82, 36, 59], ⟨568, true, (121589/1000000)⟩⟩, ⟨.polynomial 18, [49, 8, 21, 91, 94, 39, 65], ⟨257, true, (9107/40000)⟩⟩, ⟨.polynomial 64, [45, 33, 86, 2, 28, 74, 49], ⟨479, true, (3897/15625)⟩⟩, ⟨.polynomial 67, [51, 72, 27, 87, 96, 0, 64], ⟨79, true, (1617/12500)⟩⟩, ⟨.polynomial 26, [8, 95, 90], ⟨24, true, (456251/1000000)⟩⟩, ⟨.polynomial 29, [95, 14, 12], ⟨15, true, (455397/1000000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (455397/1000000)⟩, ⟨24, true, (456251/1000000)⟩, ⟨79, true, (1617/12500)⟩, ⟨479, true, (3897/15625)⟩, ⟨257, true, (9107/40000)⟩, ⟨568, true, (121589/1000000)⟩, ⟨146, true, (101929/500000)⟩, ⟨67, true, (5791/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [96, 2, 43], ⟨59, true, (101419/250000)⟩⟩, ⟨.polynomial 85, [16, 8, 79], ⟨16, true, (39993/100000)⟩⟩, ⟨.polynomial 31, [21, 93, 89], ⟨235, true, (379909/1000000)⟩⟩, ⟨.polynomial 79, [70, 95, 9], ⟨126, false, (286757/500000)⟩⟩, ⟨.polynomial 86, [53, 16, 18], ⟨124, true, (719573/1000000)⟩⟩, ⟨.polynomial 32, [9, 95, 48], ⟨259, true, (503991/1000000)⟩⟩, ⟨.polynomial 33, [18, 54, 84], ⟨126, true, (85157/200000)⟩⟩, ⟨.polynomial 80, [25, 59, 13], ⟨134, true, (178691/250000)⟩⟩]
def state39 : List Endpoint := [⟨134, true, (178691/250000)⟩, ⟨126, true, (85157/200000)⟩, ⟨259, true, (503991/1000000)⟩, ⟨124, true, (719573/1000000)⟩, ⟨126, false, (286757/500000)⟩, ⟨235, true, (379909/1000000)⟩, ⟨16, true, (39993/100000)⟩, ⟨59, true, (101419/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨134, true, (178691/250000)⟩, ⟨126, true, (85157/200000)⟩, ⟨259, true, (503991/1000000)⟩, ⟨124, true, (719573/1000000)⟩, ⟨126, false, (286757/500000)⟩, ⟨235, true, (379909/1000000)⟩, ⟨16, true, (39993/100000)⟩, ⟨59, true, (101419/250000)⟩, ⟨15, true, (455397/1000000)⟩, ⟨24, true, (456251/1000000)⟩, ⟨479, true, (3897/15625)⟩, ⟨568, true, (121589/1000000)⟩, ⟨146, true, (101929/500000)⟩, ⟨67, true, (5791/40000)⟩, ⟨47, true, (21867/125000)⟩, ⟨56, true, (231161/1000000)⟩, ⟨26, true, (270251/1000000)⟩, ⟨367, true, (187567/1000000)⟩, ⟨127, true, (35209/250000)⟩, ⟨157, true, (100121/500000)⟩, ⟨147, true, (46167/250000)⟩, ⟨17, true, (32431/200000)⟩, ⟨358, true, (152253/1000000)⟩, ⟨346, true, (69579/500000)⟩, ⟨123, true, (4357/15625)⟩, ⟨478, true, (83817/250000)⟩, ⟨138, true, (214817/500000)⟩, ⟨135, true, (150327/200000)⟩, ⟨357, false, (3467/6250)⟩, ⟨468, true, (26683/200000)⟩, ⟨36, true, (344149/1000000)⟩, ⟨156, true, (54019/200000)⟩, ⟨457, true, (17243/125000)⟩, ⟨567, true, (30357/200000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨348, false, (206507181699/1000000000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 32, 39, 43, 46, 49, 50, 52, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 87, [38, 37, 26], ⟨148, false, (159763/250000)⟩⟩, ⟨.polynomial 36, [61, 18, 34], ⟨357, true, (13511/31250)⟩⟩, ⟨.polynomial 37, [61, 19, 53], ⟨136, true, (373567/1000000)⟩⟩, ⟨.polynomial 39, [15, 32, 53], ⟨148, true, (430273/1000000)⟩⟩, ⟨.polynomial 69, [35, 15, 54], ⟨158, true, (121171/250000)⟩⟩, ⟨.polynomial 40, [13], ⟨13, true, (455397/1000000)⟩⟩, ⟨.polynomial 88, [33], ⟨345, false, (49673/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 72, 77, 23, 1, 31, 45], ⟨136, false, (120211/250000)⟩⟩]
def state40 : List Endpoint := [⟨136, false, (120211/250000)⟩, ⟨345, false, (49673/200000)⟩, ⟨13, true, (455397/1000000)⟩, ⟨158, true, (121171/250000)⟩, ⟨148, true, (430273/1000000)⟩, ⟨136, true, (373567/1000000)⟩, ⟨357, true, (13511/31250)⟩, ⟨148, false, (159763/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [54, 73, 78, 24, 15, 10, 61], ⟨569, true, (102621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 32, 79, 39, 78, 7, 41], ⟨567, true, (152881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 29, 31, 79, 19, 76, 13], ⟨247, true, (99901/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 30, 32, 80, 27, 75, 12], ⟨267, true, (197793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 31, 33, 81, 82, 67, 24], ⟨467, true, (5463/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 33, 31, 2, 80, 74, 39], ⟨378, true, (49511/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [18, 65, 2, 32, 80, 70, 69], ⟨457, true, (138619/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 66, 3, 33, 17, 67, 6], ⟨579, true, (23401/125000)⟩⟩]
def state41 : List Endpoint := [⟨579, true, (23401/125000)⟩, ⟨457, true, (138619/1000000)⟩, ⟨378, true, (49511/200000)⟩, ⟨467, true, (5463/50000)⟩, ⟨267, true, (197793/1000000)⟩, ⟨247, true, (99901/250000)⟩, ⟨567, true, (152881/1000000)⟩, ⟨569, true, (102621/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [50, 3, 33, 39, 43, 72, 35], ⟨156, true, (27129/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [53, 0, 14, 77, 88, 11], ⟨36, true, (346379/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [54, 1, 15, 78, 23, 42], ⟨236, true, (7833/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [55, 2, 16, 79, 81, 19], ⟨346, true, (699/5000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [48, 10, 37, 80, 81, 74, 45], ⟨468, true, (8351/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [49, 11, 38, 81, 79, 73, 69], ⟨169, true, (144261/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 73, 39, 81, 16, 28], ⟨17, true, (41357/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [58, 72, 9, 82, 59, 45], ⟨357, false, (138641/250000)⟩⟩]
def state42 : List Endpoint := [⟨357, false, (138641/250000)⟩, ⟨17, true, (41357/250000)⟩, ⟨169, true, (144261/1000000)⟩, ⟨468, true, (8351/62500)⟩, ⟨346, true, (699/5000)⟩, ⟨236, true, (7833/40000)⟩, ⟨36, true, (346379/1000000)⟩, ⟨156, true, (27129/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [59, 73, 10, 83, 24, 20], ⟨147, true, (92813/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [60, 74, 11, 84, 52, 20], ⟨157, true, (25053/125000)⟩⟩, ⟨.polynomial 44, [16, 77], ⟨135, true, (752731/1000000)⟩⟩, ⟨.polynomial 45, [41, 4, 2], ⟨14, true, (52599/100000)⟩⟩, ⟨.polynomial 70, [97, 5, 2], ⟨15, true, (114713/250000)⟩⟩, ⟨.polynomial 89, [6, 42, 80], ⟨16, true, (403203/1000000)⟩⟩, ⟨.polynomial 47, [11, 94, 90], ⟨235, true, (15273/40000)⟩⟩, ⟨.polynomial 81, [20, 49, 6], ⟨124, true, (363033/500000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (363033/500000)⟩, ⟨235, true, (15273/40000)⟩, ⟨16, true, (403203/1000000)⟩, ⟨15, true, (114713/250000)⟩, ⟨14, true, (52599/100000)⟩, ⟨135, true, (752731/1000000)⟩, ⟨157, true, (25053/125000)⟩, ⟨147, true, (92813/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨124, true, (363033/500000)⟩, ⟨235, true, (15273/40000)⟩, ⟨16, true, (403203/1000000)⟩, ⟨15, true, (114713/250000)⟩, ⟨14, true, (52599/100000)⟩, ⟨135, true, (752731/1000000)⟩, ⟨357, false, (138641/250000)⟩, ⟨169, true, (144261/1000000)⟩, ⟨468, true, (8351/62500)⟩, ⟨346, true, (699/5000)⟩, ⟨36, true, (346379/1000000)⟩, ⟨156, true, (27129/100000)⟩, ⟨579, true, (23401/125000)⟩, ⟨457, true, (138619/1000000)⟩, ⟨378, true, (49511/200000)⟩, ⟨467, true, (5463/50000)⟩, ⟨267, true, (197793/1000000)⟩, ⟨567, true, (152881/1000000)⟩, ⟨136, false, (120211/250000)⟩, ⟨345, false, (49673/200000)⟩, ⟨13, true, (455397/1000000)⟩, ⟨136, true, (373567/1000000)⟩, ⟨148, false, (159763/250000)⟩, ⟨126, false, (286757/500000)⟩, ⟨24, true, (456251/1000000)⟩, ⟨479, true, (3897/15625)⟩, ⟨568, true, (121589/1000000)⟩, ⟨146, true, (101929/500000)⟩, ⟨56, true, (231161/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 29, 31, 36, 41, 42, 43, 44, 47, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 90, [59, 16, 15], ⟨247, true, (400053/1000000)⟩⟩, ⟨.polynomial 91, [0, 58, 26], ⟨249, true, (742461/1000000)⟩⟩, ⟨.polynomial 91, [35, 1, 59], ⟨479, false, (376179/1000000)⟩⟩, ⟨.polynomial 82, [12, 24, 30], ⟨134, true, (28689/40000)⟩⟩, ⟨.polynomial 49, [57, 18, 47], ⟨138, true, (86711/200000)⟩⟩, ⟨.polynomial 50, [32, 13, 49], ⟨148, true, (215237/500000)⟩⟩, ⟨.polynomial 51, [21, 14, 47], ⟨478, true, (83969/250000)⟩⟩, ⟨.polynomial 52, [18, 33, 51], ⟨158, true, (485879/1000000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (485879/1000000)⟩, ⟨478, true, (83969/250000)⟩, ⟨148, true, (215237/500000)⟩, ⟨138, true, (86711/200000)⟩, ⟨134, true, (28689/40000)⟩, ⟨479, false, (376179/1000000)⟩, ⟨249, true, (742461/1000000)⟩, ⟨247, true, (400053/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [75, 13, 28, 9, 46], ⟨123, true, (142263/500000)⟩⟩, ⟨.polynomial 55, [10, 30, 0, 63, 40], ⟨236, true, (49319/250000)⟩⟩, ⟨.polynomial 5, [66, 31, 6, 64, 41], ⟨346, true, (35017/250000)⟩⟩, ⟨.polynomial 6, [67, 6, 66, 16, 43], ⟨358, true, (153021/1000000)⟩⟩, ⟨.polynomial 72, [36, 62, 16, 72, 46], ⟨45, true, (240853/1000000)⟩⟩, ⟨.polynomial 92, [32, 35, 68, 63, 9], ⟨458, false, (6357/31250)⟩⟩, ⟨.polynomial 93, [34, 59, 16, 67, 32], ⟨17, true, (166061/1000000)⟩⟩, ⟨.polynomial 9, [11, 58, 68, 9, 45], ⟨147, true, (93029/500000)⟩⟩]
def state45 : List Endpoint := [⟨147, true, (93029/500000)⟩, ⟨17, true, (166061/1000000)⟩, ⟨458, false, (6357/31250)⟩, ⟨45, true, (240853/1000000)⟩, ⟨358, true, (153021/1000000)⟩, ⟨346, true, (35017/250000)⟩, ⟨236, true, (49319/250000)⟩, ⟨123, true, (142263/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 10, [21, 59, 69, 8, 46], ⟨157, true, (50199/250000)⟩⟩, ⟨.polynomial 74, [16, 59, 74, 1, 14], ⟨127, true, (144899/1000000)⟩⟩, ⟨.polynomial 13, [39, 81, 63, 83, 71, 46, 54], ⟨367, true, (47163/250000)⟩⟩, ⟨.polynomial 58, [43, 40, 78, 39, 83, 10, 51], ⟨26, true, (138749/500000)⟩⟩, ⟨.polynomial 59, [7, 41, 69, 40, 84, 25, 52], ⟨56, true, (234673/1000000)⟩⟩, ⟨.polynomial 60, [8, 74, 34, 41, 84, 17, 52], ⟨47, true, (35519/200000)⟩⟩, ⟨.polynomial 83, [1, 75, 39, 42, 85, 43, 53], ⟨67, true, (29443/200000)⟩⟩, ⟨.polynomial 84, [28, 87, 26, 12, 43, 72, 61], ⟨146, true, (206059/1000000)⟩⟩]
def state46 : List Endpoint := [⟨146, true, (206059/1000000)⟩, ⟨67, true, (29443/200000)⟩, ⟨47, true, (35519/200000)⟩, ⟨56, true, (234673/1000000)⟩, ⟨26, true, (138749/500000)⟩, ⟨367, true, (47163/250000)⟩, ⟨127, true, (144899/1000000)⟩, ⟨157, true, (50199/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 76, [18, 78, 19, 73, 79, 35, 56], ⟨568, true, (61231/500000)⟩⟩, ⟨.polynomial 18, [49, 8, 25, 88, 91, 38, 62], ⟨257, true, (58143/250000)⟩⟩, ⟨.polynomial 64, [25, 33, 83, 2, 24, 71, 49], ⟨479, true, (254439/1000000)⟩⟩, ⟨.polynomial 67, [51, 69, 31, 84, 93, 0, 61], ⟨79, true, (6607/50000)⟩⟩, ⟨.polynomial 94, [52, 32, 62], ⟨12, true, (111869/1000000)⟩⟩, ⟨.polynomial 26, [9, 93, 88], ⟨24, true, (231749/500000)⟩⟩, ⟨.polynomial 29, [93, 15, 13], ⟨15, true, (459857/1000000)⟩⟩, ⟨.polynomial 30, [94, 3, 43], ⟨59, true, (103087/250000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (103087/250000)⟩, ⟨15, true, (459857/1000000)⟩, ⟨24, true, (231749/500000)⟩, ⟨12, true, (111869/1000000)⟩, ⟨79, true, (6607/50000)⟩, ⟨479, true, (254439/1000000)⟩, ⟨257, true, (58143/250000)⟩, ⟨568, true, (61231/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 85, [17, 9, 77], ⟨16, true, (101569/250000)⟩⟩, ⟨.polynomial 31, [23, 91, 87], ⟨235, true, (95819/250000)⟩⟩, ⟨.polynomial 79, [68, 93, 10], ⟨126, false, (571313/1000000)⟩⟩, ⟨.polynomial 86, [34, 17, 19], ⟨124, true, (73101/100000)⟩⟩, ⟨.polynomial 32, [10, 93, 48], ⟨259, true, (25639/50000)⟩⟩, ⟨.polynomial 33, [19, 53, 82], ⟨126, true, (108923/250000)⟩⟩, ⟨.polynomial 80, [27, 59, 14], ⟨134, true, (359847/500000)⟩⟩, ⟨.polynomial 36, [93, 20, 56], ⟨357, true, (434533/1000000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (434533/1000000)⟩, ⟨134, true, (359847/500000)⟩, ⟨126, true, (108923/250000)⟩, ⟨259, true, (25639/50000)⟩, ⟨124, true, (73101/100000)⟩, ⟨126, false, (571313/1000000)⟩, ⟨235, true, (95819/250000)⟩, ⟨16, true, (101569/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨357, true, (434533/1000000)⟩, ⟨134, true, (359847/500000)⟩, ⟨126, true, (108923/250000)⟩, ⟨259, true, (25639/50000)⟩, ⟨124, true, (73101/100000)⟩, ⟨126, false, (571313/1000000)⟩, ⟨235, true, (95819/250000)⟩, ⟨16, true, (101569/250000)⟩, ⟨59, true, (103087/250000)⟩, ⟨15, true, (459857/1000000)⟩, ⟨24, true, (231749/500000)⟩, ⟨12, true, (111869/1000000)⟩, ⟨479, true, (254439/1000000)⟩, ⟨568, true, (61231/500000)⟩, ⟨146, true, (206059/1000000)⟩, ⟨67, true, (29443/200000)⟩, ⟨47, true, (35519/200000)⟩, ⟨56, true, (234673/1000000)⟩, ⟨26, true, (138749/500000)⟩, ⟨367, true, (47163/250000)⟩, ⟨127, true, (144899/1000000)⟩, ⟨157, true, (50199/250000)⟩, ⟨147, true, (93029/500000)⟩, ⟨17, true, (166061/1000000)⟩, ⟨458, false, (6357/31250)⟩, ⟨358, true, (153021/1000000)⟩, ⟨346, true, (35017/250000)⟩, ⟨123, true, (142263/500000)⟩, ⟨478, true, (83969/250000)⟩, ⟨138, true, (86711/200000)⟩, ⟨135, true, (752731/1000000)⟩, ⟨357, false, (138641/250000)⟩, ⟨468, true, (8351/62500)⟩, ⟨36, true, (346379/1000000)⟩, ⟨457, true, (138619/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 35, 45, 46, 48, 50, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [59, 19, 51], ⟨136, true, (93663/250000)⟩⟩, ⟨.polynomial 39, [15, 33, 51], ⟨148, true, (17307/40000)⟩⟩, ⟨.polynomial 95, [26], ⟨348, false, (6357/31250)⟩⟩, ⟨.polynomial 40, [12], ⟨13, true, (459857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [50, 69, 74, 22, 0, 31, 42], ⟨136, false, (59909/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [51, 70, 75, 23, 13, 8, 58], ⟨569, true, (5191/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 32, 76, 39, 75, 6, 40], ⟨567, true, (30713/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 28, 30, 76, 17, 73, 11], ⟨247, true, (100933/250000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (100933/250000)⟩, ⟨567, true, (30713/200000)⟩, ⟨569, true, (5191/25000)⟩, ⟨136, false, (59909/125000)⟩, ⟨13, true, (459857/1000000)⟩, ⟨348, false, (6357/31250)⟩, ⟨148, true, (17307/40000)⟩, ⟨136, true, (93663/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 29, 31, 77, 26, 72, 10], ⟨267, true, (201697/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 30, 32, 78, 79, 64, 23], ⟨467, true, (109583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 32, 30, 2, 77, 71, 39], ⟨378, true, (25097/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 62, 2, 31, 77, 67, 66], ⟨457, true, (139101/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 63, 3, 32, 15, 64, 6], ⟨579, true, (23801/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [48, 3, 32, 39, 43, 69, 34], ⟨156, true, (34011/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 0, 13, 74, 85, 10], ⟨36, true, (173863/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 1, 14, 75, 21, 42], ⟨236, true, (99197/500000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (99197/500000)⟩, ⟨36, true, (173863/500000)⟩, ⟨156, true, (34011/125000)⟩, ⟨579, true, (23801/125000)⟩, ⟨457, true, (139101/1000000)⟩, ⟨378, true, (25097/100000)⟩, ⟨467, true, (109583/1000000)⟩, ⟨267, true, (201697/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [53, 2, 15, 76, 78, 17], ⟨346, true, (35129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [48, 10, 36, 77, 78, 71, 45], ⟨468, true, (13373/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [49, 11, 37, 78, 76, 70, 66], ⟨169, true, (28901/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 70, 38, 78, 15, 26], ⟨17, true, (42017/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [56, 69, 9, 79, 57, 45], ⟨357, false, (13861/25000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [57, 70, 10, 80, 22, 19], ⟨147, true, (37363/200000)⟩⟩, ⟨.polynomial 44, [15, 73], ⟨135, true, (150683/200000)⟩⟩, ⟨.polynomial 45, [39, 3, 1], ⟨14, true, (266239/500000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (266239/500000)⟩, ⟨135, true, (150683/200000)⟩, ⟨147, true, (37363/200000)⟩, ⟨357, false, (13861/25000)⟩, ⟨17, true, (42017/250000)⟩, ⟨169, true, (28901/200000)⟩, ⟨468, true, (13373/100000)⟩, ⟨346, true, (35129/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 89, [4, 39, 75], ⟨16, true, (408283/1000000)⟩⟩, ⟨.polynomial 47, [9, 89, 85], ⟨235, true, (192197/500000)⟩⟩, ⟨.polynomial 81, [18, 46, 4], ⟨124, true, (367723/500000)⟩⟩, ⟨.polynomial 90, [92, 18, 17], ⟨247, true, (10107/25000)⟩⟩, ⟨.polynomial 91, [0, 91, 40], ⟨249, true, (751719/1000000)⟩⟩, ⟨.polynomial 91, [68, 1, 92], ⟨479, false, (23247/62500)⟩⟩, ⟨.polynomial 96, [50, 21, 81], ⟨126, true, (109899/250000)⟩⟩, ⟨.polynomial 82, [14, 30, 45], ⟨134, true, (721227/1000000)⟩⟩]
def state52 : List Endpoint := [⟨134, true, (721227/1000000)⟩, ⟨126, true, (109899/250000)⟩, ⟨479, false, (23247/62500)⟩, ⟨249, true, (751719/1000000)⟩, ⟨247, true, (10107/25000)⟩, ⟨124, true, (367723/500000)⟩, ⟨235, true, (192197/500000)⟩, ⟨16, true, (408283/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨134, true, (721227/1000000)⟩, ⟨126, true, (109899/250000)⟩, ⟨479, false, (23247/62500)⟩, ⟨249, true, (751719/1000000)⟩, ⟨247, true, (10107/25000)⟩, ⟨124, true, (367723/500000)⟩, ⟨235, true, (192197/500000)⟩, ⟨16, true, (408283/1000000)⟩, ⟨14, true, (266239/500000)⟩, ⟨135, true, (150683/200000)⟩, ⟨357, false, (13861/25000)⟩, ⟨169, true, (28901/200000)⟩, ⟨468, true, (13373/100000)⟩, ⟨36, true, (173863/500000)⟩, ⟨156, true, (34011/125000)⟩, ⟨579, true, (23801/125000)⟩, ⟨457, true, (139101/1000000)⟩, ⟨378, true, (25097/100000)⟩, ⟨467, true, (109583/1000000)⟩, ⟨267, true, (201697/1000000)⟩, ⟨567, true, (30713/200000)⟩, ⟨136, false, (59909/125000)⟩, ⟨13, true, (459857/1000000)⟩, ⟨348, false, (6357/31250)⟩, ⟨136, true, (93663/250000)⟩, ⟨126, false, (571313/1000000)⟩, ⟨24, true, (231749/500000)⟩, ⟨12, true, (111869/1000000)⟩, ⟨568, true, (61231/500000)⟩, ⟨146, true, (206059/1000000)⟩, ⟨56, true, (234673/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 37, 42, 43, 45, 46, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [55, 17, 45], ⟨138, true, (43697/100000)⟩⟩, ⟨.polynomial 50, [30, 13, 47], ⟨148, true, (432789/1000000)⟩⟩, ⟨.polynomial 51, [20, 14, 45], ⟨478, true, (336313/1000000)⟩⟩, ⟨.polynomial 52, [17, 31, 49], ⟨158, true, (9751/20000)⟩⟩, ⟨.polynomial 53, [72, 13, 26, 10, 44], ⟨123, true, (143983/500000)⟩⟩, ⟨.polynomial 55, [11, 29, 0, 61, 38], ⟨236, true, (39851/200000)⟩⟩, ⟨.polynomial 5, [64, 30, 6, 62, 39], ⟨346, true, (140683/1000000)⟩⟩, ⟨.polynomial 6, [65, 6, 64, 16, 41], ⟨358, true, (7683/50000)⟩⟩]
def state53 : List Endpoint := [⟨358, true, (7683/50000)⟩, ⟨346, true, (140683/1000000)⟩, ⟨236, true, (39851/200000)⟩, ⟨123, true, (143983/500000)⟩, ⟨158, true, (9751/20000)⟩, ⟨478, true, (336313/1000000)⟩, ⟨148, true, (432789/1000000)⟩, ⟨138, true, (43697/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 72, [34, 60, 16, 70, 44], ⟨45, true, (244081/1000000)⟩⟩, ⟨.polynomial 93, [31, 56, 16, 64, 30], ⟨17, true, (168457/1000000)⟩⟩, ⟨.polynomial 9, [10, 55, 65, 8, 42], ⟨147, true, (93541/500000)⟩⟩, ⟨.polynomial 10, [20, 56, 66, 7, 43], ⟨157, true, (100589/500000)⟩⟩, ⟨.polynomial 74, [16, 56, 71, 1, 14], ⟨127, true, (147859/1000000)⟩⟩, ⟨.polynomial 13, [37, 78, 60, 80, 68, 43, 51], ⟨367, true, (94663/500000)⟩⟩, ⟨.polynomial 16, [22, 70, 21, 72, 80, 23, 54], ⟨146, true, (3243/15625)⟩⟩, ⟨.polynomial 58, [41, 39, 76, 37, 81, 10, 49], ⟨26, true, (282073/1000000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (282073/1000000)⟩, ⟨146, true, (3243/15625)⟩, ⟨367, true, (94663/500000)⟩, ⟨127, true, (147859/1000000)⟩, ⟨157, true, (100589/500000)⟩, ⟨147, true, (93541/500000)⟩, ⟨17, true, (168457/1000000)⟩, ⟨45, true, (244081/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 59, [7, 40, 67, 38, 82, 25, 50], ⟨56, true, (118467/500000)⟩⟩, ⟨.polynomial 60, [8, 72, 33, 39, 82, 17, 50], ⟨47, true, (179359/1000000)⟩⟩, ⟨.polynomial 83, [1, 73, 38, 40, 83, 42, 51], ⟨67, true, (148741/1000000)⟩⟩, ⟨.polynomial 76, [17, 75, 18, 70, 76, 33, 53], ⟨568, true, (61583/500000)⟩⟩, ⟨.polynomial 18, [46, 8, 25, 85, 47, 36, 59], ⟨257, true, (239567/1000000)⟩⟩, ⟨.polynomial 64, [25, 32, 80, 6, 24, 68, 46], ⟨479, true, (258409/1000000)⟩⟩, ⟨.polynomial 67, [48, 66, 30, 81, 49, 0, 58], ⟨79, true, (69817/500000)⟩⟩, ⟨.polynomial 94, [49, 31, 59], ⟨12, true, (31401/250000)⟩⟩]
def state55 : List Endpoint := [⟨12, true, (31401/250000)⟩, ⟨79, true, (69817/500000)⟩, ⟨479, true, (258409/1000000)⟩, ⟨257, true, (239567/1000000)⟩, ⟨568, true, (61583/500000)⟩, ⟨67, true, (148741/1000000)⟩, ⟨47, true, (179359/1000000)⟩, ⟨56, true, (118467/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 26, [8, 90, 85], ⟨24, true, (468073/1000000)⟩⟩, ⟨.polynomial 29, [90, 15, 13], ⟨15, true, (92527/200000)⟩⟩, ⟨.polynomial 30, [91, 3, 41], ⟨59, true, (211521/500000)⟩⟩, ⟨.polynomial 85, [17, 8, 74], ⟨16, true, (205099/500000)⟩⟩, ⟨.polynomial 31, [22, 88, 84], ⟨235, true, (77051/200000)⟩⟩, ⟨.polynomial 79, [90, 30, 14], ⟨124, true, (185037/250000)⟩⟩, ⟨.polynomial 79, [66, 91, 15], ⟨126, false, (28491/50000)⟩⟩, ⟨.polynomial 32, [10, 90, 46], ⟨259, true, (20919/40000)⟩⟩]
def state56 : List Endpoint := [⟨259, true, (20919/40000)⟩, ⟨126, false, (28491/50000)⟩, ⟨124, true, (185037/250000)⟩, ⟨235, true, (77051/200000)⟩, ⟨16, true, (205099/500000)⟩, ⟨59, true, (211521/500000)⟩, ⟨15, true, (92527/200000)⟩, ⟨24, true, (468073/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 33, [19, 51, 79], ⟨126, true, (110639/250000)⟩⟩, ⟨.polynomial 80, [26, 57, 18], ⟨134, true, (722887/1000000)⟩⟩, ⟨.polynomial 87, [68, 57, 33], ⟨148, false, (628633/1000000)⟩⟩, ⟨.polynomial 36, [91, 21, 55], ⟨357, true, (435891/1000000)⟩⟩, ⟨.polynomial 37, [91, 22, 83], ⟨136, true, (187663/500000)⟩⟩, ⟨.polynomial 39, [22, 49, 83], ⟨148, true, (217141/500000)⟩⟩, ⟨.polynomial 69, [52, 18, 84], ⟨158, true, (244127/500000)⟩⟩, ⟨.polynomial 40, [13], ⟨13, true, (92527/200000)⟩⟩]
def state57 : List Endpoint := [⟨13, true, (92527/200000)⟩, ⟨158, true, (244127/500000)⟩, ⟨148, true, (217141/500000)⟩, ⟨136, true, (187663/500000)⟩, ⟨357, true, (435891/1000000)⟩, ⟨148, false, (628633/1000000)⟩, ⟨134, true, (722887/1000000)⟩, ⟨126, true, (110639/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨13, true, (92527/200000)⟩, ⟨158, true, (244127/500000)⟩, ⟨148, true, (217141/500000)⟩, ⟨136, true, (187663/500000)⟩, ⟨357, true, (435891/1000000)⟩, ⟨148, false, (628633/1000000)⟩, ⟨134, true, (722887/1000000)⟩, ⟨126, true, (110639/250000)⟩, ⟨259, true, (20919/40000)⟩, ⟨126, false, (28491/50000)⟩, ⟨124, true, (185037/250000)⟩, ⟨235, true, (77051/200000)⟩, ⟨16, true, (205099/500000)⟩, ⟨59, true, (211521/500000)⟩, ⟨24, true, (468073/1000000)⟩, ⟨12, true, (31401/250000)⟩, ⟨479, true, (258409/1000000)⟩, ⟨257, true, (239567/1000000)⟩, ⟨568, true, (61583/500000)⟩, ⟨67, true, (148741/1000000)⟩, ⟨47, true, (179359/1000000)⟩, ⟨56, true, (118467/500000)⟩, ⟨26, true, (282073/1000000)⟩, ⟨146, true, (3243/15625)⟩, ⟨367, true, (94663/500000)⟩, ⟨127, true, (147859/1000000)⟩, ⟨157, true, (100589/500000)⟩, ⟨147, true, (93541/500000)⟩, ⟨17, true, (168457/1000000)⟩, ⟨358, true, (7683/50000)⟩, ⟨346, true, (140683/1000000)⟩, ⟨123, true, (143983/500000)⟩, ⟨478, true, (336313/1000000)⟩, ⟨138, true, (43697/100000)⟩, ⟨135, true, (150683/200000)⟩, ⟨357, false, (13861/25000)⟩, ⟨36, true, (173863/500000)⟩, ⟨457, true, (139101/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 37, 39, 49, 50, 53, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 88, [34], ⟨345, false, (49317/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 69, 74, 23, 14, 9, 57], ⟨569, true, (659/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 32, 75, 38, 74, 6, 39], ⟨567, true, (154017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [50, 66, 24, 39, 3, 43], ⟨136, false, (95407/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 30, 32, 76, 18, 73, 14], ⟨247, true, (81327/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 31, 33, 77, 27, 72, 12], ⟨267, true, (102133/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 32, 34, 78, 79, 64, 29], ⟨467, true, (54901/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 34, 32, 2, 77, 71, 40], ⟨378, true, (253701/1000000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (253701/1000000)⟩, ⟨467, true, (54901/500000)⟩, ⟨267, true, (102133/500000)⟩, ⟨247, true, (81327/200000)⟩, ⟨136, false, (95407/200000)⟩, ⟨567, true, (154017/1000000)⟩, ⟨569, true, (659/3125)⟩, ⟨345, false, (49317/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 62, 2, 33, 77, 67, 66], ⟨457, true, (4357/31250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 63, 3, 34, 17, 64, 7], ⟨579, true, (193763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [48, 3, 34, 40, 44, 69, 36], ⟨156, true, (13631/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 0, 14, 74, 85, 11], ⟨36, true, (348563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 1, 15, 75, 23, 43], ⟨236, true, (39987/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [53, 2, 16, 76, 78, 19], ⟨346, true, (5639/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [49, 11, 38, 77, 78, 71, 46], ⟨468, true, (33453/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,9, true⟩, [50, 12, 39, 78, 76, 70, 66], ⟨169, true, (36167/250000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (36167/250000)⟩, ⟨468, true, (33453/250000)⟩, ⟨346, true, (5639/40000)⟩, ⟨236, true, (39987/200000)⟩, ⟨36, true, (348563/1000000)⟩, ⟨156, true, (13631/50000)⟩, ⟨579, true, (193763/1000000)⟩, ⟨457, true, (4357/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 70, 40, 78, 16, 28], ⟨17, true, (85081/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [56, 69, 9, 79, 57, 46], ⟨357, false, (17323/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [57, 70, 10, 80, 24, 20], ⟨147, true, (187593/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [58, 71, 11, 81, 53, 20], ⟨157, true, (50323/250000)⟩⟩, ⟨.polynomial 44, [17, 74], ⟨135, true, (753867/1000000)⟩⟩, ⟨.polynomial 45, [41, 4, 2], ⟨14, true, (268557/500000)⟩⟩, ⟨.polynomial 89, [5, 41, 76], ⟨16, true, (411903/1000000)⟩⟩, ⟨.polynomial 47, [10, 90, 86], ⟨235, true, (77187/200000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (77187/200000)⟩, ⟨16, true, (411903/1000000)⟩, ⟨14, true, (268557/500000)⟩, ⟨135, true, (753867/1000000)⟩, ⟨157, true, (50323/250000)⟩, ⟨147, true, (187593/1000000)⟩, ⟨357, false, (17323/31250)⟩, ⟨17, true, (85081/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 97, [92, 31, 47], ⟨124, true, (185777/250000)⟩⟩, ⟨.polynomial 90, [93, 19, 18], ⟨247, true, (101767/250000)⟩⟩, ⟨.polynomial 91, [0, 92, 42], ⟨249, true, (758477/1000000)⟩⟩, ⟨.polynomial 91, [69, 1, 93], ⟨479, false, (92291/250000)⟩⟩, ⟨.polynomial 98, [45, 53, 8], ⟨125, true, (294359/500000)⟩⟩, ⟨.polynomial 96, [54, 23, 83], ⟨126, true, (3561/8000)⟩⟩, ⟨.polynomial 82, [16, 33, 53], ⟨134, true, (723853/1000000)⟩⟩, ⟨.polynomial 49, [93, 23, 83], ⟨138, true, (439701/1000000)⟩⟩]
def state61 : List Endpoint := [⟨138, true, (439701/1000000)⟩, ⟨134, true, (723853/1000000)⟩, ⟨126, true, (3561/8000)⟩, ⟨125, true, (294359/500000)⟩, ⟨479, false, (92291/250000)⟩, ⟨249, true, (758477/1000000)⟩, ⟨247, true, (101767/250000)⟩, ⟨124, true, (185777/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨138, true, (439701/1000000)⟩, ⟨134, true, (723853/1000000)⟩, ⟨126, true, (3561/8000)⟩, ⟨125, true, (294359/500000)⟩, ⟨479, false, (92291/250000)⟩, ⟨249, true, (758477/1000000)⟩, ⟨247, true, (101767/250000)⟩, ⟨124, true, (185777/250000)⟩, ⟨235, true, (77187/200000)⟩, ⟨16, true, (411903/1000000)⟩, ⟨14, true, (268557/500000)⟩, ⟨135, true, (753867/1000000)⟩, ⟨357, false, (17323/31250)⟩, ⟨169, true, (36167/250000)⟩, ⟨468, true, (33453/250000)⟩, ⟨36, true, (348563/1000000)⟩, ⟨156, true, (13631/50000)⟩, ⟨579, true, (193763/1000000)⟩, ⟨457, true, (4357/31250)⟩, ⟨467, true, (54901/500000)⟩, ⟨267, true, (102133/500000)⟩, ⟨136, false, (95407/200000)⟩, ⟨567, true, (154017/1000000)⟩, ⟨345, false, (49317/200000)⟩, ⟨13, true, (92527/200000)⟩, ⟨136, true, (187663/500000)⟩, ⟨148, false, (628633/1000000)⟩, ⟨126, false, (28491/50000)⟩, ⟨24, true, (468073/1000000)⟩, ⟨12, true, (31401/250000)⟩, ⟨568, true, (61583/500000)⟩, ⟨56, true, (118467/500000)⟩, ⟨26, true, (282073/1000000)⟩, ⟨146, true, (3243/15625)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 35, 37, 41, 46, 47, 50, 53, 54, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 50, [33, 14, 49], ⟨148, true, (108591/250000)⟩⟩, ⟨.polynomial 51, [20, 15, 47], ⟨478, true, (168307/500000)⟩⟩, ⟨.polynomial 52, [18, 32, 51], ⟨158, true, (244393/500000)⟩⟩, ⟨.polynomial 53, [74, 14, 27, 11, 46], ⟨123, true, (72523/250000)⟩⟩, ⟨.polynomial 55, [12, 29, 0, 63, 40], ⟨236, true, (200463/1000000)⟩⟩, ⟨.polynomial 5, [66, 30, 6, 64, 41], ⟨346, true, (3527/25000)⟩⟩, ⟨.polynomial 6, [67, 6, 66, 17, 43], ⟨358, true, (77081/500000)⟩⟩, ⟨.polynomial 72, [35, 62, 17, 72, 46], ⟨45, true, (246291/1000000)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (246291/1000000)⟩, ⟨358, true, (77081/500000)⟩, ⟨346, true, (3527/25000)⟩, ⟨236, true, (200463/1000000)⟩, ⟨123, true, (72523/250000)⟩, ⟨158, true, (244393/500000)⟩, ⟨478, true, (168307/500000)⟩, ⟨148, true, (108591/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 92, [31, 34, 68, 63, 9], ⟨458, false, (196441/1000000)⟩⟩, ⟨.polynomial 93, [33, 59, 18, 67, 30], ⟨17, true, (85247/500000)⟩⟩, ⟨.polynomial 9, [11, 58, 68, 9, 45], ⟨147, true, (187763/1000000)⟩⟩, ⟨.polynomial 10, [22, 59, 69, 8, 46], ⟨157, true, (201451/1000000)⟩⟩, ⟨.polynomial 74, [18, 59, 74, 1, 16], ⟨127, true, (2997/20000)⟩⟩, ⟨.polynomial 13, [38, 81, 63, 83, 71, 44, 54], ⟨367, true, (189757/1000000)⟩⟩, ⟨.polynomial 99, [79, 23, 69, 46, 17, 83, 53], ⟨56, true, (239607/1000000)⟩⟩, ⟨.polynomial 16, [25, 74, 24, 76, 84, 26, 58], ⟨146, true, (208707/1000000)⟩⟩]
def state63 : List Endpoint := [⟨146, true, (208707/1000000)⟩, ⟨56, true, (239607/1000000)⟩, ⟨367, true, (189757/1000000)⟩, ⟨127, true, (2997/20000)⟩, ⟨157, true, (201451/1000000)⟩, ⟨147, true, (187763/1000000)⟩, ⟨17, true, (85247/500000)⟩, ⟨458, false, (196441/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 58, [44, 41, 80, 40, 85, 12, 53], ⟨26, true, (71239/250000)⟩⟩, ⟨.polynomial 60, [9, 75, 35, 41, 85, 18, 53], ⟨47, true, (180509/1000000)⟩⟩, ⟨.polynomial 83, [3, 76, 40, 42, 86, 43, 54], ⟨67, true, (29969/200000)⟩⟩, ⟨.polynomial 76, [18, 78, 19, 73, 79, 35, 56], ⟨568, true, (15461/125000)⟩⟩, ⟨.polynomial 18, [48, 8, 27, 88, 49, 38, 62], ⟨257, true, (48917/200000)⟩⟩, ⟨.polynomial 64, [27, 34, 83, 5, 26, 71, 48], ⟨479, true, (261201/1000000)⟩⟩, ⟨.polynomial 67, [50, 69, 32, 84, 51, 0, 61], ⟨79, true, (145099/1000000)⟩⟩, ⟨.polynomial 94, [51, 33, 62], ⟨12, true, (26963/200000)⟩⟩]
def state64 : List Endpoint := [⟨12, true, (26963/200000)⟩, ⟨79, true, (145099/1000000)⟩, ⟨479, true, (261201/1000000)⟩, ⟨257, true, (48917/200000)⟩, ⟨568, true, (15461/125000)⟩, ⟨67, true, (29969/200000)⟩, ⟨47, true, (180509/1000000)⟩, ⟨26, true, (71239/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 26, [7, 93, 88], ⟨24, true, (117739/250000)⟩⟩, ⟨.polynomial 28, [7, 2, 3], ⟨49, true, (586809/1000000)⟩⟩, ⟨.polynomial 29, [94, 16, 14], ⟨15, true, (92989/200000)⟩⟩, ⟨.polynomial 30, [95, 4, 44], ⟨59, true, (215931/500000)⟩⟩, ⟨.polynomial 85, [18, 9, 78], ⟨16, true, (413339/1000000)⟩⟩, ⟨.polynomial 31, [24, 92, 88], ⟨235, true, (386463/1000000)⟩⟩, ⟨.polynomial 79, [94, 32, 14], ⟨124, true, (46677/62500)⟩⟩, ⟨.polynomial 79, [70, 95, 15], ⟨126, false, (113733/200000)⟩⟩]
def state65 : List Endpoint := [⟨126, false, (113733/200000)⟩, ⟨124, true, (46677/62500)⟩, ⟨235, true, (386463/1000000)⟩, ⟨16, true, (413339/1000000)⟩, ⟨59, true, (215931/500000)⟩, ⟨15, true, (92989/200000)⟩, ⟨49, true, (586809/1000000)⟩, ⟨24, true, (117739/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 100, [38, 94, 10], ⟨249, true, (761269/1000000)⟩⟩, ⟨.polynomial 32, [12, 95, 50], ⟨259, true, (132837/250000)⟩⟩, ⟨.polynomial 33, [21, 54, 84], ⟨126, true, (111779/250000)⟩⟩, ⟨.polynomial 80, [29, 60, 19], ⟨134, true, (725113/1000000)⟩⟩, ⟨.polynomial 36, [95, 22, 58], ⟨357, true, (218387/500000)⟩⟩, ⟨.polynomial 37, [95, 23, 87], ⟨136, true, (375757/1000000)⟩⟩, ⟨.polynomial 39, [22, 52, 87], ⟨148, true, (435519/1000000)⟩⟩, ⟨.polynomial 69, [55, 19, 88], ⟨158, true, (122327/250000)⟩⟩]
def state66 : List Endpoint := [⟨158, true, (122327/250000)⟩, ⟨148, true, (435519/1000000)⟩, ⟨136, true, (375757/1000000)⟩, ⟨357, true, (218387/500000)⟩, ⟨134, true, (725113/1000000)⟩, ⟨126, true, (111779/250000)⟩, ⟨259, true, (132837/250000)⟩, ⟨249, true, (761269/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨158, true, (122327/250000)⟩, ⟨148, true, (435519/1000000)⟩, ⟨136, true, (375757/1000000)⟩, ⟨357, true, (218387/500000)⟩, ⟨134, true, (725113/1000000)⟩, ⟨126, true, (111779/250000)⟩, ⟨259, true, (132837/250000)⟩, ⟨249, true, (761269/1000000)⟩, ⟨126, false, (113733/200000)⟩, ⟨124, true, (46677/62500)⟩, ⟨235, true, (386463/1000000)⟩, ⟨16, true, (413339/1000000)⟩, ⟨59, true, (215931/500000)⟩, ⟨15, true, (92989/200000)⟩, ⟨49, true, (586809/1000000)⟩, ⟨24, true, (117739/250000)⟩, ⟨12, true, (26963/200000)⟩, ⟨79, true, (145099/1000000)⟩, ⟨479, true, (261201/1000000)⟩, ⟨257, true, (48917/200000)⟩, ⟨568, true, (15461/125000)⟩, ⟨67, true, (29969/200000)⟩, ⟨47, true, (180509/1000000)⟩, ⟨26, true, (71239/250000)⟩, ⟨146, true, (208707/1000000)⟩, ⟨56, true, (239607/1000000)⟩, ⟨367, true, (189757/1000000)⟩, ⟨127, true, (2997/20000)⟩, ⟨157, true, (201451/1000000)⟩, ⟨147, true, (187763/1000000)⟩, ⟨17, true, (85247/500000)⟩, ⟨458, false, (196441/1000000)⟩, ⟨358, true, (77081/500000)⟩, ⟨346, true, (3527/25000)⟩, ⟨123, true, (72523/250000)⟩, ⟨478, true, (168307/500000)⟩, ⟨138, true, (439701/1000000)⟩, ⟨135, true, (753867/1000000)⟩, ⟨357, false, (17323/31250)⟩, ⟨36, true, (348563/1000000)⟩, ⟨579, true, (193763/1000000)⟩, ⟨457, true, (4357/31250)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (681409/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 38, 40, 51, 52, 55, 57, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 95, [31], ⟨348, false, (196441/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨13, true, (92989/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 74, 79, 25, 16, 9], ⟨469, true, (20909/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 75, 80, 26, 15, 9, 63], ⟨569, true, (213547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 37, 81, 43, 80, 7, 45], ⟨567, true, (30863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [56, 72, 30, 44, 3, 49], ⟨136, false, (474111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 73, 31, 45, 81, 71, 65], ⟨169, true, (144993/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 35, 37, 83, 22, 80, 16], ⟨247, true, (408613/1000000)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (408613/1000000)⟩, ⟨169, true, (144993/1000000)⟩, ⟨136, false, (474111/1000000)⟩, ⟨567, true, (30863/200000)⟩, ⟨569, true, (213547/1000000)⟩, ⟨469, true, (20909/100000)⟩, ⟨13, true, (92989/200000)⟩, ⟨348, false, (196441/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 36, 38, 84, 31, 79, 13], ⟨267, true, (205933/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 49, 26, 85, 86, 71, 6], ⟨467, true, (110029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 34, 15, 82, 84, 78, 46], ⟨368, true, (26009/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 40, 38, 3, 85, 79, 47], ⟨378, true, (51153/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [20, 70, 3, 39, 85, 75, 74], ⟨457, true, (139649/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 71, 4, 40, 19, 72, 9], ⟨579, true, (196453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [56, 4, 40, 47, 51, 77, 42], ⟨156, true, (136533/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 0, 17, 82, 93, 13], ⟨36, true, (87289/250000)⟩⟩]
def state68 : List Endpoint := [⟨36, true, (87289/250000)⟩, ⟨156, true, (136533/500000)⟩, ⟨579, true, (196453/1000000)⟩, ⟨457, true, (139649/1000000)⟩, ⟨378, true, (51153/200000)⟩, ⟨368, true, (26009/200000)⟩, ⟨467, true, (110029/1000000)⟩, ⟨267, true, (205933/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [60, 1, 18, 83, 67, 29], ⟨56, false, (337961/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [61, 2, 19, 84, 27, 51], ⟨236, true, (200889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [62, 3, 20, 85, 87, 22], ⟨346, true, (17661/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [57, 14, 45, 86, 87, 80, 54], ⟨468, true, (13387/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 78, 46, 86, 18, 31], ⟨17, true, (172281/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [64, 77, 9, 87, 65, 53], ⟨357, false, (110851/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [65, 78, 10, 88, 26, 23], ⟨147, true, (37631/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [66, 79, 11, 89, 60, 23], ⟨157, true, (3149/15625)⟩⟩]
def state69 : List Endpoint := [⟨157, true, (3149/15625)⟩, ⟨147, true, (37631/200000)⟩, ⟨357, false, (110851/200000)⟩, ⟨17, true, (172281/1000000)⟩, ⟨468, true, (13387/100000)⟩, ⟨346, true, (17661/125000)⟩, ⟨236, true, (200889/1000000)⟩, ⟨56, false, (337961/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨157, true, (3149/15625)⟩, ⟨147, true, (37631/200000)⟩, ⟨357, false, (110851/200000)⟩, ⟨17, true, (172281/1000000)⟩, ⟨468, true, (13387/100000)⟩, ⟨346, true, (17661/125000)⟩, ⟨236, true, (200889/1000000)⟩, ⟨56, false, (337961/1000000)⟩, ⟨36, true, (87289/250000)⟩, ⟨156, true, (136533/500000)⟩, ⟨579, true, (196453/1000000)⟩, ⟨457, true, (139649/1000000)⟩, ⟨378, true, (51153/200000)⟩, ⟨368, true, (26009/200000)⟩, ⟨467, true, (110029/1000000)⟩, ⟨267, true, (205933/1000000)⟩, ⟨169, true, (144993/1000000)⟩, ⟨136, false, (474111/1000000)⟩, ⟨567, true, (30863/200000)⟩, ⟨13, true, (92989/200000)⟩, ⟨348, false, (196441/1000000)⟩, ⟨136, true, (375757/1000000)⟩, ⟨126, true, (111779/250000)⟩, ⟨126, false, (113733/200000)⟩, ⟨24, true, (117739/250000)⟩, ⟨12, true, (26963/200000)⟩, ⟨479, true, (261201/1000000)⟩, ⟨257, true, (48917/200000)⟩, ⟨568, true, (15461/125000)⟩, ⟨67, true, (29969/200000)⟩, ⟨47, true, (180509/1000000)⟩, ⟨26, true, (71239/250000)⟩, ⟨146, true, (208707/1000000)⟩, ⟨56, true, (239607/1000000)⟩, ⟨127, true, (2997/20000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 26, 29, 32, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 44, [18, 51], ⟨135, true, (150833/200000)⟩⟩, ⟨.polynomial 101, [9, 71, 6], ⟨34, true, (145861/250000)⟩⟩, ⟨.polynomial 102, [10, 35, 62], ⟨35, true, (681763/1000000)⟩⟩, ⟨.polynomial 45, [33, 6, 4], ⟨14, true, (108189/200000)⟩⟩, ⟨.polynomial 89, [7, 33, 55], ⟨16, true, (207563/500000)⟩⟩, ⟨.polynomial 47, [11, 69, 65], ⟨235, true, (386889/1000000)⟩⟩, ⟨.polynomial 97, [71, 28, 38], ⟨124, true, (748823/1000000)⟩⟩, ⟨.polynomial 90, [72, 22, 21], ⟨247, true, (204481/500000)⟩⟩]
def state70 : List Endpoint := [⟨247, true, (204481/500000)⟩, ⟨124, true, (748823/1000000)⟩, ⟨235, true, (386889/1000000)⟩, ⟨16, true, (207563/500000)⟩, ⟨14, true, (108189/200000)⟩, ⟨35, true, (681763/1000000)⟩, ⟨34, true, (145861/250000)⟩, ⟨135, true, (150833/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 91, [0, 71, 34], ⟨249, true, (763163/1000000)⟩⟩, ⟨.polynomial 91, [48, 1, 72], ⟨479, false, (36727/100000)⟩⟩, ⟨.polynomial 98, [37, 44, 10], ⟨125, true, (595971/1000000)⟩⟩, ⟨.polynomial 82, [16, 32, 43], ⟨134, true, (90719/125000)⟩⟩, ⟨.polynomial 49, [71, 24, 61], ⟨138, true, (88353/200000)⟩⟩, ⟨.polynomial 50, [45, 17, 63], ⟨148, true, (435577/1000000)⟩⟩, ⟨.polynomial 51, [28, 18, 61], ⟨478, true, (336899/1000000)⟩⟩, ⟨.polynomial 52, [24, 43, 65], ⟨158, true, (244877/500000)⟩⟩]
def state71 : List Endpoint := [⟨158, true, (244877/500000)⟩, ⟨478, true, (336899/1000000)⟩, ⟨148, true, (435577/1000000)⟩, ⟨138, true, (88353/200000)⟩, ⟨134, true, (90719/125000)⟩, ⟨125, true, (595971/1000000)⟩, ⟨479, false, (36727/100000)⟩, ⟨249, true, (763163/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 53, [87, 15, 35, 10, 60], ⟨123, true, (145841/500000)⟩⟩, ⟨.polynomial 55, [11, 38, 0, 77, 54], ⟨236, true, (6289/31250)⟩⟩, ⟨.polynomial 5, [80, 39, 6, 78, 55], ⟨346, true, (70679/500000)⟩⟩, ⟨.polynomial 6, [81, 6, 80, 18, 57], ⟨358, true, (19317/125000)⟩⟩, ⟨.polynomial 72, [44, 76, 16, 86, 60], ⟨45, true, (30997/125000)⟩⟩, ⟨.polynomial 93, [40, 72, 16, 80, 38], ⟨17, true, (172631/1000000)⟩⟩, ⟨.polynomial 8, [10, 74, 80, 78, 59], ⟨149, true, (61801/500000)⟩⟩, ⟨.polynomial 9, [11, 72, 82, 9, 59], ⟨147, true, (47067/250000)⟩⟩]
def state72 : List Endpoint := [⟨147, true, (47067/250000)⟩, ⟨149, true, (61801/500000)⟩, ⟨17, true, (172631/1000000)⟩, ⟨45, true, (30997/125000)⟩, ⟨358, true, (19317/125000)⟩, ⟨346, true, (70679/500000)⟩, ⟨236, true, (6289/31250)⟩, ⟨123, true, (145841/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 10, [23, 73, 83, 8, 60], ⟨157, true, (201657/1000000)⟩⟩, ⟨.polynomial 74, [17, 73, 88, 1, 15], ⟨127, true, (15123/100000)⟩⟩, ⟨.polynomial 13, [47, 95, 77, 23, 85, 59, 68], ⟨367, true, (23783/125000)⟩⟩, ⟨.polynomial 99, [67, 34, 83, 58, 16, 97, 22], ⟨245, false, (96093/200000)⟩⟩, ⟨.polynomial 99, [94, 23, 84, 59, 17, 98, 68], ⟨56, true, (15117/62500)⟩⟩, ⟨.polynomial 16, [25, 89, 24, 91, 99, 28, 73], ⟨146, true, (52423/250000)⟩⟩, ⟨.polynomial 58, [54, 51, 95, 49, 100, 13, 68], ⟨26, true, (286867/1000000)⟩⟩, ⟨.polynomial 60, [10, 90, 42, 50, 100, 19, 68], ⟨47, true, (36279/200000)⟩⟩]
def state73 : List Endpoint := [⟨47, true, (36279/200000)⟩, ⟨26, true, (286867/1000000)⟩, ⟨146, true, (52423/250000)⟩, ⟨56, true, (15117/62500)⟩, ⟨245, false, (96093/200000)⟩, ⟨367, true, (23783/125000)⟩, ⟨127, true, (15123/100000)⟩, ⟨157, true, (201657/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 83, [3, 91, 50, 51, 101, 53, 69], ⟨67, true, (30143/200000)⟩⟩, ⟨.polynomial 103, [57, 54, 29, 15, 58, 14, 73], ⟨36, true, (175147/500000)⟩⟩, ⟨.polynomial 76, [20, 94, 21, 89, 95, 43, 72], ⟨568, true, (12409/100000)⟩⟩, ⟨.polynomial 18, [59, 10, 28, 104, 60, 46, 78], ⟨257, true, (247997/1000000)⟩⟩, ⟨.polynomial 64, [28, 52, 99, 6, 27, 87, 59], ⟨479, true, (131687/500000)⟩⟩, ⟨.polynomial 104, [35, 87, 33, 50, 56, 41, 75], ⟨68, true, (108359/500000)⟩⟩, ⟨.polynomial 67, [62, 86, 34, 101, 63, 1, 78], ⟨79, true, (148917/1000000)⟩⟩, ⟨.polynomial 94, [63, 35, 79], ⟨12, true, (141529/1000000)⟩⟩]
def state74 : List Endpoint := [⟨12, true, (141529/1000000)⟩, ⟨79, true, (148917/1000000)⟩, ⟨68, true, (108359/500000)⟩, ⟨479, true, (131687/500000)⟩, ⟨257, true, (247997/1000000)⟩, ⟨568, true, (12409/100000)⟩, ⟨36, true, (175147/500000)⟩, ⟨67, true, (30143/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨12, true, (141529/1000000)⟩, ⟨79, true, (148917/1000000)⟩, ⟨68, true, (108359/500000)⟩, ⟨479, true, (131687/500000)⟩, ⟨257, true, (247997/1000000)⟩, ⟨568, true, (12409/100000)⟩, ⟨36, true, (175147/500000)⟩, ⟨67, true, (30143/200000)⟩, ⟨47, true, (36279/200000)⟩, ⟨26, true, (286867/1000000)⟩, ⟨146, true, (52423/250000)⟩, ⟨56, true, (15117/62500)⟩, ⟨245, false, (96093/200000)⟩, ⟨367, true, (23783/125000)⟩, ⟨127, true, (15123/100000)⟩, ⟨157, true, (201657/1000000)⟩, ⟨147, true, (47067/250000)⟩, ⟨149, true, (61801/500000)⟩, ⟨17, true, (172631/1000000)⟩, ⟨358, true, (19317/125000)⟩, ⟨346, true, (70679/500000)⟩, ⟨236, true, (6289/31250)⟩, ⟨123, true, (145841/500000)⟩, ⟨478, true, (336899/1000000)⟩, ⟨138, true, (88353/200000)⟩, ⟨247, true, (204481/500000)⟩, ⟨135, true, (150833/200000)⟩, ⟨357, false, (110851/200000)⟩, ⟨468, true, (13387/100000)⟩, ⟨579, true, (196453/1000000)⟩, ⟨457, true, (139649/1000000)⟩, ⟨267, true, (205933/1000000)⟩, ⟨567, true, (30863/200000)⟩, ⟨348, false, (196441/1000000)⟩, ⟨136, true, (375757/1000000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨249, false, (108653981667/125000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨24, false, (1873762131/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 32, 39, 42, 44, 50, 51, 55, 58, 60, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 26, [9, 70, 65], ⟨24, true, (472867/1000000)⟩⟩, ⟨.polynomial 105, [7, 12, 61], ⟨35, true, (342583/500000)⟩⟩, ⟨.polynomial 28, [10, 3, 5], ⟨49, true, (296843/500000)⟩⟩, ⟨.polynomial 29, [72, 21, 18], ⟨15, true, (58411/125000)⟩⟩, ⟨.polynomial 30, [73, 5, 33], ⟨59, true, (43837/100000)⟩⟩, ⟨.polynomial 85, [23, 12, 56], ⟨16, true, (208173/500000)⟩⟩, ⟨.polynomial 31, [27, 70, 66], ⟨235, true, (24203/62500)⟩⟩, ⟨.polynomial 79, [47, 72, 17], ⟨126, false, (1774/3125)⟩⟩]
def state75 : List Endpoint := [⟨126, false, (1774/3125)⟩, ⟨235, true, (24203/62500)⟩, ⟨16, true, (208173/500000)⟩, ⟨59, true, (43837/100000)⟩, ⟨15, true, (58411/125000)⟩, ⟨49, true, (296843/500000)⟩, ⟨35, true, (342583/500000)⟩, ⟨24, true, (472867/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 100, [47, 71, 11], ⟨247, false, (256429/500000)⟩⟩, ⟨.polynomial 100, [34, 72, 12], ⟨249, true, (95667/125000)⟩⟩, ⟨.polynomial 32, [14, 73, 39], ⟨259, true, (10749/20000)⟩⟩, ⟨.polynomial 33, [25, 42, 62], ⟨126, true, (450163/1000000)⟩⟩, ⟨.polynomial 80, [32, 46, 22], ⟨134, true, (726807/1000000)⟩⟩, ⟨.polynomial 87, [51, 46, 37], ⟨148, false, (123371/200000)⟩⟩, ⟨.polynomial 36, [74, 27, 46], ⟨357, true, (437579/1000000)⟩⟩, ⟨.polynomial 37, [74, 28, 66], ⟨136, true, (47033/125000)⟩⟩]
def state76 : List Endpoint := [⟨136, true, (47033/125000)⟩, ⟨357, true, (437579/1000000)⟩, ⟨148, false, (123371/200000)⟩, ⟨134, true, (726807/1000000)⟩, ⟨126, true, (450163/1000000)⟩, ⟨259, true, (10749/20000)⟩, ⟨249, true, (95667/125000)⟩, ⟨247, false, (256429/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 39, [26, 44, 66], ⟨148, true, (218281/500000)⟩⟩, ⟨.polynomial 106, [10, 29], ⟨234, true, (51343/250000)⟩⟩, ⟨.polynomial 40, [14], ⟨13, true, (58411/125000)⟩⟩, ⟨.polynomial 107, [6], ⟨145, false, (273193/1000000)⟩⟩, ⟨.polynomial 88, [46], ⟨345, false, (49167/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 86, 91, 30, 18, 11], ⟨469, true, (210787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [68, 87, 92, 31, 17, 11, 75], ⟨569, true, (107751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 43, 93, 29, 92, 8, 53], ⟨567, true, (154613/1000000)⟩⟩]
def state77 : List Endpoint := [⟨567, true, (154613/1000000)⟩, ⟨569, true, (107751/500000)⟩, ⟨469, true, (210787/1000000)⟩, ⟨345, false, (49167/200000)⟩, ⟨145, false, (273193/1000000)⟩, ⟨13, true, (58411/125000)⟩, ⟨234, true, (51343/250000)⟩, ⟨148, true, (218281/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [68, 84, 35, 30, 5, 61], ⟨136, false, (58949/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 85, 36, 31, 93, 83, 77], ⟨169, true, (36371/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 41, 44, 95, 35, 90, 14], ⟨267, true, (4141/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [68, 56, 28, 96, 26, 93, 17], ⟨247, true, (205207/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 57, 29, 97, 98, 83, 6], ⟨467, true, (55139/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 39, 17, 94, 96, 90, 53], ⟨368, true, (26053/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 46, 44, 2, 97, 91, 54], ⟨378, true, (16091/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [70, 34, 94, 3, 70], ⟨479, false, (182909/500000)⟩⟩]
def state78 : List Endpoint := [⟨479, false, (182909/500000)⟩, ⟨378, true, (16091/62500)⟩, ⟨368, true, (26053/200000)⟩, ⟨467, true, (55139/500000)⟩, ⟨247, true, (205207/500000)⟩, ⟨267, true, (4141/20000)⟩, ⟨169, true, (36371/250000)⟩, ⟨136, false, (58949/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [24, 83, 5, 46, 98, 88, 87], ⟨457, true, (139819/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [25, 84, 6, 47, 22, 85, 10], ⟨579, true, (99223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [69, 5, 47, 54, 60, 90, 49], ⟨156, true, (273477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [72, 0, 19, 95, 33, 16], ⟨36, true, (351463/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [73, 1, 20, 96, 80, 32], ⟨56, false, (843/2500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [74, 2, 21, 97, 30, 59], ⟨236, true, (100817/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [75, 3, 22, 98, 100, 25], ⟨346, true, (141557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [76, 4, 23, 99, 18, 19], ⟨456, false, (144543/1000000)⟩⟩]
def state79 : List Endpoint := [⟨456, false, (144543/1000000)⟩, ⟨346, true, (141557/1000000)⟩, ⟨236, true, (100817/500000)⟩, ⟨56, false, (843/2500)⟩, ⟨36, true, (351463/1000000)⟩, ⟨156, true, (273477/1000000)⟩, ⟨579, true, (99223/500000)⟩, ⟨457, true, (139819/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨456, false, (144543/1000000)⟩, ⟨346, true, (141557/1000000)⟩, ⟨236, true, (100817/500000)⟩, ⟨56, false, (843/2500)⟩, ⟨36, true, (351463/1000000)⟩, ⟨156, true, (273477/1000000)⟩, ⟨579, true, (99223/500000)⟩, ⟨457, true, (139819/1000000)⟩, ⟨479, false, (182909/500000)⟩, ⟨378, true, (16091/62500)⟩, ⟨368, true, (26053/200000)⟩, ⟨467, true, (55139/500000)⟩, ⟨247, true, (205207/500000)⟩, ⟨267, true, (4141/20000)⟩, ⟨169, true, (36371/250000)⟩, ⟨136, false, (58949/125000)⟩, ⟨567, true, (154613/1000000)⟩, ⟨345, false, (49167/200000)⟩, ⟨13, true, (58411/125000)⟩, ⟨234, true, (51343/250000)⟩, ⟨148, true, (218281/500000)⟩, ⟨136, true, (47033/125000)⟩, ⟨148, false, (123371/200000)⟩, ⟨134, true, (726807/1000000)⟩, ⟨126, true, (450163/1000000)⟩, ⟨247, false, (256429/500000)⟩, ⟨126, false, (1774/3125)⟩, ⟨16, true, (208173/500000)⟩, ⟨24, true, (472867/1000000)⟩, ⟨12, true, (141529/1000000)⟩, ⟨68, true, (108359/500000)⟩, ⟨479, true, (131687/500000)⟩, ⟨257, true, (247997/1000000)⟩, ⟨568, true, (12409/100000)⟩, ⟨67, true, (30143/200000)⟩, ⟨47, true, (36279/200000)⟩, ⟨26, true, (286867/1000000)⟩, ⟨146, true, (52423/250000)⟩, ⟨56, true, (15117/62500)⟩, ⟨367, true, (23783/125000)⟩, ⟨127, true, (15123/100000)⟩, ⟨149, true, (61801/500000)⟩, ⟨358, true, (19317/125000)⟩, ⟨478, true, (336899/1000000)⟩, ⟨135, true, (150833/200000)⟩, ⟨357, false, (110851/200000)⟩, ⟨347, false, (567559/1000000)⟩, ⟨138, false, (71708665763/125000000000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨14, false, (4623/6250)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 28, 31, 32, 34, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 54, 57, 59, 63, 66, 67, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [45, 16, 39, 68, 69, 62, 43], ⟨468, true, (33481/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 61, 40, 68, 19, 28], ⟨17, true, (10891/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 62, 41, 69, 46, 7], ⟨157, true, (40531/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [50, 61, 12, 70, 51, 45], ⟨357, false, (277097/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [51, 62, 13, 71, 27, 24], ⟨147, true, (94299/500000)⟩⟩, ⟨.polynomial 44, [21, 65], ⟨135, true, (754463/1000000)⟩⟩, ⟨.polynomial 101, [10, 83, 7], ⟨34, true, (29301/50000)⟩⟩, ⟨.polynomial 102, [11, 45, 75], ⟨35, true, (137267/200000)⟩⟩]
def state80 : List Endpoint := [⟨35, true, (137267/200000)⟩, ⟨34, true, (29301/50000)⟩, ⟨135, true, (754463/1000000)⟩, ⟨147, true, (94299/500000)⟩, ⟨357, false, (277097/500000)⟩, ⟨157, true, (40531/200000)⟩, ⟨17, true, (10891/62500)⟩, ⟨468, true, (33481/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 45, [43, 6, 3], ⟨14, true, (544249/1000000)⟩⟩, ⟨.polynomial 46, [86, 39, 8], ⟨48, true, (221821/500000)⟩⟩, ⟨.polynomial 89, [8, 44, 70], ⟨16, true, (417971/1000000)⟩⟩, ⟨.polynomial 47, [13, 83, 79], ⟨235, true, (193817/500000)⟩⟩, ⟨.polynomial 97, [85, 36, 49], ⟨124, true, (150571/200000)⟩⟩, ⟨.polynomial 91, [25, 84, 44], ⟨249, true, (191697/250000)⟩⟩, ⟨.polynomial 98, [46, 54, 11], ⟨125, true, (300941/500000)⟩⟩, ⟨.polynomial 82, [16, 36, 52], ⟨134, true, (727513/1000000)⟩⟩]
def state81 : List Endpoint := [⟨134, true, (727513/1000000)⟩, ⟨125, true, (300941/500000)⟩, ⟨249, true, (191697/250000)⟩, ⟨124, true, (150571/200000)⟩, ⟨235, true, (193817/500000)⟩, ⟨16, true, (417971/1000000)⟩, ⟨48, true, (221821/500000)⟩, ⟨14, true, (544249/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 108, [17, 55, 27], ⟨347, true, (442099/1000000)⟩⟩, ⟨.polynomial 49, [84, 26, 75], ⟨138, true, (6929/15625)⟩⟩, ⟨.polynomial 51, [29, 17, 74], ⟨478, true, (168601/500000)⟩⟩, ⟨.polynomial 52, [24, 52, 78], ⟨158, true, (490567/1000000)⟩⟩, ⟨.polynomial 53, [98, 14, 38, 8, 74], ⟨123, true, (146589/500000)⟩⟩, ⟨.polynomial 55, [9, 42, 0, 89, 69], ⟨236, true, (100983/500000)⟩⟩, ⟨.polynomial 5, [92, 43, 6, 90, 70], ⟨346, true, (141633/1000000)⟩⟩, ⟨.polynomial 72, [51, 87, 14, 97, 73], ⟨45, true, (124669/500000)⟩⟩]
def state82 : List Endpoint := [⟨45, true, (124669/500000)⟩, ⟨346, true, (141633/1000000)⟩, ⟨236, true, (100983/500000)⟩, ⟨123, true, (146589/500000)⟩, ⟨158, true, (490567/1000000)⟩, ⟨478, true, (168601/500000)⟩, ⟨138, true, (6929/15625)⟩, ⟨347, true, (442099/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 109, [43, 5, 36, 93, 70], ⟨248, true, (189267/1000000)⟩⟩, ⟨.polynomial 110, [98, 56, 11, 36, 50], ⟨469, true, (212639/1000000)⟩⟩, ⟨.polynomial 92, [43, 48, 95, 90, 10], ⟨458, false, (7633/40000)⟩⟩, ⟨.polynomial 7, [56, 68, 102, 14, 80], ⟨129, true, (59153/500000)⟩⟩, ⟨.polynomial 93, [46, 88, 17, 95, 43], ⟨17, true, (10911/62500)⟩⟩, ⟨.polynomial 8, [13, 90, 95, 93, 77], ⟨149, true, (123793/1000000)⟩⟩, ⟨.polynomial 111, [24, 90, 97, 35, 45], ⟨157, true, (101357/500000)⟩⟩, ⟨.polynomial 11, [13, 92, 97, 11, 79], ⟨189, true, (207789/1000000)⟩⟩]
def state83 : List Endpoint := [⟨189, true, (207789/1000000)⟩, ⟨157, true, (101357/500000)⟩, ⟨149, true, (123793/1000000)⟩, ⟨17, true, (10911/62500)⟩, ⟨129, true, (59153/500000)⟩, ⟨458, false, (7633/40000)⟩, ⟨469, true, (212639/1000000)⟩, ⟨248, true, (189267/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨189, true, (207789/1000000)⟩, ⟨157, true, (101357/500000)⟩, ⟨149, true, (123793/1000000)⟩, ⟨17, true, (10911/62500)⟩, ⟨129, true, (59153/500000)⟩, ⟨458, false, (7633/40000)⟩, ⟨469, true, (212639/1000000)⟩, ⟨248, true, (189267/1000000)⟩, ⟨45, true, (124669/500000)⟩, ⟨346, true, (141633/1000000)⟩, ⟨236, true, (100983/500000)⟩, ⟨123, true, (146589/500000)⟩, ⟨478, true, (168601/500000)⟩, ⟨138, true, (6929/15625)⟩, ⟨347, true, (442099/1000000)⟩, ⟨134, true, (727513/1000000)⟩, ⟨125, true, (300941/500000)⟩, ⟨249, true, (191697/250000)⟩, ⟨16, true, (417971/1000000)⟩, ⟨48, true, (221821/500000)⟩, ⟨14, true, (544249/1000000)⟩, ⟨35, true, (137267/200000)⟩, ⟨34, true, (29301/50000)⟩, ⟨135, true, (754463/1000000)⟩, ⟨357, false, (277097/500000)⟩, ⟨468, true, (33481/250000)⟩, ⟨456, false, (144543/1000000)⟩, ⟨56, false, (843/2500)⟩, ⟨579, true, (99223/500000)⟩, ⟨457, true, (139819/1000000)⟩, ⟨479, false, (182909/500000)⟩, ⟨368, true, (26053/200000)⟩, ⟨467, true, (55139/500000)⟩, ⟨247, true, (205207/500000)⟩, ⟨267, true, (4141/20000)⟩, ⟨169, true, (36371/250000)⟩, ⟨567, true, (154613/1000000)⟩, ⟨13, true, (58411/125000)⟩, ⟨136, true, (47033/125000)⟩, ⟨126, false, (1774/3125)⟩, ⟨24, true, (472867/1000000)⟩, ⟨12, true, (141529/1000000)⟩, ⟨26, true, (286867/1000000)⟩, ⟨56, true, (15117/62500)⟩, ⟨135, false, (857163/1000000)⟩, ⟨134, false, (862178578113/1000000000000)⟩, ⟨124, false, (435185672757/500000000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨15, false, (3962664549/6250000000)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (137821421887/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (142837/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 31, 32, 35, 38, 39, 40, 42, 43, 44, 45, 46, 48, 50, 53, 58, 60, 61, 68, 70, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 112, [33, 60, 66, 14, 30], ⟨237, true, (216729/1000000)⟩⟩, ⟨.polynomial 13, [39, 72, 56, 22, 63, 44, 49], ⟨367, true, (191341/1000000)⟩⟩, ⟨.polynomial 99, [71, 20, 61, 44, 18, 74, 48], ⟨56, true, (121859/500000)⟩⟩, ⟨.polynomial 113, [56, 20, 3, 36, 55, 10, 49], ⟨789, true, (40027/200000)⟩⟩, ⟨.polynomial 16, [24, 67, 22, 69, 76, 27, 53], ⟨146, true, (210557/1000000)⟩⟩, ⟨.polynomial 58, [45, 43, 73, 42, 77, 16, 50], ⟨26, true, (36049/125000)⟩⟩, ⟨.polynomial 60, [14, 68, 35, 43, 77, 21, 50], ⟨47, true, (182209/1000000)⟩⟩, ⟨.polynomial 61, [0, 20, 19, 44, 26, 69, 52], ⟨78, true, (32433/100000)⟩⟩]
def state84 : List Endpoint := [⟨78, true, (32433/100000)⟩, ⟨47, true, (182209/1000000)⟩, ⟨26, true, (36049/125000)⟩, ⟨146, true, (210557/1000000)⟩, ⟨789, true, (40027/200000)⟩, ⟨56, true, (121859/500000)⟩, ⟨367, true, (191341/1000000)⟩, ⟨237, true, (216729/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 83, [5, 70, 44, 45, 79, 46, 52], ⟨67, true, (75777/500000)⟩⟩, ⟨.polynomial 103, [49, 47, 29, 19, 50, 18, 55], ⟨36, true, (353743/1000000)⟩⟩, ⟨.polynomial 64, [43, 45, 76, 5, 27, 65, 49], ⟨479, true, (265293/1000000)⟩⟩, ⟨.polynomial 65, [13, 45, 15, 43, 28, 66, 57], ⟨679, true, (12637/100000)⟩⟩, ⟨.polynomial 104, [34, 66, 32, 43, 49, 37, 57], ⟨68, true, (109013/500000)⟩⟩, ⟨.polynomial 67, [53, 65, 33, 79, 54, 2, 59], ⟨79, true, (75909/500000)⟩⟩, ⟨.polynomial 26, [8, 86, 82], ⟨24, true, (59299/125000)⟩⟩, ⟨.polynomial 114, [5, 87, 24], ⟨34, true, (73547/125000)⟩⟩]
def state85 : List Endpoint := [⟨34, true, (73547/125000)⟩, ⟨24, true, (59299/125000)⟩, ⟨79, true, (75909/500000)⟩, ⟨68, true, (109013/500000)⟩, ⟨679, true, (12637/100000)⟩, ⟨479, true, (265293/1000000)⟩, ⟨36, true, (353743/1000000)⟩, ⟨67, true, (75777/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨34, true, (73547/125000)⟩, ⟨24, true, (59299/125000)⟩, ⟨79, true, (75909/500000)⟩, ⟨68, true, (109013/500000)⟩, ⟨679, true, (12637/100000)⟩, ⟨479, true, (265293/1000000)⟩, ⟨36, true, (353743/1000000)⟩, ⟨67, true, (75777/500000)⟩, ⟨78, true, (32433/100000)⟩, ⟨26, true, (36049/125000)⟩, ⟨146, true, (210557/1000000)⟩, ⟨789, true, (40027/200000)⟩, ⟨56, true, (121859/500000)⟩, ⟨367, true, (191341/1000000)⟩, ⟨237, true, (216729/1000000)⟩, ⟨157, true, (101357/500000)⟩, ⟨17, true, (10911/62500)⟩, ⟨458, false, (7633/40000)⟩, ⟨469, true, (212639/1000000)⟩, ⟨346, true, (141633/1000000)⟩, ⟨236, true, (100983/500000)⟩, ⟨478, true, (168601/500000)⟩, ⟨138, true, (6929/15625)⟩, ⟨135, true, (754463/1000000)⟩, ⟨357, false, (277097/500000)⟩, ⟨468, true, (33481/250000)⟩, ⟨456, false, (144543/1000000)⟩, ⟨56, false, (843/2500)⟩, ⟨579, true, (99223/500000)⟩, ⟨457, true, (139819/1000000)⟩, ⟨247, true, (205207/500000)⟩, ⟨267, true, (4141/20000)⟩, ⟨567, true, (154613/1000000)⟩, ⟨136, true, (47033/125000)⟩, ⟨135, false, (857163/1000000)⟩, ⟨59, false, (316993553571/500000000000)⟩, ⟨35, false, (857163/1000000)⟩, ⟨34, false, (98166498343/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 25, 26, 28, 29, 39, 40, 41, 42, 43, 44, 45, 49, 50, 52, 54, 60, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 115, [55, 27, 26], ⟨45, false, (388743/1000000)⟩⟩, ⟨.polynomial 116, [56, 4, 26], ⟨48, true, (8899/20000)⟩⟩, ⟨.polynomial 29, [56, 18, 17], ⟨15, true, (47029/100000)⟩⟩, ⟨.polynomial 85, [19, 10, 44], ⟨16, true, (41913/100000)⟩⟩, ⟨.polynomial 68, [20, 12, 43], ⟨18, true, (295953/500000)⟩⟩, ⟨.polynomial 117, [13, 7, 16], ⟨89, true, (676283/1000000)⟩⟩, ⟨.polynomial 31, [26, 57, 54], ⟨235, true, (193983/500000)⟩⟩, ⟨.polynomial 118, [21, 57, 52], ⟨239, true, (402729/1000000)⟩⟩]
def state86 : List Endpoint := [⟨239, true, (402729/1000000)⟩, ⟨235, true, (193983/500000)⟩, ⟨89, true, (676283/1000000)⟩, ⟨18, true, (295953/500000)⟩, ⟨16, true, (41913/100000)⟩, ⟨15, true, (47029/100000)⟩, ⟨48, true, (8899/20000)⟩, ⟨45, false, (388743/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 100, [38, 58, 13], ⟨249, true, (768707/1000000)⟩⟩, ⟨.polynomial 119, [40, 59, 13], ⟨269, true, (21321/50000)⟩⟩, ⟨.polynomial 80, [29, 43, 20], ⟨134, true, (364227/500000)⟩⟩, ⟨.polynomial 36, [59, 24, 43], ⟨357, true, (219477/500000)⟩⟩, ⟨.polynomial 37, [59, 25, 53], ⟨136, true, (377341/1000000)⟩⟩, ⟨.polynomial 39, [23, 38, 53], ⟨148, true, (437481/1000000)⟩⟩, ⟨.polynomial 40, [11], ⟨13, true, (47029/100000)⟩⟩, ⟨.polynomial 107, [4], ⟨145, false, (135773/500000)⟩⟩]
def state87 : List Endpoint := [⟨145, false, (135773/500000)⟩, ⟨13, true, (47029/100000)⟩, ⟨148, true, (437481/1000000)⟩, ⟨136, true, (377341/1000000)⟩, ⟨357, true, (219477/500000)⟩, ⟨134, true, (364227/500000)⟩, ⟨269, true, (21321/50000)⟩, ⟨249, true, (768707/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 88, [39], ⟨345, false, (245537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 36, 72, 23, 71, 5, 46], ⟨567, true, (155057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [54, 66, 30, 24, 3, 52], ⟨136, false, (23471/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 47, 21, 73, 20, 71, 10], ⟨247, true, (82399/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [55, 48, 22, 74, 75, 64, 38], ⟨467, true, (110549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [45, 3, 34, 69, 70, 64, 42], ⟨468, true, (133979/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 63, 35, 69, 7, 18], ⟨17, true, (176209/1000000)⟩⟩]
def state88 : List Endpoint := [⟨17, true, (176209/1000000)⟩, ⟨468, true, (133979/1000000)⟩, ⟨467, true, (110549/1000000)⟩, ⟨247, true, (82399/200000)⟩, ⟨136, false, (23471/50000)⟩, ⟨567, true, (155057/1000000)⟩, ⟨345, false, (245537/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-59299/125000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-73547/125000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-47029/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-8899/20000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-676283/1000000),[])]
def factor6 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-295953/500000),[])]
def factor7 : Polynomial := [((-611257/1000000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor8 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-193983/500000),[])]
def factor10 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-402729/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-768707/1000000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-6929/15625),[])]
def factor14 : Polynomial := [((-754463/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor15 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-754463/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-364227/500000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-36049/125000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-41913/100000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-377341/1000000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-168601/500000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-176209/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-32433/100000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-82399/200000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-21321/50000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[10]), ((-36087/40000),[])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]),(-1,[3])]
def factor39 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-437481/1000000),[])]
def factor40 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-133979/1000000),[])]
namespace CoordinateRelation41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor42 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-279/1000),[])]
def factor43 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-110549/1000000),[])]
def factor46 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (59299/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((59299/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (73547/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((73547/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (47029/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((47029/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (8899/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((8899/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (676283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((676283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (295953/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((295953/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (388743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((388743/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (193983/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((193983/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (402729/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((402729/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (768707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((768707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (6929/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((6929/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (245537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((245537/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (754463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((754463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (135773/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((135773/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (36049/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((36049/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (41913/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((41913/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (377341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((377341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (168601/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((168601/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (176209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((176209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (32433/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((32433/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (82399/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((82399/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (21321/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((21321/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (7633/40000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((7633/40000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨148, true, (437481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((437481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (133979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((133979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation41.terms (by simpa [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨139, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (110549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((110549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((49097/250000),(55069/200000)), ((88237/250000),(53633/125000)), ((390677/500000),(411489/500000)), ((390677/500000),(411489/500000)), ((390677/500000),(411489/500000)), ((408407/500000),(86439/100000)), ((325429/500000),(36833/50000)), ((518153/1000000),(298443/500000)), ((76117/250000),(86871/250000)), ((583777/1000000),(123613/200000)), ((23859/25000),1), ((61287/200000),(178437/500000)), ((139221/1000000),(9983/50000)), ((185831/200000),1)]

def box0 : Box := [((133589/1000000),(40531/125000)), ((119427/500000),(3049/6250)), ((681409/1000000),(857163/1000000)), ((163481/250000),(857163/1000000)), ((681409/1000000),(857163/1000000)), ((682247/1000000),(436453/500000)), ((67287/125000),(153343/200000)), ((102473/250000),(325617/500000)), ((9187/40000),(219749/500000)), ((58671/125000),(679433/1000000)), ((86087/100000),1), ((104487/500000),(412213/1000000)), ((12573/100000),(85663/250000)), ((16387/20000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(133589/1000000)⟩, ⟨1,1,true,(119427/500000)⟩, ⟨2,3,true,(313693/500000)⟩, ⟨3,0,false,(40531/125000)⟩, ⟨3,5,true,(682247/1000000)⟩, ⟨4,3,true,(163481/250000)⟩, ⟨4,11,false,(412213/1000000)⟩, ⟨5,13,true,(16387/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((133589/1000000),(281/1000)), ((119427/500000),(227217/500000)), ((681409/1000000),(857163/1000000)), ((66629/100000),(857163/1000000)), ((681409/1000000),(857163/1000000)), ((145099/200000),(436453/500000)), ((67287/125000),(153343/200000)), ((102473/250000),(325617/500000)), ((9187/40000),(219749/500000)), ((58671/125000),(679433/1000000)), ((86087/100000),1), ((104487/500000),(412213/1000000)), ((125791/1000000),(115017/500000)), ((55163/62500),1)]
def cutGroup1 : List Cut := [⟨6,0,false,(281/1000)⟩, ⟨6,5,true,(145099/200000)⟩, ⟨7,3,true,(66629/100000)⟩, ⟨8,12,true,(125791/1000000)⟩, ⟨9,1,false,(469197/1000000)⟩, ⟨10,1,false,(227217/500000)⟩, ⟨11,12,false,(115017/500000)⟩, ⟨11,13,true,(55163/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((133589/1000000),(281/1000)), ((119427/500000),(227217/500000)), ((681409/1000000),(214131/250000)), ((671113/1000000),(857163/1000000)), ((357923/500000),(857163/1000000)), ((145099/200000),(436421/500000)), ((67287/125000),(153343/200000)), ((102473/250000),(325617/500000)), ((9187/40000),(219749/500000)), ((58671/125000),(679433/1000000)), ((867649/1000000),1), ((242667/1000000),(412213/1000000)), ((125791/1000000),(115017/500000)), ((55163/62500),1)]
def cutGroup2 : List Cut := [⟨12,2,false,(214131/250000)⟩, ⟨12,10,true,(433789/500000)⟩, ⟨13,10,true,(867649/1000000)⟩, ⟨13,11,true,(242667/1000000)⟩, ⟨14,4,true,(140669/200000)⟩, ⟨15,4,true,(357923/500000)⟩, ⟨16,3,true,(671113/1000000)⟩, ⟨17,5,false,(436421/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((133589/1000000),(281/1000)), ((119427/500000),(227217/500000)), ((681409/1000000),(214131/250000)), ((340203/500000),(857163/1000000)), ((357923/500000),(857163/1000000)), ((145099/200000),(436421/500000)), ((589863/1000000),(153343/200000)), ((222247/500000),(325617/500000)), ((5959/25000),(432679/1000000)), ((241959/500000),(679433/1000000)), ((867649/1000000),1), ((242667/1000000),(412213/1000000)), ((125791/1000000),(115017/500000)), ((55163/62500),1)]
def cutGroup3 : List Cut := [⟨18,7,true,(220759/500000)⟩, ⟨19,6,true,(141741/250000)⟩, ⟨20,6,true,(589863/1000000)⟩, ⟨20,7,true,(222247/500000)⟩, ⟨21,3,true,(340203/500000)⟩, ⟨22,8,true,(5959/25000)⟩, ⟨23,9,true,(241959/500000)⟩, ⟨24,8,false,(432679/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((133589/1000000),(281/1000)), ((119427/500000),(227217/500000)), ((357923/500000),(214131/250000)), ((340203/500000),(857163/1000000)), ((357923/500000),(214131/250000)), ((145099/200000),(436421/500000)), ((74259/125000),(763927/1000000)), ((222247/500000),(629753/1000000)), ((51007/200000),(395367/1000000)), ((241959/500000),(331183/500000)), ((867649/1000000),1), ((242667/1000000),(412213/1000000)), ((125791/1000000),(115017/500000)), ((55163/62500),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(629753/1000000)⟩, ⟨26,8,true,(51007/200000)⟩, ⟨27,6,false,(763927/1000000)⟩, ⟨28,9,false,(331183/500000)⟩, ⟨29,8,false,(395367/1000000)⟩, ⟨30,6,true,(74259/125000)⟩, ⟨31,2,true,(357923/500000)⟩, ⟨31,4,false,(214131/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((38127/250000),(281/1000)), ((119427/500000),(227217/500000)), ((357923/500000),(848657/1000000)), ((340203/500000),(848657/1000000)), ((357923/500000),(848657/1000000)), ((145099/200000),(435673/500000)), ((74259/125000),(763927/1000000)), ((222247/500000),(629753/1000000)), ((51007/200000),(395367/1000000)), ((241959/500000),(331183/500000)), ((36087/40000),1), ((242667/1000000),(412213/1000000)), ((64513/500000),(115017/500000)), ((55163/62500),1)]
def cutGroup5 : List Cut := [⟨32,10,true,(36087/40000)⟩, ⟨33,0,true,(30113/200000)⟩, ⟨34,2,false,(848657/1000000)⟩, ⟨35,4,false,(848657/1000000)⟩, ⟨36,5,false,(435673/500000)⟩, ⟨37,12,true,(64513/500000)⟩, ⟨38,3,false,(848657/1000000)⟩, ⟨0,0,true,(38127/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((40661/250000),(3493/12500)), ((85171/250000),(227217/500000)), ((14573/20000),(848657/1000000)), ((353283/500000),(848657/1000000)), ((357923/500000),(848657/1000000)), ((15091/20000),(435673/500000)), ((74259/125000),(763927/1000000)), ((222247/500000),(629753/1000000)), ((51007/200000),(395367/1000000)), ((241959/500000),(331183/500000)), ((36087/40000),1), ((242667/1000000),(403707/1000000)), ((5249/40000),(115017/500000)), ((55163/62500),1)]
def cutGroup6 : List Cut := [⟨1,0,true,(40661/250000)⟩, ⟨1,1,true,(85171/250000)⟩, ⟨1,3,true,(353283/500000)⟩, ⟨4,11,false,(403707/1000000)⟩, ⟨6,0,false,(3493/12500)⟩, ⟨6,5,true,(15091/20000)⟩, ⟨8,12,true,(5249/40000)⟩, ⟨9,2,true,(14573/20000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((40661/250000),(3493/12500)), ((85171/250000),(55741/125000)), ((743413/1000000),(846533/1000000)), ((353283/500000),(848657/1000000)), ((358113/500000),(848657/1000000)), ((15091/20000),(435673/500000)), ((74259/125000),(763927/1000000)), ((222247/500000),(629753/1000000)), ((51007/200000),(395367/1000000)), ((241959/500000),(331183/500000)), ((926367/1000000),1), ((29577/100000),(403707/1000000)), ((5249/40000),(105893/500000)), ((56019/62500),1)]
def cutGroup7 : List Cut := [⟨10,1,false,(55741/125000)⟩, ⟨10,2,true,(743413/1000000)⟩, ⟨11,12,false,(105893/500000)⟩, ⟨11,13,true,(56019/62500)⟩, ⟨12,2,false,(846533/1000000)⟩, ⟨12,10,true,(926367/1000000)⟩, ⟨13,11,true,(29577/100000)⟩, ⟨14,4,true,(358113/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((40661/250000),(3493/12500)), ((85171/250000),(55741/125000)), ((743413/1000000),(846533/1000000)), ((361137/500000),(848657/1000000)), ((724513/1000000),(848657/1000000)), ((15091/20000),(870371/1000000)), ((311521/500000),(378837/500000)), ((245441/500000),(629753/1000000)), ((51007/200000),(395367/1000000)), ((241959/500000),(331183/500000)), ((926367/1000000),1), ((29577/100000),(403707/1000000)), ((5249/40000),(105893/500000)), ((112761/125000),1)]
def cutGroup8 : List Cut := [⟨15,4,true,(724513/1000000)⟩, ⟨39,3,true,(361137/500000)⟩, ⟨17,5,false,(870371/1000000)⟩, ⟨17,13,true,(112761/125000)⟩, ⟨18,7,true,(447449/1000000)⟩, ⟨40,6,false,(378837/500000)⟩, ⟨20,6,true,(311521/500000)⟩, ⟨20,7,true,(245441/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((40661/250000),(3493/12500)), ((85171/250000),(55741/125000)), ((743413/1000000),(846533/1000000)), ((748411/1000000),(848657/1000000)), ((724513/1000000),(848657/1000000)), ((15091/20000),(870371/1000000)), ((311521/500000),(377423/500000)), ((245441/500000),(617721/1000000)), ((289981/1000000),(390107/1000000)), ((523867/1000000),(331183/500000)), ((926367/1000000),1), ((29577/100000),(24751/62500)), ((5249/40000),(105893/500000)), ((112761/125000),1)]
def cutGroup9 : List Cut := [⟨21,3,true,(748411/1000000)⟩, ⟨21,8,false,(390107/1000000)⟩, ⟨21,11,false,(24751/62500)⟩, ⟨23,9,true,(20837/40000)⟩, ⟨24,9,true,(523867/1000000)⟩, ⟨25,7,false,(617721/1000000)⟩, ⟨26,8,true,(289981/1000000)⟩, ⟨27,6,false,(377423/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((183849/1000000),(3493/12500)), ((85171/250000),(55741/125000)), ((743413/1000000),(831793/1000000)), ((748411/1000000),(848657/1000000)), ((724513/1000000),(831793/1000000)), ((15091/20000),(867251/1000000)), ((159429/250000),(377423/500000)), ((245441/500000),(617721/1000000)), ((289981/1000000),(189093/500000)), ((523867/1000000),(319909/500000)), ((926367/1000000),1), ((29577/100000),(24751/62500)), ((5249/40000),(105893/500000)), ((112761/125000),1)]
def cutGroup10 : List Cut := [⟨28,9,false,(319909/500000)⟩, ⟨29,8,false,(189093/500000)⟩, ⟨30,6,true,(159429/250000)⟩, ⟨31,4,false,(846533/1000000)⟩, ⟨33,0,true,(183849/1000000)⟩, ⟨34,2,false,(831793/1000000)⟩, ⟨35,4,false,(831793/1000000)⟩, ⟨36,5,false,(867251/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((189367/1000000),(3493/12500)), ((88237/250000),(55741/125000)), ((748411/1000000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((18869/25000),(867251/1000000)), ((159429/250000),(377423/500000)), ((245441/500000),(617721/1000000)), ((289981/1000000),(189093/500000)), ((523867/1000000),(319909/500000)), ((926367/1000000),1), ((29577/100000),(386843/1000000)), ((136083/1000000),(105893/500000)), ((112761/125000),1)]
def cutGroup11 : List Cut := [⟨37,12,true,(136083/1000000)⟩, ⟨38,3,false,(831793/1000000)⟩, ⟨38,4,true,(748411/1000000)⟩, ⟨41,2,true,(748411/1000000)⟩, ⟨0,0,true,(189367/1000000)⟩, ⟨1,1,true,(88237/250000)⟩, ⟨3,5,true,(18869/25000)⟩, ⟨4,11,false,(386843/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((189367/1000000),(55069/200000)), ((88237/250000),(53633/125000)), ((755677/1000000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((781273/1000000),(867251/1000000)), ((159429/250000),(377423/500000)), ((245441/500000),(617721/1000000)), ((289981/1000000),(189093/500000)), ((523867/1000000),(319909/500000)), ((926367/1000000),1), ((29577/100000),(386843/1000000)), ((137191/1000000),(51673/250000)), ((14229/15625),1)]
def cutGroup12 : List Cut := [⟨6,0,false,(55069/200000)⟩, ⟨6,5,true,(781273/1000000)⟩, ⟨8,12,true,(137191/1000000)⟩, ⟨9,1,false,(443827/1000000)⟩, ⟨10,1,false,(53633/125000)⟩, ⟨10,2,true,(755677/1000000)⟩, ⟨11,12,false,(51673/250000)⟩, ⟨11,13,true,(14229/15625)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((189367/1000000),(55069/200000)), ((88237/250000),(53633/125000)), ((755677/1000000),(1653/2000)), ((748411/1000000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((781273/1000000),(866111/1000000)), ((25647/40000),(46561/62500)), ((245441/500000),(617721/1000000)), ((289981/1000000),(189093/500000)), ((523867/1000000),(319909/500000)), ((23859/25000),1), ((61287/200000),(386843/1000000)), ((137191/1000000),(51673/250000)), ((185831/200000),1)]
def cutGroup13 : List Cut := [⟨12,2,false,(1653/2000)⟩, ⟨12,10,true,(23859/25000)⟩, ⟨13,11,true,(61287/200000)⟩, ⟨42,13,true,(923459/1000000)⟩, ⟨17,5,false,(866111/1000000)⟩, ⟨17,13,true,(185831/200000)⟩, ⟨40,6,false,(46561/62500)⟩, ⟨20,6,true,(25647/40000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((189367/1000000),(55069/200000)), ((88237/250000),(53633/125000)), ((755677/1000000),(1653/2000)), ((390677/500000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((781273/1000000),(866111/1000000)), ((25647/40000),(46561/62500)), ((518153/1000000),(607141/1000000)), ((289981/1000000),(358149/1000000)), ((136911/250000),(319909/500000)), ((23859/25000),1), ((61287/200000),(178437/500000)), ((137191/1000000),(51673/250000)), ((185831/200000),1)]
def cutGroup14 : List Cut := [⟨20,7,true,(102081/200000)⟩, ⟨21,3,true,(390677/500000)⟩, ⟨21,8,false,(358149/1000000)⟩, ⟨21,11,false,(178437/500000)⟩, ⟨43,9,true,(534061/1000000)⟩, ⟨44,7,true,(518153/1000000)⟩, ⟨45,7,false,(607141/1000000)⟩, ⟨23,9,true,(136911/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((189367/1000000),(55069/200000)), ((88237/250000),(53633/125000)), ((755677/1000000),(1653/2000)), ((390677/500000),(831793/1000000)), ((748411/1000000),(831793/1000000)), ((408407/500000),(866111/1000000)), ((325429/500000),(36833/50000)), ((518153/1000000),(298443/500000)), ((76117/250000),(86871/250000)), ((583777/1000000),(319909/500000)), ((23859/25000),1), ((61287/200000),(178437/500000)), ((137191/1000000),(9983/50000)), ((185831/200000),1)]
def cutGroup15 : List Cut := [⟨24,8,false,(86871/250000)⟩, ⟨24,9,true,(583777/1000000)⟩, ⟨25,7,false,(298443/500000)⟩, ⟨46,6,true,(325429/500000)⟩, ⟨26,8,true,(76117/250000)⟩, ⟨26,12,false,(9983/50000)⟩, ⟨27,6,false,(36833/50000)⟩, ⟨28,5,true,(408407/500000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def box16 : Box := [((49097/250000),(55069/200000)), ((88237/250000),(53633/125000)), ((755677/1000000),(411489/500000)), ((390677/500000),(411489/500000)), ((748411/1000000),(411489/500000)), ((408407/500000),(86439/100000)), ((325429/500000),(36833/50000)), ((518153/1000000),(298443/500000)), ((76117/250000),(86871/250000)), ((583777/1000000),(123613/200000)), ((23859/25000),1), ((61287/200000),(178437/500000)), ((139221/1000000),(9983/50000)), ((185831/200000),1)]
def cutGroup16 : List Cut := [⟨28,9,false,(123613/200000)⟩, ⟨31,4,false,(1653/2000)⟩, ⟨33,0,true,(49097/250000)⟩, ⟨34,2,false,(411489/500000)⟩, ⟨35,4,false,(411489/500000)⟩, ⟨36,5,false,(86439/100000)⟩, ⟨37,12,true,(139221/1000000)⟩, ⟨38,3,false,(411489/500000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some box16 := by
  decide +kernel

def cutGroup17 : List Cut := [⟨38,4,true,(390677/500000)⟩, ⟨41,2,true,(390677/500000)⟩]
theorem cutCheck17 : refineBox coordinateFactors box16 cutGroup17 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck16
  have hbox := refineBox_sound hbox hf cutCheck17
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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  exact coordinate_bounds p hbox hs hstate88


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-184464749021/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-81207079597/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-29534573657/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9033464823/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-19100169683/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-127778784731/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-100871310777/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-8923634893/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-20301335423/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-162473687441/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-82913672573/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-43387/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9327951723/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-28391154447/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-6155313383/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-34511012423/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-2477841123/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (7,8,9)) (sg := true) (ps := [6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 true
          [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((66428791503/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨589, false, (97354209459/200000000000)⟩, ⟨489, false, (452708651077/1000000000000)⟩, ⟨148, false, (3240206523/6250000000)⟩, ⟨147, false, (16750273199/62500000000)⟩, ⟨138, false, (58480042917/125000000000)⟩, ⟨136, false, (53734072341/125000000000)⟩, ⟨357, false, (51851/100000)⟩, ⟨135, false, (411489/500000)⟩, ⟨134, false, (104004071019/125000000000)⟩, ⟨235, false, (47003/100000)⟩, ⟨15, false, (137437737489/250000000000)⟩, ⟨24, false, (63789325689/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (6155313383/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65746302033/125000000000)⟩, ⟨468, true, (2494251739/25000000000)⟩, ⟨148, true, (2653/6250)⟩, ⟨145, true, (20995928981/125000000000)⟩, ⟨378, true, (27800724213/125000000000)⟩, ⟨367, true, (69998647391/500000000000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (390677/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (19690780003/25000000000)⟩, ⟨345, true, (88511/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (175719004621/250000000000)⟩, ⟨249, true, (11089590189/15625000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5009996191/6250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (27223479761/50000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (541469/1000000)⟩, ⟨45, true, (136982544463/500000000000)⟩, ⟨35, true, (390677/500000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (97354209459/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((97354209459/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (452708651077/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((452708651077/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (3240206523/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((3240206523/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (16750273199/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((16750273199/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (58480042917/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((58480042917/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (53734072341/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((53734072341/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (51851/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((51851/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (411489/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((411489/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (104004071019/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((104004071019/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (47003/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((47003/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (137437737489/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((137437737489/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (63789325689/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((63789325689/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (6155313383/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-6155313383/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (65746302033/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-65746302033/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,8) true (2494251739/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 8 false
              [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10])] ((-2494251739/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,8) true (2653/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-2653/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (20995928981/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-20995928981/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,7,8) false (27800724213/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-27800724213/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,7) true (69998647391/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 7 false
              [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((-69998647391/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (390677/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-390677/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (19690780003/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-19690780003/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (88511/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-88511/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (175719004621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-175719004621/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (11089590189/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-11089590189/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5009996191/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5009996191/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (27223479761/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-27223479761/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (541469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-541469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (136982544463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-136982544463/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (390677/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-390677/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(1,[134, 169]), (-1,[136, 149]), (-1,[139, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(-1,[146, 178]), (-1,[147, 168]), (1,[148, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,4,5,8,9⟩
def clause : Clause := [[(-1,[456, 689]), (1,[468, 569]), (-1,[469, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (-1,[468, 169]), (1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 22, 14], ⟨136, true, (325997/1000000)⟩⟩, ⟨.polynomial 1, [25, 22, 14], ⟨138, true, (81681/200000)⟩⟩, ⟨.polynomial 2, [3, 20, 14], ⟨469, false, (259939/1000000)⟩⟩, ⟨.polynomial 3, [3, 18, 15], ⟨569, false, (295287/1000000)⟩⟩, ⟨.polynomial 4, [33, 2, 31, 30, 12], ⟨358, true, (174227/1000000)⟩⟩, ⟨.polynomial 5, [45, 38, 43, 40, 16], ⟨456, true, (25193/250000)⟩⟩, ⟨.polynomial 6, [45, 39, 44, 40, 17], ⟨146, true, (244761/1000000)⟩⟩, ⟨.polynomial 7, [45, 39, 44, 40, 18], ⟨469, true, (114283/500000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (114283/500000)⟩, ⟨146, true, (244761/1000000)⟩, ⟨456, true, (25193/250000)⟩, ⟨358, true, (174227/1000000)⟩, ⟨569, false, (295287/1000000)⟩, ⟨469, false, (259939/1000000)⟩, ⟨138, true, (81681/200000)⟩, ⟨136, true, (325997/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [18, 14, 44, 34, 49], ⟨157, false, (135909/500000)⟩⟩, ⟨.polynomial 9, [40, 34, 39, 35, 18], ⟨156, true, (293669/1000000)⟩⟩, ⟨.polynomial 10, [35, 27, 5, 0, 17], ⟨568, true, (121607/1000000)⟩⟩, ⟨.polynomial 11, [37, 4, 10, 31, 19], ⟨156, true, (295663/1000000)⟩⟩, ⟨.polynomial 12, [40, 28, 35, 32, 19], ⟨149, true, (36487/250000)⟩⟩, ⟨.polynomial 13, [41, 27, 37, 6, 16], ⟨136, true, (358249/1000000)⟩⟩, ⟨.polynomial 14, [0, 1, 37, 7, 22], ⟨169, true, (28983/200000)⟩⟩, ⟨.polynomial 15, [43, 28, 39, 34, 19], ⟨147, true, (4819/20000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (4819/20000)⟩, ⟨169, true, (28983/200000)⟩, ⟨136, true, (358249/1000000)⟩, ⟨149, true, (36487/250000)⟩, ⟨156, true, (295663/1000000)⟩, ⟨568, true, (121607/1000000)⟩, ⟨156, true, (293669/1000000)⟩, ⟨157, false, (135909/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def kept2 : List Endpoint := [⟨147, true, (4819/20000)⟩, ⟨169, true, (28983/200000)⟩, ⟨156, true, (295663/1000000)⟩, ⟨568, true, (121607/1000000)⟩, ⟨157, false, (135909/500000)⟩, ⟨469, true, (114283/500000)⟩, ⟨146, true, (244761/1000000)⟩, ⟨456, true, (25193/250000)⟩, ⟨569, false, (295287/1000000)⟩, ⟨469, false, (259939/1000000)⟩, ⟨148, false, (3240206523/6250000000)⟩, ⟨136, false, (53734072341/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (390677/500000)⟩]
theorem retainChecked2 : references state1 [0, 1, 4, 5, 7, 8, 9, 10, 12, 13, 18, 21, 28, 29, 40, 42] = some kept2 := by decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 4, 14, 2, 15], ⟨167, false, (57177/500000)⟩⟩, ⟨.polynomial 17, [11, 0, 7, 14, 1], ⟨168, false, (18947/125000)⟩⟩, ⟨.polynomial 18, [9, 14, 7, 5, 10], ⟨468, true, (125867/1000000)⟩⟩, ⟨.polynomial 19, [9, 15, 0, 4, 1], ⟨469, true, (270509/1000000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (270509/1000000)⟩, ⟨468, true, (125867/1000000)⟩, ⟨168, false, (18947/125000)⟩, ⟨167, false, (57177/500000)⟩] ++ kept2
theorem checked2 : replayWithCorners facts clauses kept2 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hkept2 := retain_endpoints hstate1 retainChecked2
  have hstate2 := replayWithCorners_sound hs hx hr hkept2 checked2
  exact false_of_endpoints (index := areaIndex (4,6,9))
    (l := 0) (u := 13) (low := (270509/1000000)) (high := (259939/1000000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpmppmpppmm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmpppmmp
