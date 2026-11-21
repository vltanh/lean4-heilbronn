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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpppmmpp

/-! The scalar contradiction of the RE/HA route Rmmmppmpppmmppl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmppl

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

def splitBox : Box := [((31/251),(429587/1000000)), ((31/251),(422619/1000000)), ((579659/1000000),(220/251)), ((281869/500000),(220/251)), ((23177/40000),(220/251)), ((570413/1000000),(220/251)), ((115879/250000),(156699/200000)), ((339831/1000000),(1026577/2000000)), ((43301/200000),(134121/250000)), ((172101/500000),(344091/500000)), ((415689/500000),1), ((31/251),(218131/500000)), ((31/251),(42093/100000)), ((163501/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: Bracket.fact (6,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (6,8,9) true hPRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-7558228105223/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-912048218437/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-144573727293/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4389227967597/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((94945301/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3338944357/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4416518717731/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2972547430393/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-531366821/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3983642818637/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-10753491353/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-841556163/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-536552814443/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((28231331875131/502000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25692738503/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((3109765228937/5020000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨189, false, (15504359696659/25100000000000)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨136, false, (239049053907993/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12849086487/31500500000)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (3109765228937/5020000000000)⟩, ⟨89, false, (220/251)⟩, ⟨68, false, (195670827/502000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (3119491168937/5020000000000)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (155017050283397/251000000000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (464439622609/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (15504359696659/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((15504359696659/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51742616447/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51742616447/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (77974350929579/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((77974350929579/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (239049053907993/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((239049053907993/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (12849086487/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((12849086487/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25897277311/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25897277311/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (3109765228937/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((3109765228937/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (195670827/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((195670827/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25897277311/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25897277311/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (3119491168937/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((3119491168937/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (5524033113/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((5524033113/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (155017050283397/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((155017050283397/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (155233058283397/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((155233058283397/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (464439622609/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-464439622609/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,7,8,9⟩
def clause : Clause := [[(-1,[247, 289]), (-1,[248, 279]), (1,[249, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 5 2 7 8 9
def clause : Clause := [[(-1,[278, 459]), (-1,[789, 245]), (1,[289, 457]), (-1,[279, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 2 4 7 9
def clause : Clause := [[(-1,[247, 689]), (1,[479, 268]), (-1,[279, 468]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (-1,[689]), (-1,[679]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(-1,[45, 178]), (-1,[458, 17]), (1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,5,7,8,9⟩
def clause : Clause := [[(1,[457, 489]), (-1,[458, 479]), (-1,[459, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    signed_clause hs C112.terms (by simpa [C112.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 55, 25], ⟨278, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [36, 34, 32], ⟨158, true, (418219/1000000)⟩⟩, ⟨.polynomial 2, [90, 80, 87, 85, 25], ⟨13, true, (118509/1000000)⟩⟩, ⟨.polynomial 3, [91, 78, 89, 85, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [92, 68, 89, 71, 28], ⟨123, true, (14793/125000)⟩⟩, ⟨.polynomial 5, [92, 61, 90, 65, 16], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [70, 61, 68, 62, 16], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [69, 61, 68, 62, 17], ⟨278, true, (230777/1000000)⟩⟩]
def state0 : List Endpoint := [⟨278, true, (230777/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨123, true, (14793/125000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (118509/1000000)⟩, ⟨158, true, (418219/1000000)⟩, ⟨278, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 56, 5, 57, 13], ⟨36, true, (58371/250000)⟩⟩, ⟨.polynomial 9, [4, 60, 75, 61, 12], ⟨234, true, (60797/500000)⟩⟩, ⟨.polynomial 10, [63, 58, 62, 59, 15], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [64, 57, 62, 61, 17], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [93, 75, 92, 76, 36], ⟨146, true, (146313/1000000)⟩⟩, ⟨.polynomial 13, [3, 52, 77, 64, 19], ⟨248, true, (112341/1000000)⟩⟩, ⟨.polynomial 14, [0, 54, 74, 55, 26], ⟨489, true, (121053/1000000)⟩⟩, ⟨.polynomial 15, [67, 49, 60, 57, 20], ⟨149, true, (2259/20000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨489, true, (121053/1000000)⟩, ⟨248, true, (112341/1000000)⟩, ⟨146, true, (146313/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (60797/500000)⟩, ⟨36, true, (58371/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 48, 63, 3, 20], ⟨147, true, (10257/62500)⟩⟩, ⟨.polynomial 17, [94, 65, 91, 66, 38], ⟨156, true, (118369/500000)⟩⟩, ⟨.polynomial 18, [95, 62, 87, 67, 39], ⟨569, true, (118369/1000000)⟩⟩, ⟨.polynomial 19, [93, 45, 88, 50, 33], ⟨169, true, (26627/200000)⟩⟩, ⟨.polynomial 20, [16, 63, 88, 86, 27], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 21, [93, 47, 89, 52, 21], ⟨68, true, (36623/250000)⟩⟩, ⟨.polynomial 22, [16, 51, 93, 76, 35], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 23, [17, 48, 91, 78, 30], ⟨79, true, (53249/500000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨68, true, (36623/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨169, true, (26627/200000)⟩, ⟨569, true, (118369/1000000)⟩, ⟨156, true, (118369/500000)⟩, ⟨147, true, (10257/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 49, 79, 9, 31], ⟨479, true, (233753/1000000)⟩⟩, ⟨.polynomial 25, [7, 113, 73, 111, 74, 110, 30], ⟨26, true, (30949/250000)⟩⟩, ⟨.polynomial 26, [88, 69, 1, 92, 81, 77, 36], ⟨378, true, (123479/1000000)⟩⟩, ⟨.polynomial 27, [19, 67, 52, 92, 82, 68, 34], ⟨457, true, (123163/1000000)⟩⟩, ⟨.polynomial 28, [53, 91, 82, 66, 83, 65, 27], ⟨469, true, (196509/1000000)⟩⟩, ⟨.polynomial 29, [112, 61, 78, 102, 106, 76, 50], ⟨157, true, (226131/1000000)⟩⟩, ⟨.polynomial 30, [107, 60, 100, 28, 106, 61, 45], ⟨567, true, (48799/500000)⟩⟩, ⟨.polynomial 31, [89, 60, 86, 29, 88, 61, 40], ⟨579, true, (110431/1000000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (110431/1000000)⟩, ⟨567, true, (48799/500000)⟩, ⟨157, true, (226131/1000000)⟩, ⟨469, true, (196509/1000000)⟩, ⟨457, true, (123163/1000000)⟩, ⟨378, true, (123479/1000000)⟩, ⟨26, true, (30949/250000)⟩, ⟨479, true, (233753/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (110431/1000000)⟩, ⟨567, true, (48799/500000)⟩, ⟨157, true, (226131/1000000)⟩, ⟨469, true, (196509/1000000)⟩, ⟨457, true, (123163/1000000)⟩, ⟨378, true, (123479/1000000)⟩, ⟨26, true, (30949/250000)⟩, ⟨79, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨68, true, (36623/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨169, true, (26627/200000)⟩, ⟨569, true, (118369/1000000)⟩, ⟨147, true, (10257/62500)⟩, ⟨149, true, (2259/20000)⟩, ⟨146, true, (146313/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (58371/250000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (15504359696659/25100000000000)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨136, false, (239049053907993/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12849086487/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (3109765228937/5020000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (3119491168937/5020000000000)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (155017050283397/251000000000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 23, 25, 26, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 68, 69, 70, 72, 73, 74, 76, 79, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 94, 95, 96, 98, 100, 102, 103, 105, 106, 107, 108, 111, 112, 115, 116, 117, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 46, 65, 75, 20, 47, 34], ⟨267, true, (11943/125000)⟩⟩, ⟨.polynomial 33, [84, 48, 17, 76, 11, 2, 37], ⟨367, true, (97479/1000000)⟩⟩, ⟨.polynomial 34, [16, 1, 10, 56, 71, 52, 34], ⟨679, true, (3039/31250)⟩⟩, ⟨.polynomial 35, [67, 53, 60, 1, 64, 57, 31], ⟨567, true, (25119/250000)⟩⟩, ⟨.polynomial 36, [74, 49, 70, 57, 73, 51, 34], ⟨479, true, (60761/250000)⟩⟩, ⟨.polynomial 37, [11, 87, 76], ⟨24, true, (77449/250000)⟩⟩, ⟨.polynomial 38, [87, 86, 10], ⟨45, true, (309163/1000000)⟩⟩, ⟨.polynomial 39, [88, 84, 20], ⟨14, true, (10941/31250)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (10941/31250)⟩, ⟨45, true, (309163/1000000)⟩, ⟨24, true, (77449/250000)⟩, ⟨479, true, (60761/250000)⟩, ⟨567, true, (25119/250000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (97479/1000000)⟩, ⟨267, true, (11943/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [90, 17, 61], ⟨48, true, (83123/250000)⟩⟩, ⟨.polynomial 41, [89, 84, 5], ⟨56, true, (71619/250000)⟩⟩, ⟨.polynomial 42, [81, 9, 64], ⟨247, true, (35193/125000)⟩⟩, ⟨.polynomial 43, [82, 42, 14], ⟨269, false, (293493/500000)⟩⟩, ⟨.polynomial 44, [43, 78, 7], ⟨247, false, (540451/1000000)⟩⟩, ⟨.polynomial 45, [80, 79, 13], ⟨259, true, (296431/1000000)⟩⟩, ⟨.polynomial 46, [31, 12, 68], ⟨347, true, (303429/1000000)⟩⟩, ⟨.polynomial 47, [42, 74, 17], ⟨357, false, (139341/250000)⟩⟩]
def state5 : List Endpoint := [⟨357, false, (139341/250000)⟩, ⟨347, true, (303429/1000000)⟩, ⟨259, true, (296431/1000000)⟩, ⟨247, false, (540451/1000000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (35193/125000)⟩, ⟨56, true, (71619/250000)⟩, ⟨48, true, (83123/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [76, 74, 28], ⟨359, true, (304369/1000000)⟩⟩, ⟨.polynomial 49, [76, 15, 67], ⟨136, true, (283479/1000000)⟩⟩, ⟨.polynomial 50, [77, 23, 66], ⟨138, true, (309479/1000000)⟩⟩, ⟨.polynomial 51, [34, 72, 68], ⟨148, true, (332313/1000000)⟩⟩, ⟨.polynomial 52, [69, 31, 65], ⟨189, true, (63827/200000)⟩⟩, ⟨.polynomial 53, [68, 18, 66], ⟨789, true, (17703/62500)⟩⟩, ⟨.polynomial 54, [100, 48], ⟨13, true, (149129/1000000)⟩⟩, ⟨.polynomial 55, [15, 63], ⟨15, true, (137439/1000000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (137439/1000000)⟩, ⟨13, true, (149129/1000000)⟩, ⟨789, true, (17703/62500)⟩, ⟨189, true, (63827/200000)⟩, ⟨148, true, (332313/1000000)⟩, ⟨138, true, (309479/1000000)⟩, ⟨136, true, (283479/1000000)⟩, ⟨359, true, (304369/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [76, 11], ⟨248, true, (32901/250000)⟩⟩, ⟨.polynomial 57, [5, 47], ⟨489, true, (131657/1000000)⟩⟩, ⟨.polynomial 58, [89], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 59, [88], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [72, 99, 110, 34, 20, 100], ⟨146, true, (157007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [72, 96, 109, 113, 73, 62], ⟨247, false, (13151/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [72, 90, 20, 48, 6, 91], ⟨156, true, (241411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [73, 91, 21, 49, 110, 47], ⟨568, true, (110553/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (110553/1000000)⟩, ⟨156, true, (241411/1000000)⟩, ⟨247, false, (13151/25000)⟩, ⟨146, true, (157007/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (131657/1000000)⟩, ⟨248, true, (32901/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [72, 36, 112, 113, 23, 111], ⟨78, true, (153623/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 1, 42, 23, 109, 84, 12], ⟨169, true, (16691/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 12, 41, 1, 27, 90, 89], ⟨457, true, (32571/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 48, 54, 24, 108, 97, 16], ⟨378, true, (20317/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 49, 55, 25, 22, 91, 87], ⟨579, true, (131089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [7, 91, 36, 108, 23, 92, 0], ⟨569, true, (67849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [69, 33, 104, 27, 110, 46], ⟨127, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [70, 34, 105, 28, 14, 104], ⟨278, true, (236887/1000000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (236887/1000000)⟩, ⟨127, true, (21569/200000)⟩, ⟨569, true, (67849/500000)⟩, ⟨579, true, (131089/1000000)⟩, ⟨378, true, (20317/125000)⟩, ⟨457, true, (32571/200000)⟩, ⟨169, true, (16691/100000)⟩, ⟨78, true, (153623/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨278, true, (236887/1000000)⟩, ⟨127, true, (21569/200000)⟩, ⟨569, true, (67849/500000)⟩, ⟨378, true, (20317/125000)⟩, ⟨457, true, (32571/200000)⟩, ⟨169, true, (16691/100000)⟩, ⟨78, true, (153623/1000000)⟩, ⟨568, true, (110553/1000000)⟩, ⟨156, true, (241411/1000000)⟩, ⟨146, true, (157007/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (131657/1000000)⟩, ⟨248, true, (32901/250000)⟩, ⟨15, true, (137439/1000000)⟩, ⟨13, true, (149129/1000000)⟩, ⟨789, true, (17703/62500)⟩, ⟨136, true, (283479/1000000)⟩, ⟨359, true, (304369/1000000)⟩, ⟨357, false, (139341/250000)⟩, ⟨347, true, (303429/1000000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (35193/125000)⟩, ⟨56, true, (71619/250000)⟩, ⟨24, true, (77449/250000)⟩, ⟨479, true, (60761/250000)⟩, ⟨567, true, (25119/250000)⟩, ⟨679, true, (3039/31250)⟩, ⟨367, true, (97479/1000000)⟩, ⟨267, true, (11943/125000)⟩, ⟨157, true, (226131/1000000)⟩, ⟨147, true, (10257/62500)⟩, ⟨346, true, (2259/20000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨136, false, (239049053907993/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12849086487/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 28, 29, 30, 34, 35, 36, 37, 38, 39, 42, 53, 57, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 108, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [42, 25, 69, 22, 40, 12], ⟨789, false, (487981/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [22, 28, 70, 30, 85, 79, 78], ⟨17, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [42, 18, 71, 2, 35, 77], ⟨79, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [43, 19, 72, 3, 16, 45], ⟨247, false, (486283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 13, 21, 36, 89, 28, 88], ⟨26, true, (40779/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [44, 14, 22, 37, 15, 16], ⟨456, false, (207033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [45, 37, 70, 26, 16, 17], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 15, 24, 72, 90, 22], ⟨36, true, (240279/1000000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (240279/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (207033/1000000)⟩, ⟨26, true, (40779/250000)⟩, ⟨247, false, (486283/1000000)⟩, ⟨79, true, (106999/1000000)⟩, ⟨17, true, (122469/1000000)⟩, ⟨789, false, (487981/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [46, 16, 25, 73, 59, 22], ⟨56, false, (485433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [47, 17, 26, 74, 77, 76], ⟨346, true, (113581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [29, 36, 38, 75, 76, 72, 69], ⟨468, true, (24807/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [48, 68, 39, 75, 78, 20], ⟨147, true, (831/5000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [49, 69, 40, 76, 30, 70, 14], ⟨579, true, (71309/500000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 0,8, false⟩, [12, 66, 40, 67, 19, 88], ⟨68, true, (161541/1000000)⟩⟩, ⟨.polynomial 60, [90, 42], ⟨35, true, (697329/1000000)⟩⟩, ⟨.polynomial 61, [75, 42], ⟨249, true, (348549/500000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (348549/500000)⟩, ⟨35, true, (697329/1000000)⟩, ⟨68, true, (161541/1000000)⟩, ⟨579, true, (71309/500000)⟩, ⟨147, true, (831/5000)⟩, ⟨468, true, (24807/200000)⟩, ⟨346, true, (113581/1000000)⟩, ⟨56, false, (485433/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [45, 70], ⟨289, true, (347697/500000)⟩⟩, ⟨.polynomial 63, [43, 74], ⟨135, true, (350163/500000)⟩⟩, ⟨.polynomial 64, [13, 100, 90], ⟨24, true, (87279/250000)⟩⟩, ⟨.polynomial 65, [11, 101, 9], ⟨34, true, (22343/50000)⟩⟩, ⟨.polynomial 66, [101, 100, 24], ⟨45, true, (69771/200000)⟩⟩, ⟨.polynomial 67, [103, 7, 10], ⟨48, true, (23661/62500)⟩⟩, ⟨.polynomial 68, [103, 19, 47], ⟨49, true, (443043/1000000)⟩⟩, ⟨.polynomial 69, [21, 99, 80], ⟨16, true, (308469/1000000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (308469/1000000)⟩, ⟨49, true, (443043/1000000)⟩, ⟨48, true, (23661/62500)⟩, ⟨45, true, (69771/200000)⟩, ⟨34, true, (22343/50000)⟩, ⟨24, true, (87279/250000)⟩, ⟨135, true, (350163/500000)⟩, ⟨289, true, (347697/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 70, [22, 30, 79], ⟨18, true, (92273/250000)⟩⟩, ⟨.polynomial 71, [95, 94, 12], ⟨259, true, (164309/500000)⟩⟩, ⟨.polynomial 72, [27, 26, 81], ⟨128, true, (109433/250000)⟩⟩, ⟨.polynomial 73, [92, 90, 29], ⟨359, true, (160849/500000)⟩⟩, ⟨.polynomial 74, [92, 31, 83], ⟨138, true, (43567/125000)⟩⟩, ⟨.polynomial 75, [89, 18, 83], ⟨478, true, (62007/200000)⟩⟩, ⟨.polynomial 76, [56, 37, 84], ⟨578, true, (304029/1000000)⟩⟩, ⟨.polynomial 77, [87, 36, 84], ⟨189, true, (35291/100000)⟩⟩]
def state12 : List Endpoint := [⟨189, true, (35291/100000)⟩, ⟨578, true, (304029/1000000)⟩, ⟨478, true, (62007/200000)⟩, ⟨138, true, (43567/125000)⟩, ⟨359, true, (160849/500000)⟩, ⟨128, true, (109433/250000)⟩, ⟨259, true, (164309/500000)⟩, ⟨18, true, (92273/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨189, true, (35291/100000)⟩, ⟨578, true, (304029/1000000)⟩, ⟨478, true, (62007/200000)⟩, ⟨138, true, (43567/125000)⟩, ⟨359, true, (160849/500000)⟩, ⟨128, true, (109433/250000)⟩, ⟨259, true, (164309/500000)⟩, ⟨18, true, (92273/250000)⟩, ⟨16, true, (308469/1000000)⟩, ⟨49, true, (443043/1000000)⟩, ⟨48, true, (23661/62500)⟩, ⟨45, true, (69771/200000)⟩, ⟨34, true, (22343/50000)⟩, ⟨24, true, (87279/250000)⟩, ⟨135, true, (350163/500000)⟩, ⟨289, true, (347697/500000)⟩, ⟨249, true, (348549/500000)⟩, ⟨35, true, (697329/1000000)⟩, ⟨579, true, (71309/500000)⟩, ⟨147, true, (831/5000)⟩, ⟨468, true, (24807/200000)⟩, ⟨346, true, (113581/1000000)⟩, ⟨56, false, (485433/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (207033/1000000)⟩, ⟨247, false, (486283/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (17703/62500)⟩, ⟨136, true, (283479/1000000)⟩, ⟨357, false, (139341/250000)⟩, ⟨247, true, (35193/125000)⟩, ⟨56, true, (71619/250000)⟩, ⟨479, true, (60761/250000)⟩, ⟨157, true, (226131/1000000)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨136, false, (239049053907993/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12849086487/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 28, 43, 48, 49, 51, 54, 55, 57, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [67, 3, 65, 14, 39], ⟨358, true, (123419/1000000)⟩⟩, ⟨.polynomial 78, [73, 60, 72, 20, 26], ⟨146, true, (16451/100000)⟩⟩, ⟨.polynomial 79, [33, 1, 78, 66, 53], ⟨568, true, (4559/40000)⟩⟩, ⟨.polynomial 16, [69, 60, 66, 1, 40], ⟨147, true, (33533/200000)⟩⟩, ⟨.polynomial 80, [83, 74, 35, 75, 28], ⟨26, true, (85231/500000)⟩⟩, ⟨.polynomial 17, [36, 33, 13, 69, 55], ⟨156, true, (250673/1000000)⟩⟩, ⟨.polynomial 81, [84, 75, 83, 36, 29], ⟨27, true, (127343/1000000)⟩⟩, ⟨.polynomial 82, [85, 40, 84, 3, 30], ⟨17, true, (2092/15625)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (2092/15625)⟩, ⟨27, true, (127343/1000000)⟩, ⟨156, true, (250673/1000000)⟩, ⟨26, true, (85231/500000)⟩, ⟨147, true, (33533/200000)⟩, ⟨568, true, (4559/40000)⟩, ⟨146, true, (16451/100000)⟩, ⟨358, true, (123419/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 83, [86, 9, 85, 10, 31], ⟨78, true, (208779/1000000)⟩⟩, ⟨.polynomial 84, [87, 27, 86, 41, 32], ⟨79, true, (131123/1000000)⟩⟩, ⟨.polynomial 85, [37, 23, 25, 88, 78, 20, 57], ⟨278, true, (241771/1000000)⟩⟩, ⟨.polynomial 86, [39, 89, 68, 23, 74, 90, 60], ⟨367, true, (12711/125000)⟩⟩, ⟨.polynomial 87, [66, 21, 39, 91, 65, 90, 60], ⟨679, true, (25297/250000)⟩⟩, ⟨.polynomial 88, [20, 81, 13, 6, 88, 2, 57], ⟨127, true, (14511/125000)⟩⟩, ⟨.polynomial 89, [71, 81, 73, 28, 10, 78, 43], ⟨146, true, (82719/500000)⟩⟩, ⟨.polynomial 29, [32, 72, 79, 7, 46, 78, 65], ⟨157, true, (237097/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (237097/1000000)⟩, ⟨146, true, (82719/500000)⟩, ⟨127, true, (14511/125000)⟩, ⟨679, true, (25297/250000)⟩, ⟨367, true, (12711/125000)⟩, ⟨278, true, (241771/1000000)⟩, ⟨79, true, (131123/1000000)⟩, ⟨78, true, (208779/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 90, [33, 72, 80, 23, 47, 19, 50], ⟨36, true, (30291/125000)⟩⟩, ⟨.polynomial 90, [34, 73, 81, 24, 48, 20, 67], ⟨158, true, (45397/100000)⟩⟩, ⟨.polynomial 30, [49, 73, 92, 0, 95, 74, 63], ⟨567, true, (102937/1000000)⟩⟩, ⟨.polynomial 91, [90, 74, 78, 24, 49, 75, 54], ⟨267, true, (50161/500000)⟩⟩, ⟨.polynomial 92, [31, 74, 97, 40, 98, 17, 43], ⟨68, true, (199531/1000000)⟩⟩, ⟨.polynomial 36, [51, 74, 89, 41, 37, 75, 62], ⟨479, true, (125703/500000)⟩⟩, ⟨.polynomial 37, [17, 101, 93], ⟨24, true, (178231/500000)⟩⟩, ⟨.polynomial 40, [102, 2, 43], ⟨48, true, (208283/500000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (208283/500000)⟩, ⟨24, true, (178231/500000)⟩, ⟨479, true, (125703/500000)⟩, ⟨68, true, (199531/1000000)⟩, ⟨267, true, (50161/500000)⟩, ⟨567, true, (102937/1000000)⟩, ⟨158, true, (45397/100000)⟩, ⟨36, true, (30291/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 93, [102, 14, 2], ⟨49, true, (475529/1000000)⟩⟩, ⟨.polynomial 41, [102, 99, 6], ⟨56, true, (288937/1000000)⟩⟩, ⟨.polynomial 94, [18, 100, 83], ⟨16, true, (19993/62500)⟩⟩, ⟨.polynomial 95, [19, 18, 82], ⟨18, true, (435667/1000000)⟩⟩, ⟨.polynomial 42, [99, 8, 87], ⟨247, true, (143161/500000)⟩⟩, ⟨.polynomial 96, [15, 9, 86], ⟨126, true, (30941/100000)⟩⟩, ⟨.polynomial 47, [68, 93, 14], ⟨357, false, (273199/500000)⟩⟩, ⟨.polynomial 97, [95, 19, 12], ⟨357, true, (2381/8000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (2381/8000)⟩, ⟨357, false, (273199/500000)⟩, ⟨126, true, (30941/100000)⟩, ⟨247, true, (143161/500000)⟩, ⟨18, true, (435667/1000000)⟩, ⟨16, true, (19993/62500)⟩, ⟨56, true, (288937/1000000)⟩, ⟨49, true, (475529/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [95, 20, 89], ⟨136, true, (35961/125000)⟩⟩, ⟨.polynomial 53, [87, 20, 86], ⟨789, true, (71797/250000)⟩⟩, ⟨.polynomial 98, [10, 86], ⟨248, true, (164729/1000000)⟩⟩, ⟨.polynomial 99, [7, 71], ⟨13, true, (42767/250000)⟩⟩, ⟨.polynomial 100, [9, 58], ⟨15, true, (33619/200000)⟩⟩, ⟨.polynomial 59, [51], ⟨345, false, (149837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [89, 102, 12, 21, 114, 37], ⟨568, true, (114321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [85, 0, 18, 13, 114, 97, 39], ⟨169, true, (178679/1000000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (178679/1000000)⟩, ⟨568, true, (114321/1000000)⟩, ⟨345, false, (149837/500000)⟩, ⟨15, true, (33619/200000)⟩, ⟨13, true, (42767/250000)⟩, ⟨248, true, (164729/1000000)⟩, ⟨789, true, (71797/250000)⟩, ⟨136, true, (35961/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨169, true, (178679/1000000)⟩, ⟨568, true, (114321/1000000)⟩, ⟨345, false, (149837/500000)⟩, ⟨15, true, (33619/200000)⟩, ⟨13, true, (42767/250000)⟩, ⟨248, true, (164729/1000000)⟩, ⟨789, true, (71797/250000)⟩, ⟨136, true, (35961/125000)⟩, ⟨357, true, (2381/8000)⟩, ⟨357, false, (273199/500000)⟩, ⟨126, true, (30941/100000)⟩, ⟨247, true, (143161/500000)⟩, ⟨18, true, (435667/1000000)⟩, ⟨16, true, (19993/62500)⟩, ⟨56, true, (288937/1000000)⟩, ⟨49, true, (475529/1000000)⟩, ⟨24, true, (178231/500000)⟩, ⟨479, true, (125703/500000)⟩, ⟨68, true, (199531/1000000)⟩, ⟨267, true, (50161/500000)⟩, ⟨567, true, (102937/1000000)⟩, ⟨157, true, (237097/1000000)⟩, ⟨146, true, (82719/500000)⟩, ⟨127, true, (14511/125000)⟩, ⟨679, true, (25297/250000)⟩, ⟨367, true, (12711/125000)⟩, ⟨79, true, (131123/1000000)⟩, ⟨78, true, (208779/1000000)⟩, ⟨156, true, (250673/1000000)⟩, ⟨147, true, (33533/200000)⟩, ⟨478, true, (62007/200000)⟩, ⟨138, true, (43567/125000)⟩, ⟨359, true, (160849/500000)⟩, ⟨259, true, (164309/500000)⟩, ⟨45, true, (69771/200000)⟩, ⟨289, true, (347697/500000)⟩, ⟨35, true, (697329/1000000)⟩, ⟨579, true, (71309/500000)⟩, ⟨346, true, (113581/1000000)⟩, ⟨247, false, (486283/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨136, false, (239049053907993/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12849086487/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 34, 36, 42, 43, 44, 46, 51, 55, 57, 58, 61, 65, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [51, 6, 26, 27, 34, 68, 67], ⟨457, true, (2763/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 23, 11, 78, 80, 73, 32], ⟨368, true, (120113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 31, 25, 13, 81, 74, 33], ⟨378, true, (7059/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [42, 69, 22, 80, 36, 70, 40], ⟨569, true, (2951/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [53, 21, 79, 15, 9, 39], ⟨278, true, (244641/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [52, 11, 80, 0, 10, 54], ⟨247, false, (119707/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 28, 13, 44, 92, 22, 91], ⟨26, true, (7179/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 35, 14, 78, 43, 11], ⟨36, true, (30879/125000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (30879/125000)⟩, ⟨26, true, (7179/40000)⟩, ⟨247, false, (119707/250000)⟩, ⟨278, true, (244641/1000000)⟩, ⟨569, true, (2951/20000)⟩, ⟨378, true, (7059/40000)⟩, ⟨368, true, (120113/1000000)⟩, ⟨457, true, (2763/15625)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [53, 36, 15, 79, 66, 11], ⟨56, false, (477971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [54, 37, 16, 80, 83, 82], ⟨346, true, (57087/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [55, 31, 80, 18, 12, 50], ⟨457, false, (271821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [20, 31, 36, 82, 83, 79, 41], ⟨468, true, (6497/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [56, 76, 37, 82, 85, 34], ⟨147, true, (167847/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [57, 77, 38, 83, 45, 78, 9], ⟨579, true, (74159/500000)⟩⟩, ⟨.polynomial 60, [94, 39], ⟨35, true, (350769/500000)⟩⟩, ⟨.polynomial 61, [81, 39], ⟨249, true, (350519/500000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (350519/500000)⟩, ⟨35, true, (350769/500000)⟩, ⟨579, true, (74159/500000)⟩, ⟨147, true, (167847/1000000)⟩, ⟨468, true, (6497/50000)⟩, ⟨457, false, (271821/1000000)⟩, ⟨346, true, (57087/500000)⟩, ⟨56, false, (477971/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [35, 77], ⟨289, true, (175043/250000)⟩⟩, ⟨.polynomial 63, [37, 81], ⟨135, true, (702787/1000000)⟩⟩, ⟨.polynomial 64, [11, 102, 95], ⟨24, true, (14619/40000)⟩⟩, ⟨.polynomial 65, [11, 103, 9], ⟨34, true, (227103/500000)⟩⟩, ⟨.polynomial 66, [103, 102, 19], ⟨45, true, (22677/62500)⟩⟩, ⟨.polynomial 67, [105, 39, 9], ⟨48, true, (422471/1000000)⟩⟩, ⟨.polynomial 71, [98, 97, 8], ⟨259, true, (167159/500000)⟩⟩, ⟨.polynomial 72, [46, 18, 85], ⟨128, true, (453729/1000000)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (453729/1000000)⟩, ⟨259, true, (167159/500000)⟩, ⟨48, true, (422471/1000000)⟩, ⟨45, true, (22677/62500)⟩, ⟨34, true, (227103/500000)⟩, ⟨24, true, (14619/40000)⟩, ⟨135, true, (702787/1000000)⟩, ⟨289, true, (175043/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 73, [95, 93, 20], ⟨359, true, (6671/20000)⟩⟩, ⟨.polynomial 74, [95, 22, 87], ⟨138, true, (14499/40000)⟩⟩, ⟨.polynomial 75, [92, 14, 87], ⟨478, true, (15797/50000)⟩⟩, ⟨.polynomial 76, [47, 28, 88], ⟨578, true, (155129/500000)⟩⟩, ⟨.polynomial 77, [91, 28, 88], ⟨189, true, (364679/1000000)⟩⟩, ⟨.polynomial 8, [14, 36, 33, 100, 74], ⟨36, true, (124207/500000)⟩⟩, ⟨.polynomial 11, [104, 4, 102, 12, 76], ⟨358, true, (31411/250000)⟩⟩, ⟨.polynomial 78, [109, 97, 108, 18, 25], ⟨146, true, (167391/1000000)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (167391/1000000)⟩, ⟨358, true, (31411/250000)⟩, ⟨36, true, (124207/500000)⟩, ⟨189, true, (364679/1000000)⟩, ⟨578, true, (155129/500000)⟩, ⟨478, true, (15797/50000)⟩, ⟨138, true, (14499/40000)⟩, ⟨359, true, (6671/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨146, true, (167391/1000000)⟩, ⟨358, true, (31411/250000)⟩, ⟨36, true, (124207/500000)⟩, ⟨189, true, (364679/1000000)⟩, ⟨578, true, (155129/500000)⟩, ⟨478, true, (15797/50000)⟩, ⟨138, true, (14499/40000)⟩, ⟨359, true, (6671/20000)⟩, ⟨128, true, (453729/1000000)⟩, ⟨259, true, (167159/500000)⟩, ⟨48, true, (422471/1000000)⟩, ⟨45, true, (22677/62500)⟩, ⟨34, true, (227103/500000)⟩, ⟨24, true, (14619/40000)⟩, ⟨135, true, (702787/1000000)⟩, ⟨289, true, (175043/250000)⟩, ⟨249, true, (350519/500000)⟩, ⟨35, true, (350769/500000)⟩, ⟨579, true, (74159/500000)⟩, ⟨468, true, (6497/50000)⟩, ⟨457, false, (271821/1000000)⟩, ⟨56, false, (477971/1000000)⟩, ⟨247, false, (119707/250000)⟩, ⟨368, true, (120113/1000000)⟩, ⟨789, true, (71797/250000)⟩, ⟨136, true, (35961/125000)⟩, ⟨357, false, (273199/500000)⟩, ⟨247, true, (143161/500000)⟩, ⟨18, true, (435667/1000000)⟩, ⟨16, true, (19993/62500)⟩, ⟨56, true, (288937/1000000)⟩, ⟨49, true, (475529/1000000)⟩, ⟨479, true, (125703/500000)⟩, ⟨68, true, (199531/1000000)⟩, ⟨157, true, (237097/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨136, false, (239049053907993/502000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12849086487/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 26, 30, 38, 39, 41, 43, 44, 45, 46, 47, 49, 50, 53, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 101, [17, 62, 11, 1, 47], ⟨345, true, (126447/1000000)⟩⟩, ⟨.polynomial 16, [68, 59, 65, 1, 40], ⟨147, true, (42057/250000)⟩⟩, ⟨.polynomial 17, [32, 27, 31, 67, 53], ⟨156, true, (257461/1000000)⟩⟩, ⟨.polynomial 102, [33, 26, 36, 68, 54], ⟨568, true, (7593/62500)⟩⟩, ⟨.polynomial 81, [79, 73, 78, 31, 24], ⟨27, true, (6489/50000)⟩⟩, ⟨.polynomial 82, [80, 39, 79, 3, 25], ⟨17, true, (34669/250000)⟩⟩, ⟨.polynomial 83, [81, 10, 80, 11, 26], ⟨78, true, (42849/200000)⟩⟩, ⟨.polynomial 84, [82, 25, 81, 39, 27], ⟨79, true, (3419/25000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (3419/25000)⟩, ⟨78, true, (42849/200000)⟩, ⟨17, true, (34669/250000)⟩, ⟨27, true, (6489/50000)⟩, ⟨568, true, (7593/62500)⟩, ⟨156, true, (257461/1000000)⟩, ⟨147, true, (42057/250000)⟩, ⟨345, true, (126447/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 85, [32, 21, 23, 83, 76, 18, 56], ⟨278, true, (31833/125000)⟩⟩, ⟨.polynomial 86, [34, 84, 67, 21, 73, 85, 59], ⟨367, true, (25779/250000)⟩⟩, ⟨.polynomial 87, [65, 41, 34, 86, 64, 85, 59], ⟨679, true, (105687/1000000)⟩⟩, ⟨.polynomial 88, [39, 79, 14, 6, 84, 2, 56], ⟨127, true, (31811/250000)⟩⟩, ⟨.polynomial 89, [70, 11, 72, 26, 10, 77, 38], ⟨146, true, (169773/1000000)⟩⟩, ⟨.polynomial 103, [24, 36, 75, 15, 23, 78, 60], ⟨346, true, (24181/200000)⟩⟩, ⟨.polynomial 29, [31, 72, 79, 8, 44, 78, 65], ⟨157, true, (239527/1000000)⟩⟩, ⟨.polynomial 104, [26, 71, 77, 9, 25, 0, 62], ⟨147, true, (21083/125000)⟩⟩]
def state23 : List Endpoint := [⟨147, true, (21083/125000)⟩, ⟨157, true, (239527/1000000)⟩, ⟨346, true, (24181/200000)⟩, ⟨146, true, (169773/1000000)⟩, ⟨127, true, (31811/250000)⟩, ⟨679, true, (105687/1000000)⟩, ⟨367, true, (25779/250000)⟩, ⟨278, true, (31833/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 90, [33, 73, 81, 44, 46, 22, 52], ⟨36, true, (64073/250000)⟩⟩, ⟨.polynomial 90, [34, 74, 82, 45, 47, 23, 68], ⟨158, true, (7502/15625)⟩⟩, ⟨.polynomial 30, [48, 74, 90, 0, 92, 75, 64], ⟨567, true, (106471/1000000)⟩⟩, ⟨.polynomial 91, [89, 75, 79, 27, 46, 76, 56], ⟨267, true, (12861/125000)⟩⟩, ⟨.polynomial 92, [31, 75, 94, 39, 95, 16, 40], ⟨68, true, (210161/1000000)⟩⟩, ⟨.polynomial 36, [48, 75, 89, 40, 37, 76, 63], ⟨479, true, (12737/50000)⟩⟩, ⟨.polynomial 105, [5, 98, 8], ⟨34, true, (470197/1000000)⟩⟩, ⟨.polynomial 40, [99, 2, 42], ⟨48, true, (433101/1000000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (433101/1000000)⟩, ⟨34, true, (470197/1000000)⟩, ⟨479, true, (12737/50000)⟩, ⟨68, true, (210161/1000000)⟩, ⟨267, true, (12861/125000)⟩, ⟨567, true, (106471/1000000)⟩, ⟨158, true, (7502/15625)⟩, ⟨36, true, (64073/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 93, [99, 16, 2], ⟨49, true, (969/2000)⟩⟩, ⟨.polynomial 41, [99, 97, 6], ⟨56, true, (292471/1000000)⟩⟩, ⟨.polynomial 94, [20, 98, 84], ⟨16, true, (81169/250000)⟩⟩, ⟨.polynomial 95, [21, 20, 83], ⟨18, true, (445921/1000000)⟩⟩, ⟨.polynomial 42, [98, 8, 88], ⟨247, true, (36111/125000)⟩⟩, ⟨.polynomial 96, [17, 9, 87], ⟨126, true, (80783/250000)⟩⟩, ⟨.polynomial 106, [18, 21, 86], ⟨128, true, (118727/250000)⟩⟩, ⟨.polynomial 97, [96, 21, 12], ⟨357, true, (302587/1000000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (302587/1000000)⟩, ⟨128, true, (118727/250000)⟩, ⟨126, true, (80783/250000)⟩, ⟨247, true, (36111/125000)⟩, ⟨18, true, (445921/1000000)⟩, ⟨16, true, (81169/250000)⟩, ⟨56, true, (292471/1000000)⟩, ⟨49, true, (969/2000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [96, 22, 90], ⟨136, true, (72279/250000)⟩⟩, ⟨.polynomial 107, [14, 29, 88], ⟨578, true, (320959/1000000)⟩⟩, ⟨.polynomial 53, [89, 23, 88], ⟨789, true, (291687/1000000)⟩⟩, ⟨.polynomial 98, [11, 88], ⟨248, true, (42817/250000)⟩⟩, ⟨.polynomial 99, [8, 74], ⟨13, true, (35019/200000)⟩⟩, ⟨.polynomial 100, [10, 58], ⟨15, true, (172979/1000000)⟩⟩, ⟨.polynomial 59, [37], ⟨135, false, (873553/1000000)⟩⟩, ⟨.polynomial 59, [53], ⟨345, false, (297213/1000000)⟩⟩]
def state26 : List Endpoint := [⟨345, false, (297213/1000000)⟩, ⟨135, false, (873553/1000000)⟩, ⟨15, true, (172979/1000000)⟩, ⟨13, true, (35019/200000)⟩, ⟨248, true, (42817/250000)⟩, ⟨789, true, (291687/1000000)⟩, ⟨578, true, (320959/1000000)⟩, ⟨136, true, (72279/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨345, false, (297213/1000000)⟩, ⟨135, false, (873553/1000000)⟩, ⟨15, true, (172979/1000000)⟩, ⟨13, true, (35019/200000)⟩, ⟨248, true, (42817/250000)⟩, ⟨789, true, (291687/1000000)⟩, ⟨578, true, (320959/1000000)⟩, ⟨136, true, (72279/250000)⟩, ⟨357, true, (302587/1000000)⟩, ⟨128, true, (118727/250000)⟩, ⟨126, true, (80783/250000)⟩, ⟨247, true, (36111/125000)⟩, ⟨18, true, (445921/1000000)⟩, ⟨16, true, (81169/250000)⟩, ⟨56, true, (292471/1000000)⟩, ⟨49, true, (969/2000)⟩, ⟨34, true, (470197/1000000)⟩, ⟨479, true, (12737/50000)⟩, ⟨68, true, (210161/1000000)⟩, ⟨267, true, (12861/125000)⟩, ⟨567, true, (106471/1000000)⟩, ⟨36, true, (64073/250000)⟩, ⟨147, true, (21083/125000)⟩, ⟨157, true, (239527/1000000)⟩, ⟨346, true, (24181/200000)⟩, ⟨146, true, (169773/1000000)⟩, ⟨127, true, (31811/250000)⟩, ⟨679, true, (105687/1000000)⟩, ⟨367, true, (25779/250000)⟩, ⟨278, true, (31833/125000)⟩, ⟨79, true, (3419/25000)⟩, ⟨78, true, (42849/200000)⟩, ⟨568, true, (7593/62500)⟩, ⟨156, true, (257461/1000000)⟩, ⟨345, true, (126447/1000000)⟩, ⟨189, true, (364679/1000000)⟩, ⟨478, true, (15797/50000)⟩, ⟨138, true, (14499/40000)⟩, ⟨359, true, (6671/20000)⟩, ⟨259, true, (167159/500000)⟩, ⟨45, true, (22677/62500)⟩, ⟨24, true, (14619/40000)⟩, ⟨579, true, (74159/500000)⟩, ⟨247, false, (119707/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 39, 43, 45, 46, 47, 49, 51, 53, 58, 62, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [59, 72, 14, 21, 3, 1], ⟨136, false, (235399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [55, 33, 19, 15, 81, 67, 36], ⟨169, true, (91827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [54, 7, 32, 33, 42, 71, 70], ⟨457, true, (45699/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 28, 13, 80, 81, 76, 40], ⟨368, true, (15199/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 26, 30, 15, 82, 77, 41], ⟨378, true, (181817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [48, 72, 24, 82, 44, 73, 47], ⟨569, true, (150613/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [55, 11, 81, 35, 10, 56], ⟨247, false, (94727/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 32, 14, 31, 92, 48, 91], ⟨26, true, (182877/1000000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (182877/1000000)⟩, ⟨247, false, (94727/200000)⟩, ⟨569, true, (150613/1000000)⟩, ⟨378, true, (181817/1000000)⟩, ⟨368, true, (15199/125000)⟩, ⟨457, true, (45699/250000)⟩, ⟨169, true, (91827/500000)⟩, ⟨136, false, (235399/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [9, 41, 15, 80, 67, 10], ⟨56, false, (118669/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [10, 32, 80, 17, 10], ⟨357, false, (270513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [11, 33, 81, 18, 10, 54], ⟨457, false, (135507/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 31, 39, 83, 84, 80, 47], ⟨468, true, (65661/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 77, 40, 83, 86, 37], ⟨147, true, (170627/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 78, 41, 84, 51, 79, 7], ⟨579, true, (75949/500000)⟩⟩, ⟨.polynomial 60, [93, 42], ⟨35, true, (351483/500000)⟩⟩, ⟨.polynomial 61, [82, 42], ⟨249, true, (705537/1000000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (705537/1000000)⟩, ⟨35, true, (351483/500000)⟩, ⟨579, true, (75949/500000)⟩, ⟨147, true, (170627/1000000)⟩, ⟨468, true, (65661/500000)⟩, ⟨457, false, (135507/500000)⟩, ⟨357, false, (270513/500000)⟩, ⟨56, false, (118669/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [35, 78], ⟨289, true, (351369/500000)⟩⟩, ⟨.polynomial 63, [37, 82], ⟨135, true, (706321/1000000)⟩⟩, ⟨.polynomial 64, [10, 101, 95], ⟨24, true, (368877/1000000)⟩⟩, ⟨.polynomial 66, [101, 100, 16], ⟨45, true, (92199/250000)⟩⟩, ⟨.polynomial 67, [103, 38, 8], ⟨48, true, (434483/1000000)⟩⟩, ⟨.polynomial 71, [97, 96, 7], ⟨259, true, (168949/500000)⟩⟩, ⟨.polynomial 73, [94, 92, 16], ⟨359, true, (336613/1000000)⟩⟩, ⟨.polynomial 74, [94, 18, 86], ⟨138, true, (367817/1000000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (367817/1000000)⟩, ⟨359, true, (336613/1000000)⟩, ⟨259, true, (168949/500000)⟩, ⟨48, true, (434483/1000000)⟩, ⟨45, true, (92199/250000)⟩, ⟨24, true, (368877/1000000)⟩, ⟨135, true, (706321/1000000)⟩, ⟨289, true, (351369/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨138, true, (367817/1000000)⟩, ⟨359, true, (336613/1000000)⟩, ⟨259, true, (168949/500000)⟩, ⟨48, true, (434483/1000000)⟩, ⟨45, true, (92199/250000)⟩, ⟨24, true, (368877/1000000)⟩, ⟨135, true, (706321/1000000)⟩, ⟨289, true, (351369/500000)⟩, ⟨249, true, (705537/1000000)⟩, ⟨35, true, (351483/500000)⟩, ⟨579, true, (75949/500000)⟩, ⟨147, true, (170627/1000000)⟩, ⟨468, true, (65661/500000)⟩, ⟨457, false, (135507/500000)⟩, ⟨357, false, (270513/500000)⟩, ⟨56, false, (118669/250000)⟩, ⟨247, false, (94727/200000)⟩, ⟨368, true, (15199/125000)⟩, ⟨169, true, (91827/500000)⟩, ⟨789, true, (291687/1000000)⟩, ⟨578, true, (320959/1000000)⟩, ⟨136, true, (72279/250000)⟩, ⟨128, true, (118727/250000)⟩, ⟨247, true, (36111/125000)⟩, ⟨18, true, (445921/1000000)⟩, ⟨16, true, (81169/250000)⟩, ⟨56, true, (292471/1000000)⟩, ⟨49, true, (969/2000)⟩, ⟨34, true, (470197/1000000)⟩, ⟨479, true, (12737/50000)⟩, ⟨68, true, (210161/1000000)⟩, ⟨36, true, (64073/250000)⟩, ⟨157, true, (239527/1000000)⟩, ⟨345, true, (126447/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [57, 12, 52], ⟨478, true, (158661/500000)⟩⟩, ⟨.polynomial 77, [55, 19, 52], ⟨189, true, (184827/500000)⟩⟩, ⟨.polynomial 11, [35, 2, 65, 8, 40], ⟨358, true, (64003/500000)⟩⟩, ⟨.polynomial 108, [62, 32, 61, 2, 16], ⟨489, true, (98153/500000)⟩⟩, ⟨.polynomial 101, [13, 63, 8, 1, 48], ⟨345, true, (2007/15625)⟩⟩, ⟨.polynomial 17, [31, 26, 30, 67, 53], ⟨156, true, (65437/250000)⟩⟩, ⟨.polynomial 102, [32, 23, 36, 68, 54], ⟨568, true, (62849/500000)⟩⟩, ⟨.polynomial 81, [78, 72, 77, 30, 20], ⟨27, true, (131047/1000000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (131047/1000000)⟩, ⟨568, true, (62849/500000)⟩, ⟨156, true, (65437/250000)⟩, ⟨345, true, (2007/15625)⟩, ⟨489, true, (98153/500000)⟩, ⟨358, true, (64003/500000)⟩, ⟨189, true, (184827/500000)⟩, ⟨478, true, (158661/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [79, 40, 78, 19, 21], ⟨17, true, (70373/500000)⟩⟩, ⟨.polynomial 83, [80, 29, 79, 8, 22], ⟨78, true, (219029/1000000)⟩⟩, ⟨.polynomial 84, [81, 20, 80, 39, 23], ⟨79, true, (6977/50000)⟩⟩, ⟨.polynomial 85, [30, 16, 18, 82, 75, 14, 56], ⟨278, true, (259521/1000000)⟩⟩, ⟨.polynomial 86, [33, 83, 67, 40, 73, 84, 59], ⟨367, true, (105267/1000000)⟩⟩, ⟨.polynomial 87, [65, 40, 32, 85, 64, 84, 59], ⟨679, true, (107351/1000000)⟩⟩, ⟨.polynomial 88, [38, 78, 12, 6, 83, 2, 56], ⟨127, true, (65059/500000)⟩⟩, ⟨.polynomial 89, [70, 10, 72, 21, 26, 77, 29], ⟨146, true, (172823/1000000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (172823/1000000)⟩, ⟨127, true, (65059/500000)⟩, ⟨679, true, (107351/1000000)⟩, ⟨367, true, (105267/1000000)⟩, ⟨278, true, (259521/1000000)⟩, ⟨79, true, (6977/50000)⟩, ⟨78, true, (219029/1000000)⟩, ⟨17, true, (70373/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 103, [20, 33, 75, 47, 19, 78, 60], ⟨346, true, (24891/200000)⟩⟩, ⟨.polynomial 29, [26, 72, 79, 8, 43, 78, 65], ⟨157, true, (241019/1000000)⟩⟩, ⟨.polynomial 104, [22, 71, 77, 9, 21, 0, 62], ⟨147, true, (173539/1000000)⟩⟩, ⟨.polynomial 90, [28, 73, 81, 43, 45, 19, 54], ⟨36, true, (261077/1000000)⟩⟩, ⟨.polynomial 90, [29, 74, 82, 44, 46, 20, 68], ⟨158, true, (122273/250000)⟩⟩, ⟨.polynomial 30, [47, 74, 89, 0, 91, 75, 64], ⟨567, true, (21603/200000)⟩⟩, ⟨.polynomial 91, [88, 75, 79, 44, 45, 76, 58], ⟨267, true, (105821/1000000)⟩⟩, ⟨.polynomial 92, [27, 75, 93, 35, 94, 16, 36], ⟨68, true, (6711/31250)⟩⟩]
def state32 : List Endpoint := [⟨68, true, (6711/31250)⟩, ⟨267, true, (105821/1000000)⟩, ⟨567, true, (21603/200000)⟩, ⟨158, true, (122273/250000)⟩, ⟨36, true, (261077/1000000)⟩, ⟨147, true, (173539/1000000)⟩, ⟨157, true, (241019/1000000)⟩, ⟨346, true, (24891/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 105, [4, 96, 7], ⟨34, true, (119633/250000)⟩⟩, ⟨.polynomial 40, [97, 1, 37], ⟨48, true, (219537/500000)⟩⟩, ⟨.polynomial 41, [96, 94, 4], ⟨56, true, (58803/200000)⟩⟩, ⟨.polynomial 94, [18, 95, 82], ⟨16, true, (163373/500000)⟩⟩, ⟨.polynomial 95, [19, 18, 81], ⟨18, true, (18111/40000)⟩⟩, ⟨.polynomial 42, [95, 6, 86], ⟨247, true, (291821/1000000)⟩⟩, ⟨.polynomial 96, [15, 7, 85], ⟨126, true, (328939/1000000)⟩⟩, ⟨.polynomial 106, [16, 19, 84], ⟨128, true, (482639/1000000)⟩⟩]
def state33 : List Endpoint := [⟨128, true, (482639/1000000)⟩, ⟨126, true, (328939/1000000)⟩, ⟨247, true, (291821/1000000)⟩, ⟨18, true, (18111/40000)⟩, ⟨16, true, (163373/500000)⟩, ⟨56, true, (58803/200000)⟩, ⟨48, true, (219537/500000)⟩, ⟨34, true, (119633/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 97, [94, 19, 10], ⟨357, true, (153141/500000)⟩⟩, ⟨.polynomial 49, [94, 20, 88], ⟨136, true, (291267/1000000)⟩⟩, ⟨.polynomial 107, [12, 27, 86], ⟨578, true, (326713/1000000)⟩⟩, ⟨.polynomial 53, [87, 21, 86], ⟨789, true, (293351/1000000)⟩⟩, ⟨.polynomial 98, [10, 86], ⟨248, true, (17363/100000)⟩⟩, ⟨.polynomial 99, [8, 74], ⟨13, true, (88893/500000)⟩⟩, ⟨.polynomial 100, [10, 53], ⟨15, true, (87567/500000)⟩⟩, ⟨.polynomial 59, [34], ⟨135, false, (13618/15625)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (13618/15625)⟩, ⟨15, true, (87567/500000)⟩, ⟨13, true, (88893/500000)⟩, ⟨248, true, (17363/100000)⟩, ⟨789, true, (293351/1000000)⟩, ⟨578, true, (326713/1000000)⟩, ⟨136, true, (291267/1000000)⟩, ⟨357, true, (153141/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [46], ⟨345, false, (293679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [90, 103, 14, 21, 3, 1], ⟨136, false, (29241/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [86, 35, 18, 15, 111, 98, 40], ⟨169, true, (92901/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [85, 7, 32, 33, 47, 102, 101], ⟨457, true, (37061/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 28, 13, 110, 111, 107, 44], ⟨368, true, (122159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [86, 26, 30, 15, 112, 108, 45], ⟨378, true, (184497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [62, 103, 23, 112, 48, 104, 56], ⟨569, true, (152651/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [86, 11, 111, 35, 10, 87], ⟨247, false, (471721/1000000)⟩⟩]
def state35 : List Endpoint := [⟨247, false, (471721/1000000)⟩, ⟨569, true, (152651/1000000)⟩, ⟨378, true, (184497/1000000)⟩, ⟨368, true, (122159/1000000)⟩, ⟨457, true, (37061/200000)⟩, ⟨169, true, (92901/500000)⟩, ⟨136, false, (29241/62500)⟩, ⟨345, false, (293679/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨247, false, (471721/1000000)⟩, ⟨569, true, (152651/1000000)⟩, ⟨378, true, (184497/1000000)⟩, ⟨368, true, (122159/1000000)⟩, ⟨457, true, (37061/200000)⟩, ⟨169, true, (92901/500000)⟩, ⟨136, false, (29241/62500)⟩, ⟨345, false, (293679/1000000)⟩, ⟨135, false, (13618/15625)⟩, ⟨15, true, (87567/500000)⟩, ⟨789, true, (293351/1000000)⟩, ⟨578, true, (326713/1000000)⟩, ⟨136, true, (291267/1000000)⟩, ⟨357, true, (153141/500000)⟩, ⟨128, true, (482639/1000000)⟩, ⟨247, true, (291821/1000000)⟩, ⟨18, true, (18111/40000)⟩, ⟨16, true, (163373/500000)⟩, ⟨56, true, (58803/200000)⟩, ⟨34, true, (119633/250000)⟩, ⟨68, true, (6711/31250)⟩, ⟨267, true, (105821/1000000)⟩, ⟨567, true, (21603/200000)⟩, ⟨36, true, (261077/1000000)⟩, ⟨147, true, (173539/1000000)⟩, ⟨157, true, (241019/1000000)⟩, ⟨346, true, (24891/200000)⟩, ⟨146, true, (172823/1000000)⟩, ⟨679, true, (107351/1000000)⟩, ⟨367, true, (105267/1000000)⟩, ⟨278, true, (259521/1000000)⟩, ⟨79, true, (6977/50000)⟩, ⟨156, true, (65437/250000)⟩, ⟨345, true, (2007/15625)⟩, ⟨489, true, (98153/500000)⟩, ⟨478, true, (158661/500000)⟩, ⟨359, true, (336613/1000000)⟩, ⟨24, true, (368877/1000000)⟩, ⟨249, true, (705537/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 42, 43, 44, 47, 49, 53, 56, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [44, 10, 69, 30, 38, 34], ⟨479, true, (128481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 28, 13, 27, 80, 38, 79], ⟨26, true, (46169/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [10, 34, 14, 69, 56, 11], ⟨56, false, (471361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 35, 15, 70, 10, 42], ⟨456, false, (200037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [12, 29, 70, 17, 12], ⟨357, false, (537533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 30, 71, 18, 12, 44], ⟨457, false, (269941/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 28, 35, 73, 74, 70, 41], ⟨468, true, (13181/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 67, 36, 73, 43, 68, 8], ⟨579, true, (76641/500000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (76641/500000)⟩, ⟨468, true, (13181/100000)⟩, ⟨457, false, (269941/1000000)⟩, ⟨357, false, (537533/1000000)⟩, ⟨456, false, (200037/1000000)⟩, ⟨56, false, (471361/1000000)⟩, ⟨26, true, (46169/250000)⟩, ⟨479, true, (128481/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [81, 37], ⟨35, true, (705117/1000000)⟩⟩, ⟨.polynomial 61, [71, 37], ⟨249, true, (707201/1000000)⟩⟩, ⟨.polynomial 62, [31, 67], ⟨289, true, (705671/1000000)⟩⟩, ⟨.polynomial 63, [33, 71], ⟨135, true, (141573/200000)⟩⟩, ⟨.polynomial 64, [10, 89, 83], ⟨24, true, (92669/250000)⟩⟩, ⟨.polynomial 66, [89, 88, 17], ⟨45, true, (74261/200000)⟩⟩, ⟨.polynomial 67, [91, 34, 7], ⟨48, true, (219781/500000)⟩⟩, ⟨.polynomial 68, [91, 46, 14], ⟨49, true, (244751/500000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (244751/500000)⟩, ⟨48, true, (219781/500000)⟩, ⟨45, true, (74261/200000)⟩, ⟨24, true, (92669/250000)⟩, ⟨135, true, (141573/200000)⟩, ⟨289, true, (705671/1000000)⟩, ⟨249, true, (707201/1000000)⟩, ⟨35, true, (705117/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [86, 85, 8], ⟨259, true, (169641/500000)⟩⟩, ⟨.polynomial 73, [84, 82, 18], ⟨359, true, (338651/1000000)⟩⟩, ⟨.polynomial 74, [84, 20, 76], ⟨138, true, (370497/1000000)⟩⟩, ⟨.polynomial 75, [81, 12, 76], ⟨478, true, (31781/100000)⟩⟩, ⟨.polynomial 77, [79, 25, 76], ⟨189, true, (185901/500000)⟩⟩, ⟨.polynomial 11, [54, 2, 89, 9, 64], ⟨358, true, (129403/1000000)⟩⟩, ⟨.polynomial 108, [86, 21, 85, 2, 16], ⟨489, true, (9901/50000)⟩⟩, ⟨.polynomial 101, [14, 87, 9, 1, 72], ⟨345, true, (64817/500000)⟩⟩]
def state38 : List Endpoint := [⟨345, true, (64817/500000)⟩, ⟨489, true, (9901/50000)⟩, ⟨358, true, (129403/1000000)⟩, ⟨189, true, (185901/500000)⟩, ⟨478, true, (31781/100000)⟩, ⟨138, true, (370497/1000000)⟩, ⟨359, true, (338651/1000000)⟩, ⟨259, true, (169641/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 17, [42, 36, 41, 91, 77], ⟨156, true, (33081/125000)⟩⟩, ⟨.polynomial 102, [43, 28, 45, 92, 78], ⟨568, true, (3187/25000)⟩⟩, ⟨.polynomial 81, [102, 96, 101, 41, 20], ⟨27, true, (66289/500000)⟩⟩, ⟨.polynomial 82, [103, 52, 102, 51, 21], ⟨17, true, (142823/1000000)⟩⟩, ⟨.polynomial 83, [104, 39, 103, 8, 22], ⟨78, true, (4441/20000)⟩⟩, ⟨.polynomial 84, [105, 21, 104, 28, 23], ⟨79, true, (141337/1000000)⟩⟩, ⟨.polynomial 85, [40, 17, 19, 106, 99, 15, 80], ⟨278, true, (52363/200000)⟩⟩, ⟨.polynomial 86, [43, 107, 91, 50, 97, 108, 83], ⟨367, true, (53281/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (53281/500000)⟩, ⟨278, true, (52363/200000)⟩, ⟨79, true, (141337/1000000)⟩, ⟨78, true, (4441/20000)⟩, ⟨17, true, (142823/1000000)⟩, ⟨27, true, (66289/500000)⟩, ⟨568, true, (3187/25000)⟩, ⟨156, true, (33081/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (53281/500000)⟩, ⟨278, true, (52363/200000)⟩, ⟨79, true, (141337/1000000)⟩, ⟨78, true, (4441/20000)⟩, ⟨17, true, (142823/1000000)⟩, ⟨27, true, (66289/500000)⟩, ⟨568, true, (3187/25000)⟩, ⟨156, true, (33081/125000)⟩, ⟨345, true, (64817/500000)⟩, ⟨489, true, (9901/50000)⟩, ⟨189, true, (185901/500000)⟩, ⟨478, true, (31781/100000)⟩, ⟨138, true, (370497/1000000)⟩, ⟨359, true, (338651/1000000)⟩, ⟨259, true, (169641/500000)⟩, ⟨49, true, (244751/500000)⟩, ⟨48, true, (219781/500000)⟩, ⟨45, true, (74261/200000)⟩, ⟨24, true, (92669/250000)⟩, ⟨135, true, (141573/200000)⟩, ⟨249, true, (707201/1000000)⟩, ⟨35, true, (705117/1000000)⟩, ⟨579, true, (76641/500000)⟩, ⟨468, true, (13181/100000)⟩, ⟨457, false, (269941/1000000)⟩, ⟨357, false, (537533/1000000)⟩, ⟨456, false, (200037/1000000)⟩, ⟨56, false, (471361/1000000)⟩, ⟨247, false, (471721/1000000)⟩, ⟨368, true, (122159/1000000)⟩, ⟨345, false, (293679/1000000)⟩, ⟨789, true, (293351/1000000)⟩, ⟨128, true, (482639/1000000)⟩, ⟨247, true, (291821/1000000)⟩, ⟨18, true, (18111/40000)⟩, ⟨56, true, (58803/200000)⟩, ⟨36, true, (261077/1000000)⟩, ⟨147, true, (173539/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 39, 42, 46, 47, 48, 50, 55, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 87, [56, 15, 31, 76, 55, 75, 50], ⟨679, true, (54087/500000)⟩⟩, ⟨.polynomial 88, [35, 69, 11, 6, 74, 2, 47], ⟨127, true, (132059/1000000)⟩⟩, ⟨.polynomial 89, [61, 10, 63, 21, 39, 68, 27], ⟨146, true, (87461/500000)⟩⟩, ⟨.polynomial 103, [20, 32, 66, 39, 19, 69, 51], ⟨346, true, (12609/100000)⟩⟩, ⟨.polynomial 29, [25, 63, 70, 8, 39, 69, 56], ⟨157, true, (60561/250000)⟩⟩, ⟨.polynomial 104, [22, 62, 68, 9, 21, 0, 53], ⟨147, true, (44009/250000)⟩⟩, ⟨.polynomial 90, [27, 64, 72, 40, 41, 18, 45], ⟨36, true, (263747/1000000)⟩⟩, ⟨.polynomial 90, [28, 65, 73, 41, 42, 19, 59], ⟨158, true, (98819/200000)⟩⟩]
def state40 : List Endpoint := [⟨158, true, (98819/200000)⟩, ⟨36, true, (263747/1000000)⟩, ⟨147, true, (44009/250000)⟩, ⟨157, true, (60561/250000)⟩, ⟨346, true, (12609/100000)⟩, ⟨146, true, (87461/500000)⟩, ⟨127, true, (132059/1000000)⟩, ⟨679, true, (54087/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 30, [43, 65, 80, 0, 82, 66, 55], ⟨567, true, (13603/125000)⟩⟩, ⟨.polynomial 91, [79, 66, 70, 41, 42, 67, 49], ⟨267, true, (53569/500000)⟩⟩, ⟨.polynomial 92, [27, 66, 84, 33, 85, 16, 34], ⟨68, true, (54313/250000)⟩⟩, ⟨.polynomial 109, [64, 28, 41], ⟨34, false, (798869/1000000)⟩⟩, ⟨.polynomial 105, [5, 88, 8], ⟨34, true, (482837/1000000)⟩⟩, ⟨.polynomial 110, [89, 40, 39], ⟨45, false, (289199/500000)⟩⟩, ⟨.polynomial 39, [89, 18, 8], ⟨14, true, (411859/1000000)⟩⟩, ⟨.polynomial 40, [91, 4, 38], ⟨48, true, (221031/500000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (221031/500000)⟩, ⟨14, true, (411859/1000000)⟩, ⟨45, false, (289199/500000)⟩, ⟨34, true, (482837/1000000)⟩, ⟨34, false, (798869/1000000)⟩, ⟨68, true, (54313/250000)⟩, ⟨267, true, (53569/500000)⟩, ⟨567, true, (13603/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [90, 88, 7], ⟨56, true, (36853/125000)⟩⟩, ⟨.polynomial 95, [21, 20, 74], ⟨18, true, (457873/1000000)⟩⟩, ⟨.polynomial 42, [88, 8, 79], ⟨247, true, (146569/500000)⟩⟩, ⟨.polynomial 96, [17, 9, 78], ⟨126, true, (332197/1000000)⟩⟩, ⟨.polynomial 106, [18, 21, 77], ⟨128, true, (243437/500000)⟩⟩, ⟨.polynomial 97, [87, 21, 12], ⟨357, true, (154193/500000)⟩⟩, ⟨.polynomial 49, [87, 22, 81], ⟨136, true, (146281/500000)⟩⟩, ⟨.polynomial 107, [14, 29, 79], ⟨578, true, (41163/125000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (41163/125000)⟩, ⟨136, true, (146281/500000)⟩, ⟨357, true, (154193/500000)⟩, ⟨128, true, (243437/500000)⟩, ⟨126, true, (332197/1000000)⟩, ⟨247, true, (146569/500000)⟩, ⟨18, true, (457873/1000000)⟩, ⟨56, true, (36853/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [80, 23, 79], ⟨789, true, (147087/500000)⟩⟩, ⟨.polynomial 98, [9, 79], ⟨248, true, (174811/1000000)⟩⟩, ⟨.polynomial 99, [8, 67], ⟨13, true, (44947/250000)⟩⟩, ⟨.polynomial 55, [12, 13], ⟨15, true, (44749/250000)⟩⟩, ⟨.polynomial 59, [36], ⟨135, false, (435183/500000)⟩⟩, ⟨.polynomial 59, [48], ⟨345, false, (58427/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [83, 96, 13, 23, 3, 1], ⟨136, false, (233089/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [79, 37, 20, 14, 104, 91, 41], ⟨169, true, (186779/1000000)⟩⟩]
def state43 : List Endpoint := [⟨169, true, (186779/1000000)⟩, ⟨136, false, (233089/500000)⟩, ⟨345, false, (58427/200000)⟩, ⟨135, false, (435183/500000)⟩, ⟨15, true, (44749/250000)⟩, ⟨13, true, (44947/250000)⟩, ⟨248, true, (174811/1000000)⟩, ⟨789, true, (147087/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [78, 7, 34, 35, 49, 95, 94], ⟨457, true, (93203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 30, 13, 103, 104, 100, 45], ⟨368, true, (122443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 28, 32, 15, 105, 101, 46], ⟨378, true, (185807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [63, 96, 25, 105, 49, 97, 57], ⟨569, true, (153439/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [79, 11, 104, 37, 10, 80], ⟨247, false, (117693/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [80, 12, 105, 38, 57, 46], ⟨479, true, (51673/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [80, 35, 15, 34, 116, 56, 115], ⟨26, true, (46421/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [10, 46, 16, 105, 92, 11], ⟨56, false, (117273/250000)⟩⟩]
def state44 : List Endpoint := [⟨56, false, (117273/250000)⟩, ⟨26, true, (46421/250000)⟩, ⟨479, true, (51673/200000)⟩, ⟨247, false, (117693/250000)⟩, ⟨569, true, (153439/1000000)⟩, ⟨378, true, (185807/1000000)⟩, ⟨368, true, (122443/1000000)⟩, ⟨457, true, (93203/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨56, false, (117273/250000)⟩, ⟨26, true, (46421/250000)⟩, ⟨479, true, (51673/200000)⟩, ⟨247, false, (117693/250000)⟩, ⟨569, true, (153439/1000000)⟩, ⟨378, true, (185807/1000000)⟩, ⟨368, true, (122443/1000000)⟩, ⟨457, true, (93203/500000)⟩, ⟨169, true, (186779/1000000)⟩, ⟨136, false, (233089/500000)⟩, ⟨345, false, (58427/200000)⟩, ⟨135, false, (435183/500000)⟩, ⟨789, true, (147087/500000)⟩, ⟨578, true, (41163/125000)⟩, ⟨136, true, (146281/500000)⟩, ⟨357, true, (154193/500000)⟩, ⟨128, true, (243437/500000)⟩, ⟨247, true, (146569/500000)⟩, ⟨18, true, (457873/1000000)⟩, ⟨56, true, (36853/125000)⟩, ⟨14, true, (411859/1000000)⟩, ⟨34, true, (482837/1000000)⟩, ⟨34, false, (798869/1000000)⟩, ⟨68, true, (54313/250000)⟩, ⟨267, true, (53569/500000)⟩, ⟨567, true, (13603/125000)⟩, ⟨36, true, (263747/1000000)⟩, ⟨147, true, (44009/250000)⟩, ⟨157, true, (60561/250000)⟩, ⟨679, true, (54087/500000)⟩, ⟨367, true, (53281/500000)⟩, ⟨79, true, (141337/1000000)⟩, ⟨156, true, (33081/125000)⟩, ⟨345, true, (64817/500000)⟩, ⟨478, true, (31781/100000)⟩, ⟨359, true, (338651/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 28, 29, 30, 31, 33, 34, 35, 39, 40, 42, 47, 48, 51, 53, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 32, 14, 63, 10, 36], ⟨456, false, (198927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [12, 29, 63, 16, 12], ⟨357, false, (267561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 30, 64, 17, 12, 38], ⟨457, false, (53889/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 28, 33, 66, 67, 63, 37], ⟨468, true, (13207/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 60, 34, 66, 39, 61, 8], ⟨579, true, (154063/1000000)⟩⟩, ⟨.polynomial 60, [74, 35], ⟨35, true, (176603/250000)⟩⟩, ⟨.polynomial 61, [64, 35], ⟨249, true, (88503/125000)⟩⟩, ⟨.polynomial 62, [31, 60], ⟨289, true, (176747/250000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (176747/250000)⟩, ⟨249, true, (88503/125000)⟩, ⟨35, true, (176603/250000)⟩, ⟨579, true, (154063/1000000)⟩, ⟨468, true, (13207/100000)⟩, ⟨457, false, (53889/200000)⟩, ⟨357, false, (267561/500000)⟩, ⟨456, false, (198927/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [33, 64], ⟨135, true, (354337/500000)⟩⟩, ⟨.polynomial 64, [10, 82, 76], ⟨24, true, (92921/250000)⟩⟩, ⟨.polynomial 66, [82, 81, 17], ⟨45, true, (186203/500000)⟩⟩, ⟨.polynomial 67, [84, 34, 7], ⟨48, true, (221161/500000)⟩⟩, ⟨.polynomial 68, [84, 43, 14], ⟨49, true, (246351/500000)⟩⟩, ⟨.polynomial 71, [79, 78, 8], ⟨259, true, (340063/1000000)⟩⟩, ⟨.polynomial 73, [77, 75, 18], ⟨359, true, (339439/1000000)⟩⟩, ⟨.polynomial 74, [77, 20, 69], ⟨138, true, (371807/1000000)⟩⟩]
def state46 : List Endpoint := [⟨138, true, (371807/1000000)⟩, ⟨359, true, (339439/1000000)⟩, ⟨259, true, (340063/1000000)⟩, ⟨49, true, (246351/500000)⟩, ⟨48, true, (221161/500000)⟩, ⟨45, true, (186203/500000)⟩, ⟨24, true, (92921/250000)⟩, ⟨135, true, (354337/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 75, [74, 12, 69], ⟨478, true, (31807/100000)⟩⟩, ⟨.polynomial 77, [72, 25, 69], ⟨189, true, (372779/1000000)⟩⟩, ⟨.polynomial 11, [51, 2, 82, 9, 57], ⟨358, true, (16273/125000)⟩⟩, ⟨.polynomial 108, [79, 21, 78, 2, 16], ⟨489, true, (99479/500000)⟩⟩, ⟨.polynomial 101, [14, 80, 9, 1, 65], ⟨345, true, (65133/500000)⟩⟩, ⟨.polynomial 102, [40, 27, 44, 84, 70], ⟨568, true, (128427/1000000)⟩⟩, ⟨.polynomial 81, [94, 88, 93, 39, 19], ⟨27, true, (133277/1000000)⟩⟩, ⟨.polynomial 82, [95, 51, 94, 50, 20], ⟨17, true, (14437/100000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (14437/100000)⟩, ⟨27, true, (133277/1000000)⟩, ⟨568, true, (128427/1000000)⟩, ⟨345, true, (65133/500000)⟩, ⟨489, true, (99479/500000)⟩, ⟨358, true, (16273/125000)⟩, ⟨189, true, (372779/1000000)⟩, ⟨478, true, (31807/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 83, [96, 37, 95, 7, 21], ⟨78, true, (223443/1000000)⟩⟩, ⟨.polynomial 84, [97, 20, 96, 27, 22], ⟨79, true, (142351/1000000)⟩⟩, ⟨.polynomial 85, [38, 16, 18, 98, 91, 14, 72], ⟨278, true, (8219/31250)⟩⟩, ⟨.polynomial 111, [18, 100, 41, 16, 90, 47, 49], ⟨156, true, (66707/250000)⟩⟩, ⟨.polynomial 86, [42, 100, 84, 49, 90, 101, 76], ⟨367, true, (53627/500000)⟩⟩, ⟨.polynomial 87, [82, 16, 41, 102, 81, 101, 76], ⟨679, true, (108671/1000000)⟩⟩, ⟨.polynomial 88, [48, 95, 12, 7, 100, 3, 73], ⟨127, true, (33293/250000)⟩⟩, ⟨.polynomial 89, [87, 10, 89, 22, 58, 94, 29], ⟨146, true, (88197/500000)⟩⟩]
def state48 : List Endpoint := [⟨146, true, (88197/500000)⟩, ⟨127, true, (33293/250000)⟩, ⟨679, true, (108671/1000000)⟩, ⟨367, true, (53627/500000)⟩, ⟨156, true, (66707/250000)⟩, ⟨278, true, (8219/31250)⟩, ⟨79, true, (142351/1000000)⟩, ⟨78, true, (223443/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨146, true, (88197/500000)⟩, ⟨127, true, (33293/250000)⟩, ⟨679, true, (108671/1000000)⟩, ⟨367, true, (53627/500000)⟩, ⟨156, true, (66707/250000)⟩, ⟨278, true, (8219/31250)⟩, ⟨79, true, (142351/1000000)⟩, ⟨78, true, (223443/1000000)⟩, ⟨17, true, (14437/100000)⟩, ⟨568, true, (128427/1000000)⟩, ⟨345, true, (65133/500000)⟩, ⟨489, true, (99479/500000)⟩, ⟨189, true, (372779/1000000)⟩, ⟨478, true, (31807/100000)⟩, ⟨138, true, (371807/1000000)⟩, ⟨359, true, (339439/1000000)⟩, ⟨259, true, (340063/1000000)⟩, ⟨48, true, (221161/500000)⟩, ⟨45, true, (186203/500000)⟩, ⟨24, true, (92921/250000)⟩, ⟨135, true, (354337/500000)⟩, ⟨249, true, (88503/125000)⟩, ⟨35, true, (176603/250000)⟩, ⟨579, true, (154063/1000000)⟩, ⟨468, true, (13207/100000)⟩, ⟨457, false, (53889/200000)⟩, ⟨456, false, (198927/1000000)⟩, ⟨56, false, (117273/250000)⟩, ⟨247, false, (117693/250000)⟩, ⟨368, true, (122443/1000000)⟩, ⟨345, false, (58427/200000)⟩, ⟨128, true, (243437/500000)⟩, ⟨247, true, (146569/500000)⟩, ⟨18, true, (457873/1000000)⟩, ⟨56, true, (36853/125000)⟩, ⟨36, true, (263747/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 35, 38, 42, 48, 49, 50, 51, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 103, [18, 29, 60, 35, 17, 63, 45], ⟨346, true, (6347/50000)⟩⟩, ⟨.polynomial 29, [23, 57, 64, 9, 35, 63, 50], ⟨157, true, (121509/500000)⟩⟩, ⟨.polynomial 104, [20, 56, 62, 10, 19, 0, 47], ⟨147, true, (177471/1000000)⟩⟩, ⟨.polynomial 90, [25, 58, 66, 36, 37, 17, 40], ⟨36, true, (132653/500000)⟩⟩, ⟨.polynomial 90, [26, 59, 67, 37, 38, 18, 53], ⟨158, true, (62127/125000)⟩⟩, ⟨.polynomial 30, [39, 59, 74, 0, 76, 60, 49], ⟨567, true, (27321/250000)⟩⟩, ⟨.polynomial 91, [73, 60, 64, 37, 38, 61, 44], ⟨267, true, (107823/1000000)⟩⟩, ⟨.polynomial 92, [25, 60, 78, 31, 79, 16, 32], ⟨68, true, (13653/62500)⟩⟩]
def state49 : List Endpoint := [⟨68, true, (13653/62500)⟩, ⟨267, true, (107823/1000000)⟩, ⟨567, true, (27321/250000)⟩, ⟨158, true, (62127/125000)⟩, ⟨36, true, (132653/500000)⟩, ⟨147, true, (177471/1000000)⟩, ⟨157, true, (121509/500000)⟩, ⟨346, true, (6347/50000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 109, [58, 26, 38], ⟨34, false, (12441/15625)⟩⟩, ⟨.polynomial 105, [5, 82, 8], ⟨34, true, (242623/500000)⟩⟩, ⟨.polynomial 110, [83, 37, 36], ⟨45, false, (575019/1000000)⟩⟩, ⟨.polynomial 39, [83, 19, 8], ⟨14, true, (414841/1000000)⟩⟩, ⟨.polynomial 40, [85, 4, 36], ⟨48, true, (221759/500000)⟩⟩, ⟨.polynomial 41, [84, 82, 7], ⟨56, true, (73821/250000)⟩⟩, ⟨.polynomial 95, [22, 21, 68], ⟨18, true, (460813/1000000)⟩⟩, ⟨.polynomial 42, [82, 8, 73], ⟨247, true, (293823/1000000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (293823/1000000)⟩, ⟨18, true, (460813/1000000)⟩, ⟨56, true, (73821/250000)⟩, ⟨48, true, (221759/500000)⟩, ⟨14, true, (414841/1000000)⟩, ⟨45, false, (575019/1000000)⟩, ⟨34, true, (242623/500000)⟩, ⟨34, false, (12441/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 96, [17, 9, 72], ⟨126, true, (66799/200000)⟩⟩, ⟨.polynomial 106, [18, 22, 71], ⟨128, true, (24459/50000)⟩⟩, ⟨.polynomial 97, [81, 21, 12], ⟨357, true, (154769/500000)⟩⟩, ⟨.polynomial 49, [81, 22, 75], ⟨136, true, (146627/500000)⟩⟩, ⟨.polynomial 107, [14, 29, 73], ⟨578, true, (330711/1000000)⟩⟩, ⟨.polynomial 53, [74, 23, 73], ⟨789, true, (294671/1000000)⟩⟩, ⟨.polynomial 98, [9, 73], ⟨248, true, (175387/1000000)⟩⟩, ⟨.polynomial 55, [11, 12], ⟨15, true, (90831/500000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (90831/500000)⟩, ⟨248, true, (175387/1000000)⟩, ⟨789, true, (294671/1000000)⟩, ⟨578, true, (330711/1000000)⟩, ⟨136, true, (146627/500000)⟩, ⟨357, true, (154769/500000)⟩, ⟨128, true, (24459/50000)⟩, ⟨126, true, (66799/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 112, [0], ⟨13, true, (90831/500000)⟩⟩, ⟨.polynomial 59, [35], ⟨135, false, (434867/500000)⟩⟩, ⟨.polynomial 59, [46], ⟨345, false, (145663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 90, 13, 23, 2, 1], ⟨136, false, (46517/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 37, 20, 14, 98, 85, 40], ⟨169, true, (37451/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 7, 35, 36, 47, 89, 88], ⟨457, true, (93467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 30, 13, 97, 98, 94, 44], ⟨368, true, (61291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 28, 32, 15, 99, 95, 45], ⟨378, true, (186463/1000000)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (186463/1000000)⟩, ⟨368, true, (61291/500000)⟩, ⟨457, true, (93467/500000)⟩, ⟨169, true, (37451/200000)⟩, ⟨136, false, (46517/100000)⟩, ⟨345, false, (145663/500000)⟩, ⟨135, false, (434867/500000)⟩, ⟨13, true, (90831/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [60, 90, 25, 99, 48, 91, 55], ⟨569, true, (153869/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [73, 11, 98, 38, 10, 74], ⟨247, false, (235107/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [74, 12, 99, 39, 55, 45], ⟨479, true, (129571/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [74, 35, 15, 34, 110, 54, 109], ⟨26, true, (186241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [10, 40, 16, 99, 86, 12], ⟨56, false, (467813/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 41, 17, 100, 10, 73], ⟨456, false, (198323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [12, 36, 100, 19, 12], ⟨357, false, (133429/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 37, 101, 20, 12, 75], ⟨457, false, (13459/50000)⟩⟩]
def state53 : List Endpoint := [⟨457, false, (13459/50000)⟩, ⟨357, false, (133429/250000)⟩, ⟨456, false, (198323/1000000)⟩, ⟨56, false, (467813/1000000)⟩, ⟨26, true, (186241/1000000)⟩, ⟨479, true, (129571/500000)⟩, ⟨247, false, (235107/500000)⟩, ⟨569, true, (153869/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨457, false, (13459/50000)⟩, ⟨357, false, (133429/250000)⟩, ⟨456, false, (198323/1000000)⟩, ⟨56, false, (467813/1000000)⟩, ⟨26, true, (186241/1000000)⟩, ⟨479, true, (129571/500000)⟩, ⟨247, false, (235107/500000)⟩, ⟨569, true, (153869/1000000)⟩, ⟨378, true, (186463/1000000)⟩, ⟨368, true, (61291/500000)⟩, ⟨457, true, (93467/500000)⟩, ⟨169, true, (37451/200000)⟩, ⟨136, false, (46517/100000)⟩, ⟨789, true, (294671/1000000)⟩, ⟨578, true, (330711/1000000)⟩, ⟨136, true, (146627/500000)⟩, ⟨128, true, (24459/50000)⟩, ⟨247, true, (293823/1000000)⟩, ⟨18, true, (460813/1000000)⟩, ⟨56, true, (73821/250000)⟩, ⟨14, true, (414841/1000000)⟩, ⟨34, true, (242623/500000)⟩, ⟨34, false, (12441/15625)⟩, ⟨68, true, (13653/62500)⟩, ⟨267, true, (107823/1000000)⟩, ⟨567, true, (27321/250000)⟩, ⟨36, true, (132653/500000)⟩, ⟨147, true, (177471/1000000)⟩, ⟨157, true, (121509/500000)⟩, ⟨679, true, (108671/1000000)⟩, ⟨367, true, (53627/500000)⟩, ⟨79, true, (142351/1000000)⟩, ⟨345, true, (65133/500000)⟩, ⟨478, true, (31807/100000)⟩, ⟨359, true, (339439/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 22, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 37, 38, 42, 43, 46, 50, 53, 55, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 25, 30, 62, 63, 59, 33], ⟨468, true, (66109/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 56, 31, 62, 35, 57, 8], ⟨579, true, (154439/1000000)⟩⟩, ⟨.polynomial 60, [70, 32], ⟨35, true, (22097/31250)⟩⟩, ⟨.polynomial 61, [60, 32], ⟨249, true, (708521/1000000)⟩⟩, ⟨.polynomial 62, [28, 56], ⟨289, true, (707673/1000000)⟩⟩, ⟨.polynomial 63, [30, 60], ⟨135, true, (354567/500000)⟩⟩, ⟨.polynomial 64, [10, 78, 72], ⟨24, true, (372241/1000000)⟩⟩, ⟨.polynomial 66, [78, 77, 17], ⟨45, true, (186467/500000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (186467/500000)⟩, ⟨24, true, (372241/1000000)⟩, ⟨135, true, (354567/500000)⟩, ⟨289, true, (707673/1000000)⟩, ⟨249, true, (708521/1000000)⟩, ⟨35, true, (22097/31250)⟩, ⟨579, true, (154439/1000000)⟩, ⟨468, true, (66109/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 67, [80, 31, 7], ⟨48, true, (221833/500000)⟩⟩, ⟨.polynomial 68, [80, 40, 14], ⟨49, true, (494493/1000000)⟩⟩, ⟨.polynomial 71, [75, 74, 8], ⟨259, true, (340439/1000000)⟩⟩, ⟨.polynomial 73, [73, 71, 18], ⟨359, true, (339869/1000000)⟩⟩, ⟨.polynomial 74, [73, 20, 65], ⟨138, true, (372463/1000000)⟩⟩, ⟨.polynomial 75, [70, 12, 65], ⟨478, true, (159109/500000)⟩⟩, ⟨.polynomial 77, [68, 25, 65], ⟨189, true, (74651/200000)⟩⟩, ⟨.polynomial 11, [47, 2, 78, 9, 53], ⟨358, true, (65299/500000)⟩⟩]
def state55 : List Endpoint := [⟨358, true, (65299/500000)⟩, ⟨189, true, (74651/200000)⟩, ⟨478, true, (159109/500000)⟩, ⟨138, true, (372463/1000000)⟩, ⟨359, true, (339869/1000000)⟩, ⟨259, true, (340439/1000000)⟩, ⟨49, true, (494493/1000000)⟩, ⟨48, true, (221833/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 108, [75, 21, 74, 2, 16], ⟨489, true, (99737/500000)⟩⟩, ⟨.polynomial 101, [14, 76, 9, 1, 61], ⟨345, true, (65297/500000)⟩⟩, ⟨.polynomial 102, [37, 27, 41, 80, 66], ⟨568, true, (128903/1000000)⟩⟩, ⟨.polynomial 81, [90, 84, 89, 36, 19], ⟨27, true, (33411/250000)⟩⟩, ⟨.polynomial 82, [91, 48, 90, 47, 20], ⟨17, true, (36319/250000)⟩⟩, ⟨.polynomial 83, [92, 35, 91, 7, 21], ⟨78, true, (1121/5000)⟩⟩, ⟨.polynomial 84, [93, 20, 92, 27, 22], ⟨79, true, (142889/1000000)⟩⟩, ⟨.polynomial 85, [36, 16, 18, 94, 87, 14, 68], ⟨278, true, (131831/500000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (131831/500000)⟩, ⟨79, true, (142889/1000000)⟩, ⟨78, true, (1121/5000)⟩, ⟨17, true, (36319/250000)⟩, ⟨27, true, (33411/250000)⟩, ⟨568, true, (128903/1000000)⟩, ⟨345, true, (65297/500000)⟩, ⟨489, true, (99737/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 111, [18, 96, 39, 16, 86, 44, 46], ⟨156, true, (53727/200000)⟩⟩, ⟨.polynomial 86, [40, 96, 80, 46, 86, 97, 72], ⟨367, true, (107637/1000000)⟩⟩, ⟨.polynomial 87, [78, 16, 39, 98, 77, 97, 72], ⟨679, true, (54477/500000)⟩⟩, ⟨.polynomial 88, [45, 91, 12, 7, 96, 3, 69], ⟨127, true, (66891/500000)⟩⟩, ⟨.polynomial 89, [83, 10, 85, 22, 55, 90, 29], ⟨146, true, (88623/500000)⟩⟩, ⟨.polynomial 103, [21, 38, 88, 55, 20, 91, 73], ⟨346, true, (127381/1000000)⟩⟩, ⟨.polynomial 29, [27, 85, 92, 9, 49, 91, 78], ⟨157, true, (48691/200000)⟩⟩, ⟨.polynomial 104, [23, 84, 90, 10, 22, 0, 75], ⟨147, true, (178217/1000000)⟩⟩]
def state57 : List Endpoint := [⟨147, true, (178217/1000000)⟩, ⟨157, true, (48691/200000)⟩, ⟨346, true, (127381/1000000)⟩, ⟨146, true, (88623/500000)⟩, ⟨127, true, (66891/500000)⟩, ⟨679, true, (54477/500000)⟩, ⟨367, true, (107637/1000000)⟩, ⟨156, true, (53727/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨147, true, (178217/1000000)⟩, ⟨157, true, (48691/200000)⟩, ⟨346, true, (127381/1000000)⟩, ⟨146, true, (88623/500000)⟩, ⟨127, true, (66891/500000)⟩, ⟨679, true, (54477/500000)⟩, ⟨367, true, (107637/1000000)⟩, ⟨156, true, (53727/200000)⟩, ⟨278, true, (131831/500000)⟩, ⟨79, true, (142889/1000000)⟩, ⟨78, true, (1121/5000)⟩, ⟨17, true, (36319/250000)⟩, ⟨568, true, (128903/1000000)⟩, ⟨345, true, (65297/500000)⟩, ⟨489, true, (99737/500000)⟩, ⟨189, true, (74651/200000)⟩, ⟨478, true, (159109/500000)⟩, ⟨138, true, (372463/1000000)⟩, ⟨359, true, (339869/1000000)⟩, ⟨259, true, (340439/1000000)⟩, ⟨45, true, (186467/500000)⟩, ⟨24, true, (372241/1000000)⟩, ⟨135, true, (354567/500000)⟩, ⟨249, true, (708521/1000000)⟩, ⟨35, true, (22097/31250)⟩, ⟨579, true, (154439/1000000)⟩, ⟨468, true, (66109/500000)⟩, ⟨457, false, (13459/50000)⟩, ⟨456, false, (198323/1000000)⟩, ⟨56, false, (467813/1000000)⟩, ⟨247, false, (235107/500000)⟩, ⟨128, true, (24459/50000)⟩, ⟨247, true, (293823/1000000)⟩, ⟨18, true, (460813/1000000)⟩, ⟨56, true, (73821/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 38, 48, 49, 50, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 90, [24, 54, 62, 33, 34, 17, 36], ⟨36, true, (133081/500000)⟩⟩, ⟨.polynomial 90, [25, 55, 63, 34, 35, 18, 49], ⟨158, true, (249309/500000)⟩⟩, ⟨.polynomial 30, [36, 55, 70, 0, 72, 56, 45], ⟨567, true, (109539/1000000)⟩⟩, ⟨.polynomial 91, [69, 56, 60, 34, 35, 57, 40], ⟨267, true, (108193/1000000)⟩⟩, ⟨.polynomial 92, [24, 56, 74, 30, 75, 16, 31], ⟨68, true, (109531/500000)⟩⟩, ⟨.polynomial 105, [4, 77, 7], ⟨34, true, (486543/1000000)⟩⟩, ⟨.polynomial 110, [78, 35, 34], ⟨45, false, (35821/62500)⟩⟩, ⟨.polynomial 39, [78, 18, 7], ⟨14, true, (416493/1000000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (416493/1000000)⟩, ⟨45, false, (35821/62500)⟩, ⟨34, true, (486543/1000000)⟩, ⟨68, true, (109531/500000)⟩, ⟨267, true, (108193/1000000)⟩, ⟨567, true, (109539/1000000)⟩, ⟨158, true, (249309/500000)⟩, ⟨36, true, (133081/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 40, [80, 3, 34], ⟨48, true, (11107/25000)⟩⟩, ⟨.polynomial 41, [79, 77, 6], ⟨56, true, (295539/1000000)⟩⟩, ⟨.polynomial 95, [21, 20, 63], ⟨18, true, (115619/250000)⟩⟩, ⟨.polynomial 42, [77, 7, 68], ⟨247, true, (294193/1000000)⟩⟩, ⟨.polynomial 96, [16, 8, 67], ⟨126, true, (13399/40000)⟩⟩, ⟨.polynomial 106, [17, 21, 66], ⟨128, true, (122611/250000)⟩⟩, ⟨.polynomial 97, [76, 20, 11], ⟨357, true, (9693/31250)⟩⟩, ⟨.polynomial 49, [76, 21, 70], ⟨136, true, (293637/1000000)⟩⟩]
def state59 : List Endpoint := [⟨136, true, (293637/1000000)⟩, ⟨357, true, (9693/31250)⟩, ⟨128, true, (122611/250000)⟩, ⟨126, true, (13399/40000)⟩, ⟨247, true, (294193/1000000)⟩, ⟨18, true, (115619/250000)⟩, ⟨56, true, (295539/1000000)⟩, ⟨48, true, (11107/25000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 107, [13, 28, 68], ⟨578, true, (165721/500000)⟩⟩, ⟨.polynomial 53, [69, 22, 68], ⟨789, true, (147477/500000)⟩⟩, ⟨.polynomial 98, [9, 68], ⟨248, true, (21961/125000)⟩⟩, ⟨.polynomial 55, [11, 12], ⟨15, true, (11447/62500)⟩⟩, ⟨.polynomial 112, [0], ⟨13, true, (11447/62500)⟩⟩, ⟨.polynomial 59, [34], ⟨135, false, (434703/500000)⟩⟩, ⟨.polynomial 59, [44], ⟨345, false, (145433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [72, 85, 13, 22, 2, 1], ⟨136, false, (7259/15625)⟩⟩]
def state60 : List Endpoint := [⟨136, false, (7259/15625)⟩, ⟨345, false, (145433/500000)⟩, ⟨135, false, (434703/500000)⟩, ⟨13, true, (11447/62500)⟩, ⟨15, true, (11447/62500)⟩, ⟨248, true, (21961/125000)⟩, ⟨789, true, (147477/500000)⟩, ⟨578, true, (165721/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [68, 36, 19, 14, 93, 80, 39], ⟨169, true, (187497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 7, 34, 35, 45, 84, 83], ⟨457, true, (93601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 29, 13, 92, 93, 89, 43], ⟨368, true, (30663/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 27, 31, 15, 94, 90, 44], ⟨378, true, (186801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [58, 85, 24, 94, 47, 86, 53], ⟨569, true, (15409/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [68, 11, 93, 37, 10, 69], ⟨247, false, (469899/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [69, 12, 94, 38, 53, 44], ⟨479, true, (259593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [69, 34, 15, 33, 105, 52, 104], ⟨26, true, (186549/1000000)⟩⟩]
def state61 : List Endpoint := [⟨26, true, (186549/1000000)⟩, ⟨479, true, (259593/1000000)⟩, ⟨247, false, (469899/1000000)⟩, ⟨569, true, (15409/100000)⟩, ⟨378, true, (186801/1000000)⟩, ⟨368, true, (30663/250000)⟩, ⟨457, true, (93601/500000)⟩, ⟨169, true, (187497/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨26, true, (186549/1000000)⟩, ⟨479, true, (259593/1000000)⟩, ⟨247, false, (469899/1000000)⟩, ⟨569, true, (15409/100000)⟩, ⟨378, true, (186801/1000000)⟩, ⟨368, true, (30663/250000)⟩, ⟨457, true, (93601/500000)⟩, ⟨169, true, (187497/1000000)⟩, ⟨136, false, (7259/15625)⟩, ⟨345, false, (145433/500000)⟩, ⟨135, false, (434703/500000)⟩, ⟨15, true, (11447/62500)⟩, ⟨789, true, (147477/500000)⟩, ⟨578, true, (165721/500000)⟩, ⟨136, true, (293637/1000000)⟩, ⟨357, true, (9693/31250)⟩, ⟨128, true, (122611/250000)⟩, ⟨247, true, (294193/1000000)⟩, ⟨18, true, (115619/250000)⟩, ⟨56, true, (295539/1000000)⟩, ⟨34, true, (486543/1000000)⟩, ⟨68, true, (109531/500000)⟩, ⟨267, true, (108193/1000000)⟩, ⟨567, true, (109539/1000000)⟩, ⟨36, true, (133081/500000)⟩, ⟨147, true, (178217/1000000)⟩, ⟨157, true, (48691/200000)⟩, ⟨679, true, (54477/500000)⟩, ⟨367, true, (107637/1000000)⟩, ⟨156, true, (53727/200000)⟩, ⟨79, true, (142889/1000000)⟩, ⟨345, true, (65297/500000)⟩, ⟨478, true, (159109/500000)⟩, ⟨359, true, (339869/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27, 28, 29, 31, 32, 33, 37, 38, 39, 41, 45, 48, 50, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [10, 29, 14, 59, 47, 11], ⟨56, false, (233557/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 30, 15, 60, 10, 35], ⟨456, false, (7919/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [12, 28, 60, 17, 12], ⟨357, false, (532951/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 29, 61, 18, 12, 37], ⟨457, false, (26903/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 27, 32, 63, 64, 60, 36], ⟨468, true, (1323/10000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 57, 33, 63, 38, 58, 8], ⟨579, true, (19331/125000)⟩⟩, ⟨.polynomial 60, [71, 34], ⟨35, true, (707487/1000000)⟩⟩, ⟨.polynomial 61, [61, 34], ⟨249, true, (177201/250000)⟩⟩]
def state62 : List Endpoint := [⟨249, true, (177201/250000)⟩, ⟨35, true, (707487/1000000)⟩, ⟨579, true, (19331/125000)⟩, ⟨468, true, (1323/10000)⟩, ⟨457, false, (26903/100000)⟩, ⟨357, false, (532951/1000000)⟩, ⟨456, false, (7919/40000)⟩, ⟨56, false, (233557/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [30, 57], ⟨289, true, (708043/1000000)⟩⟩, ⟨.polynomial 63, [32, 61], ⟨135, true, (709389/1000000)⟩⟩, ⟨.polynomial 64, [10, 79, 73], ⟨24, true, (372549/1000000)⟩⟩, ⟨.polynomial 66, [79, 78, 17], ⟨45, true, (186601/500000)⟩⟩, ⟨.polynomial 67, [81, 33, 7], ⟨48, true, (222181/500000)⟩⟩, ⟨.polynomial 68, [81, 43, 14], ⟨49, true, (247741/500000)⟩⟩, ⟨.polynomial 71, [76, 75, 8], ⟨259, true, (42581/125000)⟩⟩, ⟨.polynomial 73, [74, 72, 18], ⟨359, true, (34009/100000)⟩⟩]
def state63 : List Endpoint := [⟨359, true, (34009/100000)⟩, ⟨259, true, (42581/125000)⟩, ⟨49, true, (247741/500000)⟩, ⟨48, true, (222181/500000)⟩, ⟨45, true, (186601/500000)⟩, ⟨24, true, (372549/1000000)⟩, ⟨135, true, (709389/1000000)⟩, ⟨289, true, (708043/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 74, [74, 20, 66], ⟨138, true, (372801/1000000)⟩⟩, ⟨.polynomial 75, [71, 12, 66], ⟨478, true, (3183/10000)⟩⟩, ⟨.polynomial 77, [69, 25, 66], ⟨189, true, (373497/1000000)⟩⟩, ⟨.polynomial 11, [50, 2, 79, 9, 56], ⟨358, true, (26163/200000)⟩⟩, ⟨.polynomial 108, [76, 21, 75, 2, 16], ⟨489, true, (199769/1000000)⟩⟩, ⟨.polynomial 101, [14, 77, 9, 1, 63], ⟨345, true, (130767/1000000)⟩⟩, ⟨.polynomial 102, [41, 27, 43, 81, 68], ⟨568, true, (129151/1000000)⟩⟩, ⟨.polynomial 81, [91, 85, 90, 40, 19], ⟨27, true, (133847/1000000)⟩⟩]
def state64 : List Endpoint := [⟨27, true, (133847/1000000)⟩, ⟨568, true, (129151/1000000)⟩, ⟨345, true, (130767/1000000)⟩, ⟨489, true, (199769/1000000)⟩, ⟨358, true, (26163/200000)⟩, ⟨189, true, (373497/1000000)⟩, ⟨478, true, (3183/10000)⟩, ⟨138, true, (372801/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 82, [92, 50, 91, 49, 20], ⟨17, true, (72883/500000)⟩⟩, ⟨.polynomial 83, [93, 38, 92, 7, 21], ⟨78, true, (112303/500000)⟩⟩, ⟨.polynomial 84, [94, 20, 93, 27, 22], ⟨79, true, (143197/1000000)⟩⟩, ⟨.polynomial 85, [39, 16, 18, 95, 88, 14, 70], ⟨278, true, (264021/1000000)⟩⟩, ⟨.polynomial 86, [42, 96, 80, 48, 86, 97, 73], ⟨367, true, (26961/250000)⟩⟩, ⟨.polynomial 87, [78, 15, 41, 98, 77, 97, 73], ⟨679, true, (109111/1000000)⟩⟩, ⟨.polynomial 88, [48, 91, 11, 6, 96, 2, 70], ⟨127, true, (3353/25000)⟩⟩, ⟨.polynomial 89, [83, 9, 85, 21, 56, 90, 28], ⟨146, true, (88853/500000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (88853/500000)⟩, ⟨127, true, (3353/25000)⟩, ⟨679, true, (109111/1000000)⟩, ⟨367, true, (26961/250000)⟩, ⟨278, true, (264021/1000000)⟩, ⟨79, true, (143197/1000000)⟩, ⟨78, true, (112303/500000)⟩, ⟨17, true, (72883/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨146, true, (88853/500000)⟩, ⟨127, true, (3353/25000)⟩, ⟨679, true, (109111/1000000)⟩, ⟨367, true, (26961/250000)⟩, ⟨278, true, (264021/1000000)⟩, ⟨79, true, (143197/1000000)⟩, ⟨78, true, (112303/500000)⟩, ⟨17, true, (72883/500000)⟩, ⟨568, true, (129151/1000000)⟩, ⟨345, true, (130767/1000000)⟩, ⟨489, true, (199769/1000000)⟩, ⟨189, true, (373497/1000000)⟩, ⟨478, true, (3183/10000)⟩, ⟨138, true, (372801/1000000)⟩, ⟨359, true, (34009/100000)⟩, ⟨259, true, (42581/125000)⟩, ⟨48, true, (222181/500000)⟩, ⟨45, true, (186601/500000)⟩, ⟨24, true, (372549/1000000)⟩, ⟨135, true, (709389/1000000)⟩, ⟨249, true, (177201/250000)⟩, ⟨35, true, (707487/1000000)⟩, ⟨579, true, (19331/125000)⟩, ⟨468, true, (1323/10000)⟩, ⟨457, false, (26903/100000)⟩, ⟨456, false, (7919/40000)⟩, ⟨56, false, (233557/500000)⟩, ⟨247, false, (469899/1000000)⟩, ⟨368, true, (30663/250000)⟩, ⟨128, true, (122611/250000)⟩, ⟨247, true, (294193/1000000)⟩, ⟨18, true, (115619/250000)⟩, ⟨56, true, (295539/1000000)⟩, ⟨36, true, (133081/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 34, 37, 48, 49, 50, 51, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 103, [17, 28, 56, 33, 16, 58, 42], ⟨346, true, (127613/1000000)⟩⟩, ⟨.polynomial 29, [22, 53, 59, 8, 33, 58, 47], ⟨157, true, (121847/500000)⟩⟩, ⟨.polynomial 104, [19, 52, 58, 9, 18, 0, 44], ⟨147, true, (44653/250000)⟩⟩, ⟨.polynomial 90, [24, 54, 61, 34, 35, 16, 38], ⟨36, true, (266631/1000000)⟩⟩, ⟨.polynomial 90, [25, 55, 62, 35, 36, 17, 50], ⟨158, true, (499497/1000000)⟩⟩, ⟨.polynomial 30, [37, 55, 69, 0, 71, 56, 46], ⟨567, true, (109679/1000000)⟩⟩, ⟨.polynomial 91, [68, 56, 60, 35, 36, 57, 42], ⟨267, true, (21679/200000)⟩⟩, ⟨.polynomial 92, [24, 56, 73, 30, 74, 15, 31], ⟨68, true, (21939/100000)⟩⟩]
def state66 : List Endpoint := [⟨68, true, (21939/100000)⟩, ⟨267, true, (21679/200000)⟩, ⟨567, true, (109679/1000000)⟩, ⟨158, true, (499497/1000000)⟩, ⟨36, true, (266631/1000000)⟩, ⟨147, true, (44653/250000)⟩, ⟨157, true, (121847/500000)⟩, ⟨346, true, (127613/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 105, [4, 76, 7], ⟨34, true, (121811/250000)⟩⟩, ⟨.polynomial 110, [77, 35, 34], ⟨45, false, (572089/1000000)⟩⟩, ⟨.polynomial 39, [77, 17, 7], ⟨14, true, (208689/500000)⟩⟩, ⟨.polynomial 41, [77, 75, 5], ⟨56, true, (295679/1000000)⟩⟩, ⟨.polynomial 95, [19, 18, 62], ⟨18, true, (115843/250000)⟩⟩, ⟨.polynomial 42, [75, 6, 67], ⟨247, true, (58879/200000)⟩⟩, ⟨.polynomial 96, [15, 7, 66], ⟨126, true, (67103/200000)⟩⟩, ⟨.polynomial 106, [16, 19, 65], ⟨128, true, (491141/1000000)⟩⟩]
def state67 : List Endpoint := [⟨128, true, (491141/1000000)⟩, ⟨126, true, (67103/200000)⟩, ⟨247, true, (58879/200000)⟩, ⟨18, true, (115843/250000)⟩, ⟨56, true, (295679/1000000)⟩, ⟨14, true, (208689/500000)⟩, ⟨45, false, (572089/1000000)⟩, ⟨34, true, (121811/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 97, [74, 19, 10], ⟨357, true, (310523/1000000)⟩⟩, ⟨.polynomial 49, [74, 20, 69], ⟨136, true, (73461/250000)⟩⟩, ⟨.polynomial 107, [12, 26, 67], ⟨578, true, (33183/100000)⟩⟩, ⟨.polynomial 53, [68, 21, 67], ⟨789, true, (295111/1000000)⟩⟩, ⟨.polynomial 55, [9, 10], ⟨15, true, (183969/1000000)⟩⟩, ⟨.polynomial 112, [0], ⟨13, true, (183969/1000000)⟩⟩, ⟨.polynomial 59, [31], ⟨135, false, (869233/1000000)⟩⟩, ⟨.polynomial 59, [42], ⟨345, false, (290611/1000000)⟩⟩]
def state68 : List Endpoint := [⟨345, false, (290611/1000000)⟩, ⟨135, false, (869233/1000000)⟩, ⟨13, true, (183969/1000000)⟩, ⟨15, true, (183969/1000000)⟩, ⟨789, true, (295111/1000000)⟩, ⟨578, true, (33183/100000)⟩, ⟨136, true, (73461/250000)⟩, ⟨357, true, (310523/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [71, 82, 12, 20, 2, 1], ⟨136, false, (232127/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 33, 17, 13, 90, 78, 36], ⟨169, true, (187623/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 6, 31, 32, 43, 82, 81], ⟨457, true, (93671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 27, 12, 89, 90, 86, 40], ⟨368, true, (1917/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 25, 29, 14, 91, 87, 41], ⟨378, true, (93489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [56, 83, 22, 91, 44, 84, 51], ⟨569, true, (77107/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [68, 10, 90, 34, 50, 40], ⟨479, true, (259847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [68, 31, 13, 30, 101, 49, 100], ⟨26, true, (93359/500000)⟩⟩]
def state69 : List Endpoint := [⟨26, true, (93359/500000)⟩, ⟨479, true, (259847/1000000)⟩, ⟨569, true, (77107/500000)⟩, ⟨378, true, (93489/500000)⟩, ⟨368, true, (1917/15625)⟩, ⟨457, true, (93671/500000)⟩, ⟨169, true, (187623/1000000)⟩, ⟨136, false, (232127/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨26, true, (93359/500000)⟩, ⟨479, true, (259847/1000000)⟩, ⟨569, true, (77107/500000)⟩, ⟨378, true, (93489/500000)⟩, ⟨368, true, (1917/15625)⟩, ⟨457, true, (93671/500000)⟩, ⟨169, true, (187623/1000000)⟩, ⟨136, false, (232127/500000)⟩, ⟨345, false, (290611/1000000)⟩, ⟨135, false, (869233/1000000)⟩, ⟨789, true, (295111/1000000)⟩, ⟨578, true, (33183/100000)⟩, ⟨136, true, (73461/250000)⟩, ⟨357, true, (310523/1000000)⟩, ⟨128, true, (491141/1000000)⟩, ⟨247, true, (58879/200000)⟩, ⟨18, true, (115843/250000)⟩, ⟨56, true, (295679/1000000)⟩, ⟨34, true, (121811/250000)⟩, ⟨68, true, (21939/100000)⟩, ⟨267, true, (21679/200000)⟩, ⟨567, true, (109679/1000000)⟩, ⟨36, true, (266631/1000000)⟩, ⟨147, true, (44653/250000)⟩, ⟨157, true, (121847/500000)⟩, ⟨367, true, (26961/250000)⟩, ⟨79, true, (143197/1000000)⟩, ⟨345, true, (130767/1000000)⟩, ⟨478, true, (3183/10000)⟩, ⟨359, true, (34009/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25897277311/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 35, 37, 41, 44, 46, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 24, 51, 13, 9], ⟨357, false, (532539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 25, 52, 14, 9, 31], ⟨457, false, (268947/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 23, 27, 54, 55, 52, 30], ⟨468, true, (26469/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 49, 28, 54, 32, 50, 5], ⟨579, true, (154759/1000000)⟩⟩, ⟨.polynomial 60, [62, 29], ⟨35, true, (353847/500000)⟩⟩, ⟨.polynomial 62, [25, 48], ⟨289, true, (141649/200000)⟩⟩, ⟨.polynomial 63, [27, 52], ⟨135, true, (709529/1000000)⟩⟩, ⟨.polynomial 64, [7, 69, 63], ⟨24, true, (186359/500000)⟩⟩]
def state70 : List Endpoint := [⟨24, true, (186359/500000)⟩, ⟨135, true, (709529/1000000)⟩, ⟨289, true, (141649/200000)⟩, ⟨35, true, (353847/500000)⟩, ⟨579, true, (154759/1000000)⟩, ⟨468, true, (26469/200000)⟩, ⟨457, false, (268947/1000000)⟩, ⟨357, false, (532539/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 66, [69, 68, 13], ⟨45, true, (186671/500000)⟩⟩, ⟨.polynomial 67, [71, 28, 6], ⟨48, true, (88947/200000)⟩⟩, ⟨.polynomial 68, [71, 36, 11], ⟨49, true, (124011/250000)⟩⟩, ⟨.polynomial 74, [62, 14, 55], ⟨138, true, (186489/500000)⟩⟩, ⟨.polynomial 75, [60, 9, 55], ⟨478, true, (63669/200000)⟩⟩, ⟨.polynomial 77, [58, 19, 55], ⟨189, true, (373623/1000000)⟩⟩, ⟨.polynomial 11, [41, 2, 67, 7, 47], ⟨358, true, (13093/100000)⟩⟩, ⟨.polynomial 101, [10, 65, 6, 0, 52], ⟨345, true, (130859/1000000)⟩⟩]
def state71 : List Endpoint := [⟨345, true, (130859/1000000)⟩, ⟨358, true, (13093/100000)⟩, ⟨189, true, (373623/1000000)⟩, ⟨478, true, (63669/200000)⟩, ⟨138, true, (186489/500000)⟩, ⟨49, true, (124011/250000)⟩, ⟨48, true, (88947/200000)⟩, ⟨45, true, (186671/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 102, [33, 20, 35, 68, 57], ⟨568, true, (32321/250000)⟩⟩, ⟨.polynomial 81, [78, 72, 77, 32, 15], ⟨27, true, (66979/500000)⟩⟩, ⟨.polynomial 82, [79, 42, 78, 41, 16], ⟨17, true, (14603/100000)⟩⟩, ⟨.polynomial 83, [80, 30, 79, 6, 17], ⟨78, true, (8993/40000)⟩⟩, ⟨.polynomial 84, [81, 16, 80, 21, 18], ⟨79, true, (143367/1000000)⟩⟩, ⟨.polynomial 85, [31, 13, 15, 82, 75, 11, 59], ⟨278, true, (132109/500000)⟩⟩, ⟨.polynomial 86, [34, 83, 68, 40, 73, 84, 62], ⟨367, true, (26989/250000)⟩⟩, ⟨.polynomial 87, [66, 12, 33, 85, 65, 84, 62], ⟨679, true, (273/2500)⟩⟩]
def state72 : List Endpoint := [⟨679, true, (273/2500)⟩, ⟨367, true, (26989/250000)⟩, ⟨278, true, (132109/500000)⟩, ⟨79, true, (143367/1000000)⟩, ⟨78, true, (8993/40000)⟩, ⟨17, true, (14603/100000)⟩, ⟨27, true, (66979/500000)⟩, ⟨568, true, (32321/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨679, true, (273/2500)⟩, ⟨367, true, (26989/250000)⟩, ⟨278, true, (132109/500000)⟩, ⟨79, true, (143367/1000000)⟩, ⟨78, true, (8993/40000)⟩, ⟨17, true, (14603/100000)⟩, ⟨27, true, (66979/500000)⟩, ⟨568, true, (32321/250000)⟩, ⟨345, true, (130859/1000000)⟩, ⟨189, true, (373623/1000000)⟩, ⟨478, true, (63669/200000)⟩, ⟨138, true, (186489/500000)⟩, ⟨48, true, (88947/200000)⟩, ⟨45, true, (186671/500000)⟩, ⟨135, true, (709529/1000000)⟩, ⟨35, true, (353847/500000)⟩, ⟨468, true, (26469/200000)⟩, ⟨457, false, (268947/1000000)⟩, ⟨357, false, (532539/1000000)⟩, ⟨368, true, (1917/15625)⟩, ⟨128, true, (491141/1000000)⟩, ⟨247, true, (58879/200000)⟩, ⟨18, true, (115843/250000)⟩, ⟨56, true, (295679/1000000)⟩, ⟨36, true, (266631/1000000)⟩, ⟨147, true, (44653/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51742616447/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 19, 21, 22, 23, 28, 38, 39, 40, 41, 46, 47, 54, 55, 56, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 88, [22, 46, 9, 6, 50, 2, 30], ⟨127, true, (67151/500000)⟩⟩, ⟨.polynomial 89, [40, 9, 41, 15, 26, 45, 19], ⟨146, true, (177953/1000000)⟩⟩, ⟨.polynomial 103, [15, 21, 44, 26, 14, 46, 34], ⟨346, true, (63869/500000)⟩⟩, ⟨.polynomial 29, [18, 42, 47, 8, 26, 46, 37], ⟨157, true, (243823/1000000)⟩⟩, ⟨.polynomial 104, [17, 41, 46, 9, 16, 0, 36], ⟨147, true, (22353/125000)⟩⟩, ⟨.polynomial 90, [20, 43, 49, 27, 28, 16, 32], ⟨36, true, (266883/1000000)⟩⟩, ⟨.polynomial 90, [21, 44, 50, 28, 29, 17, 40], ⟨158, true, (499969/1000000)⟩⟩, ⟨.polynomial 30, [30, 44, 56, 0, 58, 45, 38], ⟨567, true, (21951/200000)⟩⟩]
def state73 : List Endpoint := [⟨567, true, (21951/200000)⟩, ⟨158, true, (499969/1000000)⟩, ⟨36, true, (266883/1000000)⟩, ⟨147, true, (22353/125000)⟩, ⟨157, true, (243823/1000000)⟩, ⟨346, true, (63869/500000)⟩, ⟨146, true, (177953/1000000)⟩, ⟨127, true, (67151/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 91, [55, 45, 48, 28, 29, 46, 36], ⟨267, true, (54253/500000)⟩⟩, ⟨.polynomial 92, [22, 45, 60, 25, 61, 16, 26], ⟨68, true, (13723/62500)⟩⟩, ⟨.polynomial 105, [4, 63, 7], ⟨34, true, (487621/1000000)⟩⟩, ⟨.polynomial 41, [62, 60, 3], ⟨56, true, (59151/200000)⟩⟩, ⟨.polynomial 96, [11, 3, 51], ⟨126, true, (5247/15625)⟩⟩, ⟨.polynomial 97, [57, 14, 5], ⟨357, true, (310711/1000000)⟩⟩, ⟨.polynomial 49, [57, 15, 53], ⟨136, true, (73489/250000)⟩⟩, ⟨.polynomial 107, [7, 22, 51], ⟨578, true, (332039/1000000)⟩⟩]
def state74 : List Endpoint := [⟨578, true, (332039/1000000)⟩, ⟨136, true, (73489/250000)⟩, ⟨357, true, (310711/1000000)⟩, ⟨126, true, (5247/15625)⟩, ⟨56, true, (59151/200000)⟩, ⟨34, true, (487621/1000000)⟩, ⟨68, true, (13723/62500)⟩, ⟨267, true, (54253/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 53, [52, 16, 51], ⟨789, true, (369/1250)⟩⟩, ⟨.polynomial 59, [25], ⟨135, false, (869141/1000000)⟩⟩, ⟨.polynomial 59, [32], ⟨345, false, (290471/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [49, 2, 22, 23, 32, 61, 60], ⟨457, true, (93709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 18, 7, 67, 68, 65, 31], ⟨368, true, (61353/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [3, 17, 64, 7, 3], ⟨357, false, (266159/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [4, 18, 65, 8, 3, 48], ⟨457, false, (268901/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 15, 24, 67, 68, 65, 33], ⟨468, true, (132369/1000000)⟩⟩]
def state75 : List Endpoint := [⟨468, true, (132369/1000000)⟩, ⟨457, false, (268901/1000000)⟩, ⟨357, false, (266159/500000)⟩, ⟨368, true, (61353/500000)⟩, ⟨457, true, (93709/500000)⟩, ⟨345, false, (290471/1000000)⟩, ⟨135, false, (869141/1000000)⟩, ⟨789, true, (369/1250)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨468, true, (132369/1000000)⟩, ⟨457, false, (268901/1000000)⟩, ⟨368, true, (61353/500000)⟩, ⟨457, true, (93709/500000)⟩, ⟨578, true, (332039/1000000)⟩, ⟨136, true, (73489/250000)⟩, ⟨56, true, (59151/200000)⟩, ⟨34, true, (487621/1000000)⟩, ⟨68, true, (13723/62500)⟩, ⟨267, true, (54253/500000)⟩, ⟨567, true, (21951/200000)⟩, ⟨147, true, (22353/125000)⟩, ⟨157, true, (243823/1000000)⟩, ⟨679, true, (273/2500)⟩, ⟨367, true, (26989/250000)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (5524033113/12600200000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 3, 4, 8, 9, 12, 13, 14, 15, 16, 19, 20, 24, 25, 57, 58, 60, 61, 62, 63, 64, 67, 68, 71, 73, 75, 76, 77] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 60, [25, 14], ⟨35, true, (353903/500000)⟩⟩, ⟨.polynomial 61, [22, 14], ⟨249, true, (14181/20000)⟩⟩, ⟨.polynomial 62, [11, 19], ⟨289, true, (177089/250000)⟩⟩, ⟨.polynomial 63, [13, 23], ⟨135, true, (141921/200000)⟩⟩, ⟨.polynomial 66, [31, 30, 7], ⟨45, true, (186709/500000)⟩⟩, ⟨.polynomial 75, [26, 5, 22], ⟨478, true, (318369/1000000)⟩⟩, ⟨.polynomial 102, [12, 8, 14, 29, 22], ⟨568, true, (25871/200000)⟩⟩, ⟨.polynomial 82, [34, 19, 33, 18, 8], ⟨17, true, (146173/1000000)⟩⟩]
def state76 : List Endpoint := [⟨17, true, (146173/1000000)⟩, ⟨568, true, (25871/200000)⟩, ⟨478, true, (318369/1000000)⟩, ⟨45, true, (186709/500000)⟩, ⟨135, true, (141921/200000)⟩, ⟨289, true, (177089/250000)⟩, ⟨249, true, (14181/20000)⟩, ⟨35, true, (353903/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 83, [35, 12, 34, 2, 9], ⟨78, true, (44989/200000)⟩⟩, ⟨.polynomial 86, [14, 36, 29, 16, 31, 37, 24], ⟨367, true, (108017/1000000)⟩⟩, ⟨.polynomial 29, [9, 30, 33, 2, 16, 32, 26], ⟨157, true, (121947/500000)⟩⟩, ⟨.polynomial 92, [6, 28, 37, 11, 38, 4, 12], ⟨68, true, (43933/200000)⟩⟩, ⟨.polynomial 40, [40, 0, 12], ⟨48, true, (222517/500000)⟩⟩, ⟨.polynomial 95, [5, 4, 31], ⟨18, true, (232059/500000)⟩⟩, ⟨.polynomial 49, [36, 4, 34], ⟨136, true, (294017/1000000)⟩⟩, ⟨.polynomial 59, [11], ⟨345, false, (58079/200000)⟩⟩]
def state77 : List Endpoint := [⟨345, false, (58079/200000)⟩, ⟨136, true, (294017/1000000)⟩, ⟨18, true, (232059/500000)⟩, ⟨48, true, (222517/500000)⟩, ⟨68, true, (43933/200000)⟩, ⟨157, true, (121947/500000)⟩, ⟨367, true, (108017/1000000)⟩, ⟨78, true, (44989/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-353903/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-222517/500000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-232059/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-177089/250000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-14181/20000),[])]
def factor5 : Polynomial := [((-141921/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-141921/200000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-294017/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-121947/500000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-43933/200000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-44989/200000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (353903/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((353903/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (222517/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((222517/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (232059/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((232059/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (177089/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((177089/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (14181/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((14181/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (58079/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((58079/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (141921/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((141921/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (294017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((294017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (121947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((121947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (43933/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((43933/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (44989/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((44989/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(412377/1000000)), ((31/251),(398513/1000000)), ((592487/1000000),(220/251)), ((568539/1000000),(220/251)), ((592487/1000000),(220/251)), ((587623/1000000),(220/251)), ((575299/1000000),(777971/1000000)), ((34317/100000),(1026577/2000000)), ((43301/200000),(6637/12500)), ((6969/20000),(655881/1000000)), ((831861/1000000),1), ((31/251),(97151/250000)), ((31/251),(418023/1000000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(412377/1000000)), ((31/251),(419243/1000000)), ((145191/250000),(220/251)), ((568539/1000000),(220/251)), ((23177/40000),(220/251)), ((587623/1000000),(220/251)), ((115879/250000),(156699/200000)), ((339831/1000000),(1026577/2000000)), ((43301/200000),(134121/250000)), ((172101/500000),(344091/500000)), ((831861/1000000),1), ((31/251),(431461/1000000)), ((31/251),(418023/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(145191/250000)⟩, ⟨1,3,true,(568539/1000000)⟩, ⟨1,11,false,(431461/1000000)⟩, ⟨2,0,false,(412377/1000000)⟩, ⟨2,5,true,(587623/1000000)⟩, ⟨3,1,false,(419243/1000000)⟩, ⟨3,10,true,(831861/1000000)⟩, ⟨4,12,false,(418023/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(412377/1000000)), ((31/251),(419243/1000000)), ((145191/250000),(220/251)), ((568539/1000000),(220/251)), ((592487/1000000),(220/251)), ((587623/1000000),(220/251)), ((71727/125000),(156699/200000)), ((34317/100000),(1026577/2000000)), ((43301/200000),(134121/250000)), ((6969/20000),(65743/100000)), ((831861/1000000),1), ((31/251),(209987/500000)), ((31/251),(418023/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(582953/1000000)⟩, ⟨6,4,true,(592487/1000000)⟩, ⟨7,6,true,(71727/125000)⟩, ⟨8,9,false,(673829/1000000)⟩, ⟨9,9,false,(65743/100000)⟩, ⟨10,7,true,(34317/100000)⟩, ⟨10,11,false,(209987/500000)⟩, ⟨11,9,true,(6969/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(412377/1000000)), ((31/251),(199371/500000)), ((592487/1000000),(220/251)), ((568539/1000000),(220/251)), ((592487/1000000),(220/251)), ((587623/1000000),(220/251)), ((575299/1000000),(777993/1000000)), ((34317/100000),(1026577/2000000)), ((43301/200000),(266487/500000)), ((6969/20000),(164111/250000)), ((831861/1000000),1), ((31/251),(48639/125000)), ((31/251),(418023/1000000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(155997/200000)⟩, ⟨13,11,false,(48639/125000)⟩, ⟨14,2,true,(592487/1000000)⟩, ⟨15,8,false,(266487/500000)⟩, ⟨3,1,false,(199371/500000)⟩, ⟨7,6,true,(575299/1000000)⟩, ⟨9,9,false,(164111/250000)⟩, ⟨12,6,false,(777993/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨13,11,false,(97151/250000)⟩, ⟨15,8,false,(265491/500000)⟩, ⟨3,1,false,(398513/1000000)⟩, ⟨9,9,false,(655881/1000000)⟩, ⟨12,6,false,(777971/1000000)⟩, ⟨15,8,false,(6637/12500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: Bracket.fact (6,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (6,8,9) true hPRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-44321719006473/251000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1669152455727/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-76354562123/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((9072488616369/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((16291011/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-7520038309/31250000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((103748688653/5020000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1410812340807/125500000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-26901836059/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2221049918811/25100000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-61527/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-34972876901/400000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-63095551079/1568750000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((11563454271149/251000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-59995251599/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((153074865410257/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨189, false, (152203536261579/251000000000000)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨136, false, (234279575276749/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨128, false, (12855931931/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (153074865410257/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (153817253410257/251000000000000)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (149500966554349/251000000000000)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (55140891993/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (51915488401/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (6185607289/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (152203536261579/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((152203536261579/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51608705437/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51608705437/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (86340424821/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((86340424821/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (36860951838787/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((36860951838787/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (234279575276749/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((234279575276749/502000000000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (24828389451/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((24828389451/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (12855931931/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((12855931931/15750250000))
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
    cap_seed hs (2,4,5) true (153074865410257/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((153074865410257/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,9) true (51757198041/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51757198041/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (153817253410257/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((153817253410257/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (27577183321/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((27577183321/63001000000))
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
    cap_seed hs (0,2,5) true (149500966554349/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((149500966554349/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (149930750554349/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((149930750554349/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (562564601249/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-562564601249/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (55140891993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-55140891993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (51915488401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-51915488401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (6185607289/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-6185607289/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 2 4 7 9
def clause : Clause := [[(-1,[247, 689]), (1,[479, 268]), (-1,[279, 468]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (-1,[689]), (-1,[679]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (1,[567, 14]), (-1,[157, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(-1,[45, 178]), (-1,[458, 17]), (1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.2
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 32], ⟨567, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [83, 77, 63], ⟨24, true, (142091/500000)⟩⟩, ⟨.polynomial 2, [10, 57, 27], ⟨278, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [38, 36, 34], ⟨158, true, (233641/500000)⟩⟩, ⟨.polynomial 4, [89, 78, 87, 84, 27], ⟨13, true, (31143/250000)⟩⟩, ⟨.polynomial 5, [90, 76, 89, 84, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [91, 69, 89, 71, 30], ⟨123, true, (6261/50000)⟩⟩, ⟨.polynomial 7, [5, 63, 90, 67, 19], ⟨29, true, (103789/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103789/1000000)⟩, ⟨123, true, (6261/50000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (31143/250000)⟩, ⟨158, true, (233641/500000)⟩, ⟨278, false, (100899/200000)⟩, ⟨24, true, (142091/500000)⟩, ⟨567, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 63, 69, 64, 19], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [89, 57, 4, 58, 15], ⟨36, true, (234127/1000000)⟩⟩, ⟨.polynomial 10, [3, 61, 74, 62, 14], ⟨234, true, (129697/1000000)⟩⟩, ⟨.polynomial 11, [64, 59, 63, 60, 17], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [65, 58, 63, 62, 19], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [90, 75, 89, 76, 37], ⟨146, true, (2367/15625)⟩⟩, ⟨.polynomial 14, [3, 53, 77, 65, 21], ⟨248, true, (2873/25000)⟩⟩, ⟨.polynomial 15, [0, 55, 75, 56, 28], ⟨489, true, (24671/200000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (24671/200000)⟩, ⟨248, true, (2873/25000)⟩, ⟨146, true, (2367/15625)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (129697/1000000)⟩, ⟨36, true, (234127/1000000)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 50, 61, 58, 22], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 17, [69, 49, 64, 3, 22], ⟨147, true, (42121/250000)⟩⟩, ⟨.polynomial 18, [68, 50, 65, 53, 23], ⟨157, true, (194349/1000000)⟩⟩, ⟨.polynomial 19, [92, 63, 86, 68, 40], ⟨569, true, (118553/1000000)⟩⟩, ⟨.polynomial 20, [68, 46, 64, 51, 23], ⟨169, true, (160277/1000000)⟩⟩, ⟨.polynomial 21, [93, 53, 89, 2, 20], ⟨17, true, (48299/500000)⟩⟩, ⟨.polynomial 22, [16, 65, 88, 86, 30], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 23, [93, 49, 89, 54, 23], ⟨68, true, (74613/500000)⟩⟩]
def state2 : List Endpoint := [⟨68, true, (74613/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨17, true, (48299/500000)⟩, ⟨169, true, (160277/1000000)⟩, ⟨569, true, (118553/1000000)⟩, ⟨157, true, (194349/1000000)⟩, ⟨147, true, (42121/250000)⟩, ⟨149, true, (2259/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 53, 93, 78, 38], ⟨129, true, (53337/500000)⟩⟩, ⟨.polynomial 25, [17, 50, 91, 80, 33], ⟨79, true, (53337/500000)⟩⟩, ⟨.polynomial 26, [86, 51, 81, 10, 34], ⟨479, true, (116999/500000)⟩⟩, ⟨.polynomial 27, [62, 112, 75, 111, 76, 110, 33], ⟨26, true, (64261/500000)⟩⟩, ⟨.polynomial 28, [89, 71, 1, 92, 83, 79, 39], ⟨378, true, (24701/200000)⟩⟩, ⟨.polynomial 29, [54, 91, 83, 67, 84, 66, 26], ⟨469, true, (196509/1000000)⟩⟩, ⟨.polynomial 30, [110, 62, 79, 8, 103, 77, 51], ⟨157, true, (14203/62500)⟩⟩, ⟨.polynomial 31, [109, 61, 103, 70, 106, 27, 46], ⟨457, true, (12663/100000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (12663/100000)⟩, ⟨157, true, (14203/62500)⟩, ⟨469, true, (196509/1000000)⟩, ⟨378, true, (24701/200000)⟩, ⟨26, true, (64261/500000)⟩, ⟨479, true, (116999/500000)⟩, ⟨79, true, (53337/500000)⟩, ⟨129, true, (53337/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [105, 62, 100, 28, 104, 63, 47], ⟨567, true, (103657/1000000)⟩⟩, ⟨.polynomial 33, [91, 62, 88, 29, 90, 63, 43], ⟨579, true, (58409/500000)⟩⟩, ⟨.polynomial 34, [28, 61, 88, 102, 26, 62, 48], ⟨267, true, (95603/1000000)⟩⟩, ⟨.polynomial 35, [115, 63, 22, 103, 12, 2, 51], ⟨367, true, (19643/200000)⟩⟩, ⟨.polynomial 36, [19, 1, 11, 74, 96, 68, 48], ⟨679, true, (3891/40000)⟩⟩, ⟨.polynomial 37, [98, 63, 92, 74, 97, 65, 46], ⟨479, true, (125779/500000)⟩⟩, ⟨.polynomial 38, [10, 114, 100], ⟨24, true, (157261/500000)⟩⟩, ⟨.polynomial 39, [114, 111, 7], ⟨45, true, (31263/100000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (31263/100000)⟩, ⟨24, true, (157261/500000)⟩, ⟨479, true, (125779/500000)⟩, ⟨679, true, (3891/40000)⟩, ⟨367, true, (19643/200000)⟩, ⟨267, true, (95603/1000000)⟩, ⟨579, true, (58409/500000)⟩, ⟨567, true, (103657/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (31263/100000)⟩, ⟨24, true, (157261/500000)⟩, ⟨479, true, (125779/500000)⟩, ⟨679, true, (3891/40000)⟩, ⟨367, true, (19643/200000)⟩, ⟨267, true, (95603/1000000)⟩, ⟨579, true, (58409/500000)⟩, ⟨567, true, (103657/1000000)⟩, ⟨457, true, (12663/100000)⟩, ⟨157, true, (14203/62500)⟩, ⟨469, true, (196509/1000000)⟩, ⟨378, true, (24701/200000)⟩, ⟨26, true, (64261/500000)⟩, ⟨79, true, (53337/500000)⟩, ⟨129, true, (53337/500000)⟩, ⟨68, true, (74613/500000)⟩, ⟨17, true, (48299/500000)⟩, ⟨169, true, (160277/1000000)⟩, ⟨569, true, (118553/1000000)⟩, ⟨147, true, (42121/250000)⟩, ⟨146, true, (2367/15625)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (234127/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103789/1000000)⟩, ⟨189, false, (152203536261579/251000000000000)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨136, false, (234279575276749/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (153074865410257/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (153817253410257/251000000000000)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (149500966554349/251000000000000)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 26, 27, 28, 30, 31, 32, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 84, 87, 89, 90, 91, 92, 93, 94, 95, 98, 99, 102, 103, 104, 106, 108, 109, 111, 112, 115, 116, 120, 121, 123, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 16, 19], ⟨14, true, (179041/500000)⟩⟩, ⟨.polynomial 41, [83, 16, 59], ⟨48, true, (167613/500000)⟩⟩, ⟨.polynomial 42, [82, 79, 9], ⟨56, true, (289657/1000000)⟩⟩, ⟨.polynomial 43, [19, 80, 57], ⟨16, true, (141299/500000)⟩⟩, ⟨.polynomial 44, [81, 17, 7], ⟨69, true, (296949/1000000)⟩⟩, ⟨.polynomial 45, [78, 10, 64], ⟨247, true, (281603/1000000)⟩⟩, ⟨.polynomial 46, [79, 42, 16], ⟨269, false, (293493/500000)⟩⟩, ⟨.polynomial 47, [78, 77, 13], ⟨259, true, (151409/500000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (151409/500000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (281603/1000000)⟩, ⟨69, true, (296949/1000000)⟩, ⟨16, true, (141299/500000)⟩, ⟨56, true, (289657/1000000)⟩, ⟨48, true, (167613/500000)⟩, ⟨14, true, (179041/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [30, 12, 67], ⟨347, true, (60833/200000)⟩⟩, ⟨.polynomial 49, [41, 72, 18], ⟨357, false, (556247/1000000)⟩⟩, ⟨.polynomial 50, [74, 72, 28], ⟨359, true, (304553/1000000)⟩⟩, ⟨.polynomial 51, [74, 15, 65], ⟨136, true, (56843/200000)⟩⟩, ⟨.polynomial 52, [75, 23, 64], ⟨138, true, (61901/200000)⟩⟩, ⟨.polynomial 53, [33, 71, 66], ⟨148, true, (21093/62500)⟩⟩, ⟨.polynomial 54, [67, 31, 64], ⟨189, true, (346277/1000000)⟩⟩, ⟨.polynomial 55, [66, 18, 65], ⟨789, true, (11331/40000)⟩⟩]
def state6 : List Endpoint := [⟨789, true, (11331/40000)⟩, ⟨189, true, (346277/1000000)⟩, ⟨148, true, (21093/62500)⟩, ⟨138, true, (61901/200000)⟩, ⟨136, true, (56843/200000)⟩, ⟨359, true, (304553/1000000)⟩, ⟨357, false, (556247/1000000)⟩, ⟨347, true, (60833/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [14, 65], ⟨248, true, (69743/500000)⟩⟩, ⟨.polynomial 57, [13, 48], ⟨13, true, (38419/250000)⟩⟩, ⟨.polynomial 58, [4, 44], ⟨489, true, (859/6250)⟩⟩, ⟨.polynomial 59, [86], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 60, [85], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [70, 94, 103, 33, 20, 95], ⟨146, true, (819/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [70, 93, 102, 106, 71, 60], ⟨247, false, (512681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [70, 87, 20, 46, 102, 44], ⟨568, true, (110963/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (110963/1000000)⟩, ⟨247, false, (512681/1000000)⟩, ⟨146, true, (819/5000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (859/6250)⟩, ⟨13, true, (38419/250000)⟩, ⟨248, true, (69743/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [69, 32, 104, 105, 22, 103], ⟨78, true, (156193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 1, 40, 22, 103, 80, 10], ⟨169, true, (176701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [65, 76, 21, 41, 26, 87, 86], ⟨456, true, (116303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 11, 40, 2, 27, 88, 87], ⟨457, true, (81991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 47, 52, 22, 103, 94, 15], ⟨378, true, (162559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 48, 53, 23, 21, 89, 84], ⟨579, true, (33333/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [7, 89, 35, 103, 22, 90, 0], ⟨569, true, (138377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [67, 33, 101, 25, 105, 45], ⟨127, true, (107909/1000000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (107909/1000000)⟩, ⟨569, true, (138377/1000000)⟩, ⟨579, true, (33333/250000)⟩, ⟨378, true, (162559/1000000)⟩, ⟨457, true, (81991/500000)⟩, ⟨456, true, (116303/1000000)⟩, ⟨169, true, (176701/1000000)⟩, ⟨78, true, (156193/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (107909/1000000)⟩, ⟨569, true, (138377/1000000)⟩, ⟨378, true, (162559/1000000)⟩, ⟨457, true, (81991/500000)⟩, ⟨456, true, (116303/1000000)⟩, ⟨169, true, (176701/1000000)⟩, ⟨78, true, (156193/1000000)⟩, ⟨568, true, (110963/1000000)⟩, ⟨146, true, (819/5000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (859/6250)⟩, ⟨13, true, (38419/250000)⟩, ⟨248, true, (69743/500000)⟩, ⟨789, true, (11331/40000)⟩, ⟨136, true, (56843/200000)⟩, ⟨359, true, (304553/1000000)⟩, ⟨357, false, (556247/1000000)⟩, ⟨347, true, (60833/200000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (281603/1000000)⟩, ⟨16, true, (141299/500000)⟩, ⟨56, true, (289657/1000000)⟩, ⟨24, true, (157261/500000)⟩, ⟨479, true, (125779/500000)⟩, ⟨679, true, (3891/40000)⟩, ⟨367, true, (19643/200000)⟩, ⟨267, true, (95603/1000000)⟩, ⟨567, true, (103657/1000000)⟩, ⟨157, true, (14203/62500)⟩, ⟨147, true, (42121/250000)⟩, ⟨346, true, (2259/20000)⟩, ⟨29, true, (103789/1000000)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨136, false, (234279575276749/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 26, 28, 29, 33, 34, 35, 36, 37, 39, 41, 51, 54, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [42, 24, 71, 20, 13, 70], ⟨278, true, (23777/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [43, 25, 72, 21, 41, 12], ⟨789, false, (487309/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [21, 27, 73, 29, 86, 23, 81], ⟨17, true, (123039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [43, 17, 74, 2, 35, 80], ⟨79, true, (5359/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [44, 18, 75, 3, 17, 46], ⟨247, false, (485419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 13, 20, 36, 90, 28, 89], ⟨26, true, (164831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [45, 14, 21, 37, 15, 16], ⟨456, false, (25847/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [46, 37, 72, 25, 16, 17], ⟨457, false, (273533/1000000)⟩⟩]
def state9 : List Endpoint := [⟨457, false, (273533/1000000)⟩, ⟨456, false, (25847/125000)⟩, ⟨26, true, (164831/1000000)⟩, ⟨247, false, (485419/1000000)⟩, ⟨79, true, (5359/50000)⟩, ⟨17, true, (123039/1000000)⟩, ⟨789, false, (487309/1000000)⟩, ⟨278, true, (23777/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 67, 23, 74, 91, 20], ⟨36, true, (3771/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [47, 68, 24, 75, 78, 77], ⟨346, true, (22737/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [27, 38, 36, 76, 77, 73, 70], ⟨468, true, (124097/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [48, 68, 37, 76, 79, 19], ⟨147, true, (170937/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [49, 69, 38, 77, 28, 70, 13], ⟨579, true, (144199/1000000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 0,8, false⟩, [11, 66, 38, 67, 19, 90], ⟨68, true, (81127/500000)⟩⟩, ⟨.polynomial 61, [92, 40], ⟨35, true, (139613/200000)⟩⟩, ⟨.polynomial 62, [76, 40], ⟨249, true, (5577/8000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (5577/8000)⟩, ⟨35, true, (139613/200000)⟩, ⟨68, true, (81127/500000)⟩, ⟨579, true, (144199/1000000)⟩, ⟨147, true, (170937/1000000)⟩, ⟨468, true, (124097/1000000)⟩, ⟨346, true, (22737/200000)⟩, ⟨36, true, (3771/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [43, 70], ⟨289, true, (695453/1000000)⟩⟩, ⟨.polynomial 0, [45, 74], ⟨135, true, (703507/1000000)⟩⟩, ⟨.polynomial 1, [12, 100, 92], ⟨24, true, (350831/1000000)⟩⟩, ⟨.polynomial 64, [10, 101, 9], ⟨34, true, (448029/1000000)⟩⟩, ⟨.polynomial 65, [101, 100, 23], ⟨45, true, (174991/500000)⟩⟩, ⟨.polynomial 66, [102, 18, 9], ⟨14, true, (12093/31250)⟩⟩, ⟨.polynomial 67, [104, 8, 11], ⟨48, true, (379351/1000000)⟩⟩, ⟨.polynomial 68, [104, 19, 47], ⟨49, true, (225869/500000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (225869/500000)⟩, ⟨48, true, (379351/1000000)⟩, ⟨14, true, (12093/31250)⟩, ⟨45, true, (174991/500000)⟩, ⟨34, true, (448029/1000000)⟩, ⟨24, true, (350831/1000000)⟩, ⟨135, true, (703507/1000000)⟩, ⟨289, true, (695453/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [21, 30, 79], ⟨18, true, (46529/125000)⟩⟩, ⟨.polynomial 70, [97, 96, 12], ⟨259, true, (330199/1000000)⟩⟩, ⟨.polynomial 71, [26, 25, 81], ⟨128, true, (438679/1000000)⟩⟩, ⟨.polynomial 72, [93, 91, 28], ⟨359, true, (324377/1000000)⟩⟩, ⟨.polynomial 73, [93, 30, 83], ⟨138, true, (348559/1000000)⟩⟩, ⟨.polynomial 74, [37, 18, 85], ⟨148, true, (380897/1000000)⟩⟩, ⟨.polynomial 75, [91, 19, 84], ⟨478, true, (310097/1000000)⟩⟩, ⟨.polynomial 3, [90, 38, 87], ⟨158, true, (97049/200000)⟩⟩]
def state12 : List Endpoint := [⟨158, true, (97049/200000)⟩, ⟨478, true, (310097/1000000)⟩, ⟨148, true, (380897/1000000)⟩, ⟨138, true, (348559/1000000)⟩, ⟨359, true, (324377/1000000)⟩, ⟨128, true, (438679/1000000)⟩, ⟨259, true, (330199/1000000)⟩, ⟨18, true, (46529/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨158, true, (97049/200000)⟩, ⟨478, true, (310097/1000000)⟩, ⟨148, true, (380897/1000000)⟩, ⟨138, true, (348559/1000000)⟩, ⟨359, true, (324377/1000000)⟩, ⟨128, true, (438679/1000000)⟩, ⟨259, true, (330199/1000000)⟩, ⟨18, true, (46529/125000)⟩, ⟨49, true, (225869/500000)⟩, ⟨48, true, (379351/1000000)⟩, ⟨14, true, (12093/31250)⟩, ⟨45, true, (174991/500000)⟩, ⟨34, true, (448029/1000000)⟩, ⟨24, true, (350831/1000000)⟩, ⟨135, true, (703507/1000000)⟩, ⟨289, true, (695453/1000000)⟩, ⟨249, true, (5577/8000)⟩, ⟨35, true, (139613/200000)⟩, ⟨579, true, (144199/1000000)⟩, ⟨468, true, (124097/1000000)⟩, ⟨346, true, (22737/200000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (25847/125000)⟩, ⟨247, false, (485419/1000000)⟩, ⟨456, true, (116303/1000000)⟩, ⟨169, true, (176701/1000000)⟩, ⟨568, true, (110963/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (11331/40000)⟩, ⟨136, true, (56843/200000)⟩, ⟨247, true, (281603/1000000)⟩, ⟨56, true, (289657/1000000)⟩, ⟨479, true, (125779/500000)⟩, ⟨567, true, (103657/1000000)⟩, ⟨157, true, (14203/62500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨136, false, (234279575276749/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 27, 36, 37, 39, 42, 46, 47, 52, 54, 56, 60, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 76, [33, 26, 56], ⟨578, true, (15381/50000)⟩⟩, ⟨.polynomial 77, [59, 26, 56], ⟨189, true, (362701/1000000)⟩⟩, ⟨.polynomial 13, [12, 76, 83, 77, 56], ⟨146, true, (168299/1000000)⟩⟩, ⟨.polynomial 17, [72, 62, 69, 0, 42], ⟨147, true, (85917/500000)⟩⟩, ⟨.polynomial 78, [85, 77, 35, 78, 26], ⟨26, true, (21513/125000)⟩⟩, ⟨.polynomial 79, [85, 77, 84, 35, 26], ⟨27, true, (127363/1000000)⟩⟩, ⟨.polynomial 80, [86, 40, 85, 2, 27], ⟨17, true, (67843/500000)⟩⟩, ⟨.polynomial 81, [87, 6, 86, 8, 28], ⟨78, true, (210021/1000000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (210021/1000000)⟩, ⟨17, true, (67843/500000)⟩, ⟨27, true, (127363/1000000)⟩, ⟨26, true, (21513/125000)⟩, ⟨147, true, (85917/500000)⟩, ⟨146, true, (168299/1000000)⟩, ⟨189, true, (362701/1000000)⟩, ⟨578, true, (15381/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 82, [88, 26, 87, 40, 29], ⟨79, true, (26911/200000)⟩⟩, ⟨.polynomial 83, [37, 22, 24, 89, 80, 18, 58], ⟨278, true, (121321/500000)⟩⟩, ⟨.polynomial 84, [39, 90, 69, 22, 76, 91, 61], ⟨367, true, (25481/250000)⟩⟩, ⟨.polynomial 85, [67, 19, 39, 92, 66, 91, 61], ⟨679, true, (51133/500000)⟩⟩, ⟨.polynomial 86, [19, 83, 10, 6, 90, 2, 58], ⟨127, true, (14743/125000)⟩⟩, ⟨.polynomial 87, [15, 80, 16, 37, 81, 74, 54], ⟨568, true, (11651/100000)⟩⟩, ⟨.polynomial 30, [31, 73, 81, 7, 45, 80, 66], ⟨157, true, (238681/1000000)⟩⟩, ⟨.polynomial 32, [46, 72, 92, 15, 94, 73, 62], ⟨567, true, (13399/125000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (13399/125000)⟩, ⟨157, true, (238681/1000000)⟩, ⟨568, true, (11651/100000)⟩, ⟨127, true, (14743/125000)⟩, ⟨679, true, (51133/500000)⟩, ⟨367, true, (25481/250000)⟩, ⟨278, true, (121321/500000)⟩, ⟨79, true, (26911/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 88, [90, 73, 78, 21, 46, 74, 52], ⟨267, true, (50223/500000)⟩⟩, ⟨.polynomial 89, [28, 73, 96, 36, 97, 3, 38], ⟨68, true, (200797/1000000)⟩⟩, ⟨.polynomial 37, [48, 73, 89, 37, 34, 74, 61], ⟨479, true, (32531/125000)⟩⟩, ⟨.polynomial 38, [14, 100, 93], ⟨24, true, (44763/125000)⟩⟩, ⟨.polynomial 40, [100, 13, 16], ⟨14, true, (10013/25000)⟩⟩, ⟨.polynomial 41, [102, 3, 40], ⟨48, true, (208947/500000)⟩⟩, ⟨.polynomial 90, [102, 13, 3], ⟨49, true, (487803/1000000)⟩⟩, ⟨.polynomial 42, [102, 100, 7], ⟨56, true, (36649/125000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (36649/125000)⟩, ⟨49, true, (487803/1000000)⟩, ⟨48, true, (208947/500000)⟩, ⟨14, true, (10013/25000)⟩, ⟨24, true, (44763/125000)⟩, ⟨479, true, (32531/125000)⟩, ⟨68, true, (200797/1000000)⟩, ⟨267, true, (50223/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 91, [17, 16, 81], ⟨18, true, (438707/1000000)⟩⟩, ⟨.polynomial 45, [99, 8, 87], ⟨247, true, (143223/500000)⟩⟩, ⟨.polynomial 92, [13, 9, 85], ⟨126, true, (31139/100000)⟩⟩, ⟨.polynomial 49, [67, 93, 12], ⟨357, false, (272407/500000)⟩⟩, ⟨.polynomial 93, [95, 17, 12], ⟨357, true, (75529/250000)⟩⟩, ⟨.polynomial 51, [95, 18, 88], ⟨136, true, (71981/250000)⟩⟩, ⟨.polynomial 94, [14, 16, 86], ⟨578, true, (158351/500000)⟩⟩, ⟨.polynomial 55, [87, 19, 86], ⟨789, true, (144133/500000)⟩⟩]
def state16 : List Endpoint := [⟨789, true, (144133/500000)⟩, ⟨578, true, (158351/500000)⟩, ⟨136, true, (71981/250000)⟩, ⟨357, true, (75529/250000)⟩, ⟨357, false, (272407/500000)⟩, ⟨126, true, (31139/100000)⟩, ⟨247, true, (143223/500000)⟩, ⟨18, true, (438707/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [10, 86], ⟨248, true, (43471/250000)⟩⟩, ⟨.polynomial 95, [8, 71], ⟨13, true, (186793/1000000)⟩⟩, ⟨.polynomial 60, [48], ⟨345, false, (296493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [89, 109, 116, 30, 14, 110], ⟨146, true, (170407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 22, 18, 12, 114, 96, 34], ⟨169, true, (11451/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [83, 5, 28, 29, 48, 101, 100], ⟨457, true, (177517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 2, 11, 112, 114, 106, 41], ⟨368, true, (24023/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [84, 35, 26, 13, 115, 107, 42], ⟨378, true, (88259/500000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (88259/500000)⟩, ⟨368, true, (24023/200000)⟩, ⟨457, true, (177517/1000000)⟩, ⟨169, true, (11451/62500)⟩, ⟨146, true, (170407/1000000)⟩, ⟨345, false, (296493/1000000)⟩, ⟨13, true, (186793/1000000)⟩, ⟨248, true, (43471/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨378, true, (88259/500000)⟩, ⟨368, true, (24023/200000)⟩, ⟨457, true, (177517/1000000)⟩, ⟨169, true, (11451/62500)⟩, ⟨146, true, (170407/1000000)⟩, ⟨345, false, (296493/1000000)⟩, ⟨13, true, (186793/1000000)⟩, ⟨248, true, (43471/250000)⟩, ⟨789, true, (144133/500000)⟩, ⟨578, true, (158351/500000)⟩, ⟨136, true, (71981/250000)⟩, ⟨357, true, (75529/250000)⟩, ⟨357, false, (272407/500000)⟩, ⟨247, true, (143223/500000)⟩, ⟨18, true, (438707/1000000)⟩, ⟨56, true, (36649/125000)⟩, ⟨49, true, (487803/1000000)⟩, ⟨24, true, (44763/125000)⟩, ⟨479, true, (32531/125000)⟩, ⟨68, true, (200797/1000000)⟩, ⟨267, true, (50223/500000)⟩, ⟨567, true, (13399/125000)⟩, ⟨157, true, (238681/1000000)⟩, ⟨127, true, (14743/125000)⟩, ⟨679, true, (51133/500000)⟩, ⟨367, true, (25481/250000)⟩, ⟨17, true, (67843/500000)⟩, ⟨478, true, (310097/1000000)⟩, ⟨359, true, (324377/1000000)⟩, ⟨259, true, (330199/1000000)⟩, ⟨289, true, (695453/1000000)⟩, ⟨35, true, (139613/200000)⟩, ⟨579, true, (144199/1000000)⟩, ⟨346, true, (22737/200000)⟩, ⟨247, false, (485419/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨136, false, (234279575276749/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 41, 44, 46, 55, 57, 58, 60, 63, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [34, 62, 20, 73, 29, 63, 32], ⟨569, true, (148253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [46, 19, 72, 14, 8, 31], ⟨278, true, (24573/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [45, 10, 73, 0, 9, 47], ⟨247, false, (476779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 7, 13, 36, 85, 20, 84], ⟨26, true, (36017/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 65, 14, 71, 35, 10], ⟨36, true, (24913/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [46, 66, 15, 72, 75, 74], ⟨346, true, (114207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [47, 28, 72, 17, 11, 41], ⟨457, false, (8467/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [19, 28, 32, 74, 75, 71, 34], ⟨468, true, (65029/500000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (65029/500000)⟩, ⟨457, false, (8467/31250)⟩, ⟨346, true, (114207/1000000)⟩, ⟨36, true, (24913/100000)⟩, ⟨26, true, (36017/200000)⟩, ⟨247, false, (476779/1000000)⟩, ⟨278, true, (24573/100000)⟩, ⟨569, true, (148253/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [48, 67, 33, 74, 77, 12], ⟨147, true, (86127/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [49, 68, 34, 75, 37, 69, 8], ⟨579, true, (75059/500000)⟩⟩, ⟨.polynomial 61, [86, 35], ⟨35, true, (350887/500000)⟩⟩, ⟨.polynomial 62, [73, 35], ⟨249, true, (175529/250000)⟩⟩, ⟨.polynomial 63, [32, 68], ⟨289, true, (87537/125000)⟩⟩, ⟨.polynomial 0, [34, 72], ⟨135, true, (353521/500000)⟩⟩, ⟨.polynomial 1, [10, 94, 87], ⟨24, true, (73217/200000)⟩⟩, ⟨.polynomial 64, [10, 95, 9], ⟨34, true, (456337/1000000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (456337/1000000)⟩, ⟨24, true, (73217/200000)⟩, ⟨135, true, (353521/500000)⟩, ⟨289, true, (87537/125000)⟩, ⟨249, true, (175529/250000)⟩, ⟨35, true, (350887/500000)⟩, ⟨579, true, (75059/500000)⟩, ⟨147, true, (86127/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 65, [95, 94, 18], ⟨45, true, (363517/1000000)⟩⟩, ⟨.polynomial 66, [96, 43, 8], ⟨14, true, (20047/50000)⟩⟩, ⟨.polynomial 67, [98, 37, 10], ⟨48, true, (84771/200000)⟩⟩, ⟨.polynomial 70, [91, 90, 9], ⟨259, true, (168059/500000)⟩⟩, ⟨.polynomial 71, [43, 18, 77], ⟨128, true, (228337/500000)⟩⟩, ⟨.polynomial 72, [88, 86, 20], ⟨359, true, (334253/1000000)⟩⟩, ⟨.polynomial 73, [88, 22, 79], ⟨138, true, (181259/500000)⟩⟩, ⟨.polynomial 75, [85, 15, 79], ⟨478, true, (158029/500000)⟩⟩]
def state20 : List Endpoint := [⟨478, true, (158029/500000)⟩, ⟨138, true, (181259/500000)⟩, ⟨359, true, (334253/1000000)⟩, ⟨128, true, (228337/500000)⟩, ⟨259, true, (168059/500000)⟩, ⟨48, true, (84771/200000)⟩, ⟨14, true, (20047/50000)⟩, ⟨45, true, (363517/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 77, [82, 27, 79], ⟨189, true, (5769/15625)⟩⟩, ⟨.polynomial 9, [14, 35, 31, 92, 66], ⟨36, true, (62587/250000)⟩⟩, ⟨.polynomial 12, [96, 3, 94, 12, 68], ⟨358, true, (63051/500000)⟩⟩, ⟨.polynomial 13, [9, 100, 107, 101, 81], ⟨146, true, (170473/1000000)⟩⟩, ⟨.polynomial 96, [17, 92, 11, 1, 76], ⟨345, true, (3169/25000)⟩⟩, ⟨.polynomial 17, [98, 88, 95, 1, 69], ⟨147, true, (172267/1000000)⟩⟩, ⟨.polynomial 97, [45, 31, 49, 97, 82], ⟨568, true, (24623/200000)⟩⟩, ⟨.polynomial 79, [110, 103, 109, 44, 24], ⟨27, true, (65121/500000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (65121/500000)⟩, ⟨568, true, (24623/200000)⟩, ⟨147, true, (172267/1000000)⟩, ⟨345, true, (3169/25000)⟩, ⟨146, true, (170473/1000000)⟩, ⟨358, true, (63051/500000)⟩, ⟨36, true, (62587/250000)⟩, ⟨189, true, (5769/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨27, true, (65121/500000)⟩, ⟨568, true, (24623/200000)⟩, ⟨147, true, (172267/1000000)⟩, ⟨345, true, (3169/25000)⟩, ⟨36, true, (62587/250000)⟩, ⟨189, true, (5769/15625)⟩, ⟨478, true, (158029/500000)⟩, ⟨138, true, (181259/500000)⟩, ⟨359, true, (334253/1000000)⟩, ⟨128, true, (228337/500000)⟩, ⟨259, true, (168059/500000)⟩, ⟨48, true, (84771/200000)⟩, ⟨45, true, (363517/1000000)⟩, ⟨34, true, (456337/1000000)⟩, ⟨24, true, (73217/200000)⟩, ⟨135, true, (353521/500000)⟩, ⟨289, true, (87537/125000)⟩, ⟨249, true, (175529/250000)⟩, ⟨35, true, (350887/500000)⟩, ⟨579, true, (75059/500000)⟩, ⟨468, true, (65029/500000)⟩, ⟨457, false, (8467/31250)⟩, ⟨247, false, (476779/1000000)⟩, ⟨368, true, (24023/200000)⟩, ⟨789, true, (144133/500000)⟩, ⟨578, true, (158351/500000)⟩, ⟨136, true, (71981/250000)⟩, ⟨357, false, (272407/500000)⟩, ⟨247, true, (143223/500000)⟩, ⟨18, true, (438707/1000000)⟩, ⟨56, true, (36649/125000)⟩, ⟨49, true, (487803/1000000)⟩, ⟨479, true, (32531/125000)⟩, ⟨157, true, (238681/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 33, 40, 41, 42, 44, 45, 46, 47, 48, 50, 54, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 80, [74, 33, 73, 2, 21], ⟨17, true, (28211/200000)⟩⟩, ⟨.polynomial 81, [75, 26, 74, 7, 22], ⟨78, true, (217191/1000000)⟩⟩, ⟨.polynomial 82, [76, 21, 75, 34, 23], ⟨79, true, (28171/200000)⟩⟩, ⟨.polynomial 83, [27, 17, 19, 77, 70, 14, 49], ⟨278, true, (255713/1000000)⟩⟩, ⟨.polynomial 84, [30, 78, 60, 17, 67, 79, 52], ⟨367, true, (6463/62500)⟩⟩, ⟨.polynomial 98, [63, 79, 61, 17, 38, 80, 53], ⟨567, true, (27279/250000)⟩⟩, ⟨.polynomial 85, [59, 37, 30, 81, 58, 80, 53], ⟨679, true, (13417/125000)⟩⟩, ⟨.polynomial 86, [36, 74, 12, 7, 79, 3, 51], ⟨127, true, (4017/31250)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (4017/31250)⟩, ⟨679, true, (13417/125000)⟩, ⟨567, true, (27279/250000)⟩, ⟨367, true, (6463/62500)⟩, ⟨278, true, (255713/1000000)⟩, ⟨79, true, (28171/200000)⟩, ⟨78, true, (217191/1000000)⟩, ⟨17, true, (28211/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 99, [64, 11, 67, 23, 10, 72, 35], ⟨146, true, (21467/125000)⟩⟩, ⟨.polynomial 100, [21, 32, 70, 13, 20, 73, 54], ⟨346, true, (15169/125000)⟩⟩, ⟨.polynomial 30, [28, 66, 74, 9, 40, 73, 59], ⟨157, true, (3017/12500)⟩⟩, ⟨.polynomial 101, [29, 66, 75, 40, 41, 18, 46], ⟨36, true, (259227/1000000)⟩⟩, ⟨.polynomial 88, [81, 66, 71, 21, 40, 67, 48], ⟨267, true, (103267/1000000)⟩⟩, ⟨.polynomial 89, [25, 66, 86, 33, 87, 14, 34], ⟨68, true, (8467/40000)⟩⟩, ⟨.polynomial 37, [42, 66, 81, 34, 31, 67, 55], ⟨479, true, (10559/40000)⟩⟩, ⟨.polynomial 102, [3, 90, 5], ⟨34, true, (473579/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (473579/1000000)⟩, ⟨479, true, (10559/40000)⟩, ⟨68, true, (8467/40000)⟩, ⟨267, true, (103267/1000000)⟩, ⟨36, true, (259227/1000000)⟩, ⟨157, true, (3017/12500)⟩, ⟨346, true, (15169/125000)⟩, ⟨146, true, (21467/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [91, 2, 36], ⟨48, true, (434733/1000000)⟩⟩, ⟨.polynomial 90, [91, 14, 2], ⟨49, true, (49783/100000)⟩⟩, ⟨.polynomial 42, [91, 89, 12], ⟨56, true, (73779/250000)⟩⟩, ⟨.polynomial 91, [18, 17, 73], ⟨18, true, (225623/500000)⟩⟩, ⟨.polynomial 45, [89, 7, 79], ⟨247, true, (289267/1000000)⟩⟩, ⟨.polynomial 92, [13, 8, 77], ⟨126, true, (324811/1000000)⟩⟩, ⟨.polynomial 103, [14, 18, 76], ⟨128, true, (477257/1000000)⟩⟩, ⟨.polynomial 93, [87, 18, 17], ⟨357, true, (76381/250000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (76381/250000)⟩, ⟨128, true, (477257/1000000)⟩, ⟨126, true, (324811/1000000)⟩, ⟨247, true, (289267/1000000)⟩, ⟨18, true, (225623/500000)⟩, ⟨56, true, (73779/250000)⟩, ⟨49, true, (49783/100000)⟩, ⟨48, true, (434733/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [87, 19, 80], ⟨136, true, (4522/15625)⟩⟩, ⟨.polynomial 94, [19, 26, 78], ⟨578, true, (325231/1000000)⟩⟩, ⟨.polynomial 55, [79, 19, 78], ⟨789, true, (36667/125000)⟩⟩, ⟨.polynomial 56, [10, 78], ⟨248, true, (18089/100000)⟩⟩, ⟨.polynomial 95, [8, 66], ⟨13, true, (48033/250000)⟩⟩, ⟨.polynomial 60, [32], ⟨135, false, (21831/25000)⟩⟩, ⟨.polynomial 60, [45], ⟨345, false, (146479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [81, 95, 12, 19, 2, 1], ⟨136, false, (466179/1000000)⟩⟩]
def state25 : List Endpoint := [⟨136, false, (466179/1000000)⟩, ⟨345, false, (146479/500000)⟩, ⟨135, false, (21831/25000)⟩, ⟨13, true, (48033/250000)⟩, ⟨248, true, (18089/100000)⟩, ⟨789, true, (36667/125000)⟩, ⟨578, true, (325231/1000000)⟩, ⟨136, true, (4522/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 33, 18, 13, 104, 89, 37], ⟨169, true, (93001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 6, 30, 31, 45, 94, 93], ⟨457, true, (183533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 25, 12, 103, 104, 99, 41], ⟨368, true, (121597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 37, 27, 14, 105, 100, 42], ⟨378, true, (45487/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [58, 95, 23, 105, 46, 96, 55], ⟨569, true, (151563/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [77, 10, 104, 33, 9, 79], ⟨247, false, (94193/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [77, 29, 13, 28, 115, 52, 114], ⟨26, true, (183169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 28, 102, 15, 9], ⟨357, false, (1684/3125)⟩⟩]
def state26 : List Endpoint := [⟨357, false, (1684/3125)⟩, ⟨26, true, (183169/1000000)⟩, ⟨247, false, (94193/200000)⟩, ⟨569, true, (151563/1000000)⟩, ⟨378, true, (45487/250000)⟩, ⟨368, true, (121597/1000000)⟩, ⟨457, true, (183533/1000000)⟩, ⟨169, true, (93001/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨357, false, (1684/3125)⟩, ⟨26, true, (183169/1000000)⟩, ⟨247, false, (94193/200000)⟩, ⟨569, true, (151563/1000000)⟩, ⟨378, true, (45487/250000)⟩, ⟨368, true, (121597/1000000)⟩, ⟨457, true, (183533/1000000)⟩, ⟨169, true, (93001/500000)⟩, ⟨136, false, (466179/1000000)⟩, ⟨345, false, (146479/500000)⟩, ⟨135, false, (21831/25000)⟩, ⟨789, true, (36667/125000)⟩, ⟨578, true, (325231/1000000)⟩, ⟨136, true, (4522/15625)⟩, ⟨357, true, (76381/250000)⟩, ⟨128, true, (477257/1000000)⟩, ⟨247, true, (289267/1000000)⟩, ⟨18, true, (225623/500000)⟩, ⟨56, true, (73779/250000)⟩, ⟨49, true, (49783/100000)⟩, ⟨34, true, (473579/1000000)⟩, ⟨479, true, (10559/40000)⟩, ⟨68, true, (8467/40000)⟩, ⟨267, true, (103267/1000000)⟩, ⟨36, true, (259227/1000000)⟩, ⟨157, true, (3017/12500)⟩, ⟨146, true, (21467/125000)⟩, ⟨679, true, (13417/125000)⟩, ⟨567, true, (27279/250000)⟩, ⟨367, true, (6463/62500)⟩, ⟨345, true, (3169/25000)⟩, ⟨478, true, (158029/500000)⟩, ⟨359, true, (334253/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 43, 46, 48, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 25, 62, 14, 9, 33], ⟨457, false, (269807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 29, 30, 64, 65, 61, 32], ⟨468, true, (26299/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 57, 31, 64, 67, 28], ⟨147, true, (172709/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 58, 32, 65, 35, 59, 6], ⟨579, true, (152811/1000000)⟩⟩, ⟨.polynomial 61, [74, 33], ⟨35, true, (351629/500000)⟩⟩, ⟨.polynomial 62, [63, 32], ⟨249, true, (353593/500000)⟩⟩, ⟨.polynomial 63, [29, 58], ⟨289, true, (703117/1000000)⟩⟩, ⟨.polynomial 0, [35, 62], ⟨135, true, (354483/500000)⟩⟩]
def state27 : List Endpoint := [⟨135, true, (354483/500000)⟩, ⟨289, true, (703117/1000000)⟩, ⟨249, true, (353593/500000)⟩, ⟨35, true, (351629/500000)⟩, ⟨579, true, (152811/1000000)⟩, ⟨147, true, (172709/1000000)⟩, ⟨468, true, (26299/200000)⟩, ⟨457, false, (269807/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 1, [9, 82, 76], ⟨24, true, (369169/1000000)⟩⟩, ⟨.polynomial 65, [82, 81, 15], ⟨45, true, (369533/1000000)⟩⟩, ⟨.polynomial 67, [84, 32, 8], ⟨48, true, (43617/100000)⟩⟩, ⟨.polynomial 70, [78, 77, 7], ⟨259, true, (338811/1000000)⟩⟩, ⟨.polynomial 72, [75, 73, 15], ⟨359, true, (337563/1000000)⟩⟩, ⟨.polynomial 73, [75, 17, 66], ⟨138, true, (91987/250000)⟩⟩, ⟨.polynomial 75, [72, 12, 66], ⟨478, true, (63499/200000)⟩⟩, ⟨.polynomial 77, [69, 22, 66], ⟨189, true, (186001/500000)⟩⟩]
def state28 : List Endpoint := [⟨189, true, (186001/500000)⟩, ⟨478, true, (63499/200000)⟩, ⟨138, true, (91987/250000)⟩, ⟨359, true, (337563/1000000)⟩, ⟨259, true, (338811/1000000)⟩, ⟨48, true, (43617/100000)⟩, ⟨45, true, (369533/1000000)⟩, ⟨24, true, (369169/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 12, [46, 2, 80, 8, 54], ⟨358, true, (128437/1000000)⟩⟩, ⟨.polynomial 96, [12, 77, 7, 0, 61], ⟨345, true, (2012/15625)⟩⟩, ⟨.polynomial 97, [36, 23, 40, 81, 66], ⟨568, true, (126953/1000000)⟩⟩, ⟨.polynomial 79, [92, 86, 91, 35, 18], ⟨27, true, (131763/1000000)⟩⟩, ⟨.polynomial 80, [93, 45, 92, 17, 19], ⟨17, true, (5709/40000)⟩⟩, ⟨.polynomial 81, [94, 33, 93, 6, 20], ⟨78, true, (221541/1000000)⟩⟩, ⟨.polynomial 82, [95, 18, 94, 43, 21], ⟨79, true, (71831/500000)⟩⟩, ⟨.polynomial 83, [34, 14, 16, 96, 89, 12, 68], ⟨278, true, (130393/500000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (130393/500000)⟩, ⟨79, true, (71831/500000)⟩, ⟨78, true, (221541/1000000)⟩, ⟨17, true, (5709/40000)⟩, ⟨27, true, (131763/1000000)⟩, ⟨568, true, (126953/1000000)⟩, ⟨345, true, (2012/15625)⟩, ⟨358, true, (128437/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 84, [37, 97, 79, 44, 86, 98, 71], ⟨367, true, (105721/1000000)⟩⟩, ⟨.polynomial 98, [82, 98, 80, 15, 50, 99, 72], ⟨567, true, (11019/100000)⟩⟩, ⟨.polynomial 85, [78, 45, 37, 100, 77, 99, 72], ⟨679, true, (109201/1000000)⟩⟩, ⟨.polynomial 86, [44, 93, 11, 7, 98, 3, 70], ⟨127, true, (8217/62500)⟩⟩, ⟨.polynomial 99, [83, 10, 86, 20, 25, 91, 28], ⟨146, true, (87191/500000)⟩⟩, ⟨.polynomial 100, [19, 34, 89, 53, 18, 92, 73], ⟨346, true, (2501/20000)⟩⟩, ⟨.polynomial 30, [25, 85, 93, 9, 48, 92, 78], ⟨157, true, (242439/1000000)⟩⟩, ⟨.polynomial 104, [21, 84, 91, 10, 20, 0, 75], ⟨147, true, (174997/1000000)⟩⟩]
def state30 : List Endpoint := [⟨147, true, (174997/1000000)⟩, ⟨157, true, (242439/1000000)⟩, ⟨346, true, (2501/20000)⟩, ⟨146, true, (87191/500000)⟩, ⟨127, true, (8217/62500)⟩, ⟨679, true, (109201/1000000)⟩, ⟨567, true, (11019/100000)⟩, ⟨367, true, (105721/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨147, true, (174997/1000000)⟩, ⟨157, true, (242439/1000000)⟩, ⟨346, true, (2501/20000)⟩, ⟨146, true, (87191/500000)⟩, ⟨127, true, (8217/62500)⟩, ⟨679, true, (109201/1000000)⟩, ⟨567, true, (11019/100000)⟩, ⟨367, true, (105721/1000000)⟩, ⟨278, true, (130393/500000)⟩, ⟨79, true, (71831/500000)⟩, ⟨78, true, (221541/1000000)⟩, ⟨17, true, (5709/40000)⟩, ⟨568, true, (126953/1000000)⟩, ⟨345, true, (2012/15625)⟩, ⟨189, true, (186001/500000)⟩, ⟨478, true, (63499/200000)⟩, ⟨138, true, (91987/250000)⟩, ⟨359, true, (337563/1000000)⟩, ⟨259, true, (338811/1000000)⟩, ⟨45, true, (369533/1000000)⟩, ⟨24, true, (369169/1000000)⟩, ⟨135, true, (354483/500000)⟩, ⟨249, true, (353593/500000)⟩, ⟨35, true, (351629/500000)⟩, ⟨579, true, (152811/1000000)⟩, ⟨468, true, (26299/200000)⟩, ⟨457, false, (269807/1000000)⟩, ⟨247, false, (94193/200000)⟩, ⟨128, true, (477257/1000000)⟩, ⟨247, true, (289267/1000000)⟩, ⟨18, true, (225623/500000)⟩, ⟨56, true, (73779/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨138, false, (36860951838787/62750000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 34, 47, 48, 49, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 101, [23, 53, 62, 30, 31, 16, 33], ⟨36, true, (263627/1000000)⟩⟩, ⟨.polynomial 88, [67, 53, 58, 29, 30, 54, 35], ⟨267, true, (53079/500000)⟩⟩, ⟨.polynomial 89, [21, 53, 72, 27, 73, 14, 28], ⟨68, true, (216459/1000000)⟩⟩, ⟨.polynomial 37, [32, 53, 67, 28, 25, 54, 42], ⟨479, true, (266177/1000000)⟩⟩, ⟨.polynomial 102, [3, 76, 6], ⟨34, true, (481677/1000000)⟩⟩, ⟨.polynomial 41, [77, 2, 30], ⟨48, true, (220477/500000)⟩⟩, ⟨.polynomial 90, [77, 15, 2], ⟨49, true, (502839/1000000)⟩⟩, ⟨.polynomial 42, [77, 75, 13], ⟨56, true, (29619/100000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (29619/100000)⟩, ⟨49, true, (502839/1000000)⟩, ⟨48, true, (220477/500000)⟩, ⟨34, true, (481677/1000000)⟩, ⟨479, true, (266177/1000000)⟩, ⟨68, true, (216459/1000000)⟩, ⟨267, true, (53079/500000)⟩, ⟨36, true, (263627/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 91, [19, 18, 60], ⟨18, true, (228633/500000)⟩⟩, ⟨.polynomial 45, [75, 7, 66], ⟨247, true, (146079/500000)⟩⟩, ⟨.polynomial 92, [14, 8, 64], ⟨126, true, (33063/100000)⟩⟩, ⟨.polynomial 103, [15, 19, 63], ⟨128, true, (242629/500000)⟩⟩, ⟨.polynomial 93, [74, 19, 18], ⟨357, true, (308911/1000000)⟩⟩, ⟨.polynomial 51, [74, 20, 67], ⟨136, true, (291721/1000000)⟩⟩, ⟨.polynomial 94, [20, 26, 65], ⟨578, true, (330143/1000000)⟩⟩, ⟨.polynomial 55, [66, 20, 65], ⟨789, true, (295201/1000000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (295201/1000000)⟩, ⟨578, true, (330143/1000000)⟩, ⟨136, true, (291721/1000000)⟩, ⟨357, true, (308911/1000000)⟩, ⟨128, true, (242629/500000)⟩, ⟨126, true, (33063/100000)⟩, ⟨247, true, (146079/500000)⟩, ⟨18, true, (228633/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [10, 65], ⟨248, true, (183479/1000000)⟩⟩, ⟨.polynomial 95, [8, 53], ⟨13, true, (38939/200000)⟩⟩, ⟨.polynomial 60, [31], ⟨135, false, (13613/15625)⟩⟩, ⟨.polynomial 60, [40], ⟨345, false, (145517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [68, 82, 12, 19, 2, 1], ⟨136, false, (463721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 33, 18, 13, 90, 76, 35], ⟨169, true, (187281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [64, 6, 31, 32, 41, 81, 80], ⟨457, true, (37227/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 26, 12, 89, 90, 86, 39], ⟨368, true, (122173/1000000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (122173/1000000)⟩, ⟨457, true, (37227/200000)⟩, ⟨169, true, (187281/1000000)⟩, ⟨136, false, (463721/1000000)⟩, ⟨345, false, (145517/500000)⟩, ⟨135, false, (13613/15625)⟩, ⟨13, true, (38939/200000)⟩, ⟨248, true, (183479/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 24, 28, 14, 91, 87, 40], ⟨378, true, (184647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [52, 82, 23, 91, 43, 83, 49], ⟨569, true, (3067/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [64, 10, 90, 34, 9, 66], ⟨247, false, (234413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 30, 13, 29, 101, 47, 100], ⟨26, true, (46229/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 29, 89, 15, 9], ⟨357, false, (535793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 30, 90, 16, 9, 61], ⟨457, false, (67293/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 36, 37, 92, 93, 89, 45], ⟨468, true, (65983/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 85, 38, 92, 48, 86, 5], ⟨579, true, (3083/20000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (3083/20000)⟩, ⟨468, true, (65983/500000)⟩, ⟨457, false, (67293/250000)⟩, ⟨357, false, (535793/1000000)⟩, ⟨26, true, (46229/250000)⟩, ⟨247, false, (234413/500000)⟩, ⟨569, true, (3067/20000)⟩, ⟨378, true, (184647/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨579, true, (3083/20000)⟩, ⟨468, true, (65983/500000)⟩, ⟨457, false, (67293/250000)⟩, ⟨357, false, (535793/1000000)⟩, ⟨26, true, (46229/250000)⟩, ⟨247, false, (234413/500000)⟩, ⟨569, true, (3067/20000)⟩, ⟨378, true, (184647/1000000)⟩, ⟨368, true, (122173/1000000)⟩, ⟨457, true, (37227/200000)⟩, ⟨169, true, (187281/1000000)⟩, ⟨136, false, (463721/1000000)⟩, ⟨789, true, (295201/1000000)⟩, ⟨578, true, (330143/1000000)⟩, ⟨136, true, (291721/1000000)⟩, ⟨128, true, (242629/500000)⟩, ⟨247, true, (146079/500000)⟩, ⟨18, true, (228633/500000)⟩, ⟨56, true, (29619/100000)⟩, ⟨49, true, (502839/1000000)⟩, ⟨34, true, (481677/1000000)⟩, ⟨479, true, (266177/1000000)⟩, ⟨68, true, (216459/1000000)⟩, ⟨267, true, (53079/500000)⟩, ⟨36, true, (263627/1000000)⟩, ⟨147, true, (174997/1000000)⟩, ⟨157, true, (242439/1000000)⟩, ⟨679, true, (109201/1000000)⟩, ⟨567, true, (11019/100000)⟩, ⟨367, true, (105721/1000000)⟩, ⟨345, true, (2012/15625)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 45, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [66, 29], ⟨35, true, (705571/1000000)⟩⟩, ⟨.polynomial 62, [56, 28], ⟨249, true, (709051/1000000)⟩⟩, ⟨.polynomial 63, [25, 51], ⟨289, true, (88251/125000)⟩⟩, ⟨.polynomial 0, [31, 55], ⟨135, true, (17751/25000)⟩⟩, ⟨.polynomial 1, [8, 74, 68], ⟨24, true, (92729/250000)⟩⟩, ⟨.polynomial 65, [74, 73, 14], ⟨45, true, (74427/200000)⟩⟩, ⟨.polynomial 67, [76, 28, 7], ⟨48, true, (17657/40000)⟩⟩, ⟨.polynomial 70, [70, 69, 7], ⟨259, true, (6803/20000)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (6803/20000)⟩, ⟨48, true, (17657/40000)⟩, ⟨45, true, (74427/200000)⟩, ⟨24, true, (92729/250000)⟩, ⟨135, true, (17751/25000)⟩, ⟨289, true, (88251/125000)⟩, ⟨249, true, (709051/1000000)⟩, ⟨35, true, (705571/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 72, [68, 66, 14], ⟨359, true, (6787/20000)⟩⟩, ⟨.polynomial 73, [68, 16, 59], ⟨138, true, (370647/1000000)⟩⟩, ⟨.polynomial 75, [65, 11, 59], ⟨478, true, (158983/500000)⟩⟩, ⟨.polynomial 77, [62, 21, 59], ⟨189, true, (373281/1000000)⟩⟩, ⟨.polynomial 12, [42, 2, 73, 8, 47], ⟨358, true, (129791/1000000)⟩⟩, ⟨.polynomial 96, [12, 70, 7, 0, 54], ⟨345, true, (129969/1000000)⟩⟩, ⟨.polynomial 97, [32, 22, 36, 74, 59], ⟨568, true, (64329/500000)⟩⟩, ⟨.polynomial 79, [84, 78, 83, 31, 17], ⟨27, true, (133073/1000000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (133073/1000000)⟩, ⟨568, true, (64329/500000)⟩, ⟨345, true, (129969/1000000)⟩, ⟨358, true, (129791/1000000)⟩, ⟨189, true, (373281/1000000)⟩, ⟨478, true, (158983/500000)⟩, ⟨138, true, (370647/1000000)⟩, ⟨359, true, (6787/20000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [85, 42, 84, 41, 18], ⟨17, true, (5769/40000)⟩⟩, ⟨.polynomial 81, [86, 30, 85, 6, 19], ⟨78, true, (55981/250000)⟩⟩, ⟨.polynomial 82, [87, 18, 86, 39, 20], ⟨79, true, (18153/125000)⟩⟩, ⟨.polynomial 83, [31, 14, 16, 88, 81, 12, 61], ⟨278, true, (131587/500000)⟩⟩, ⟨.polynomial 84, [34, 89, 72, 40, 79, 90, 64], ⟨367, true, (107007/1000000)⟩⟩, ⟨.polynomial 98, [75, 90, 73, 15, 47, 91, 65], ⟨567, true, (22129/200000)⟩⟩, ⟨.polynomial 85, [71, 41, 34, 92, 70, 91, 65], ⟨679, true, (2201/20000)⟩⟩, ⟨.polynomial 86, [40, 85, 11, 7, 90, 3, 63], ⟨127, true, (26623/200000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (26623/200000)⟩, ⟨679, true, (2201/20000)⟩, ⟨567, true, (22129/200000)⟩, ⟨367, true, (107007/1000000)⟩, ⟨278, true, (131587/500000)⟩, ⟨79, true, (18153/125000)⟩, ⟨78, true, (55981/250000)⟩, ⟨17, true, (5769/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 99, [76, 10, 79, 20, 49, 84, 27], ⟨146, true, (176179/1000000)⟩⟩, ⟨.polynomial 100, [19, 33, 82, 49, 18, 85, 66], ⟨346, true, (3167/25000)⟩⟩, ⟨.polynomial 30, [25, 78, 86, 9, 44, 85, 71], ⟨157, true, (121739/500000)⟩⟩, ⟨.polynomial 104, [21, 77, 84, 10, 20, 0, 68], ⟨147, true, (177409/1000000)⟩⟩, ⟨.polynomial 101, [27, 79, 88, 45, 46, 18, 60], ⟨36, true, (266031/1000000)⟩⟩, ⟨.polynomial 88, [93, 79, 84, 44, 45, 80, 62], ⟨267, true, (107503/1000000)⟩⟩, ⟨.polynomial 89, [24, 79, 98, 31, 99, 15, 32], ⟨68, true, (10931/50000)⟩⟩, ⟨.polynomial 37, [47, 79, 93, 32, 29, 80, 68], ⟨479, true, (26741/100000)⟩⟩]
def state38 : List Endpoint := [⟨479, true, (26741/100000)⟩, ⟨68, true, (10931/50000)⟩, ⟨267, true, (107503/1000000)⟩, ⟨36, true, (266031/1000000)⟩, ⟨147, true, (177409/1000000)⟩, ⟨157, true, (121739/500000)⟩, ⟨346, true, (3167/25000)⟩, ⟨146, true, (176179/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨479, true, (26741/100000)⟩, ⟨68, true, (10931/50000)⟩, ⟨267, true, (107503/1000000)⟩, ⟨36, true, (266031/1000000)⟩, ⟨147, true, (177409/1000000)⟩, ⟨157, true, (121739/500000)⟩, ⟨346, true, (3167/25000)⟩, ⟨146, true, (176179/1000000)⟩, ⟨127, true, (26623/200000)⟩, ⟨679, true, (2201/20000)⟩, ⟨567, true, (22129/200000)⟩, ⟨367, true, (107007/1000000)⟩, ⟨278, true, (131587/500000)⟩, ⟨79, true, (18153/125000)⟩, ⟨78, true, (55981/250000)⟩, ⟨17, true, (5769/40000)⟩, ⟨568, true, (64329/500000)⟩, ⟨345, true, (129969/1000000)⟩, ⟨189, true, (373281/1000000)⟩, ⟨478, true, (158983/500000)⟩, ⟨138, true, (370647/1000000)⟩, ⟨359, true, (6787/20000)⟩, ⟨259, true, (6803/20000)⟩, ⟨45, true, (74427/200000)⟩, ⟨24, true, (92729/250000)⟩, ⟨135, true, (17751/25000)⟩, ⟨579, true, (3083/20000)⟩, ⟨468, true, (65983/500000)⟩, ⟨247, false, (234413/500000)⟩, ⟨136, false, (463721/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 37, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 102, [3, 69, 6], ⟨34, true, (485711/1000000)⟩⟩, ⟨.polynomial 41, [70, 2, 28], ⟨48, true, (221793/500000)⟩⟩, ⟨.polynomial 90, [70, 15, 2], ⟨49, true, (252817/500000)⟩⟩, ⟨.polynomial 42, [70, 68, 13], ⟨56, true, (59329/200000)⟩⟩, ⟨.polynomial 91, [19, 18, 53], ⟨18, true, (461149/1000000)⟩⟩, ⟨.polynomial 45, [68, 7, 59], ⟨247, true, (293503/1000000)⟩⟩, ⟨.polynomial 92, [14, 8, 57], ⟨126, true, (166809/500000)⟩⟩, ⟨.polynomial 103, [15, 19, 56], ⟨128, true, (489289/1000000)⟩⟩]
def state39 : List Endpoint := [⟨128, true, (489289/1000000)⟩, ⟨126, true, (166809/500000)⟩, ⟨247, true, (293503/1000000)⟩, ⟨18, true, (461149/1000000)⟩, ⟨56, true, (59329/200000)⟩, ⟨49, true, (252817/500000)⟩, ⟨48, true, (221793/500000)⟩, ⟨34, true, (485711/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 93, [67, 19, 18], ⟨357, true, (77663/250000)⟩⟩, ⟨.polynomial 51, [67, 20, 60], ⟨136, true, (293007/1000000)⟩⟩, ⟨.polynomial 105, [39, 43, 60], ⟨138, false, (586573/1000000)⟩⟩, ⟨.polynomial 94, [21, 27, 59], ⟨578, true, (332303/1000000)⟩⟩, ⟨.polynomial 55, [60, 21, 59], ⟨789, true, (5921/20000)⟩⟩, ⟨.polynomial 56, [11, 59], ⟨248, true, (92287/500000)⟩⟩, ⟨.polynomial 95, [9, 3], ⟨13, true, (196733/1000000)⟩⟩, ⟨.polynomial 60, [32], ⟨135, false, (870031/1000000)⟩⟩]
def state40 : List Endpoint := [⟨135, false, (870031/1000000)⟩, ⟨13, true, (196733/1000000)⟩, ⟨248, true, (92287/500000)⟩, ⟨789, true, (5921/20000)⟩, ⟨578, true, (332303/1000000)⟩, ⟨138, false, (586573/1000000)⟩, ⟨136, true, (293007/1000000)⟩, ⟨357, true, (77663/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [41], ⟨345, false, (7249/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [62, 76, 13, 20, 2, 1], ⟨136, false, (92477/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 34, 19, 14, 84, 70, 36], ⟨169, true, (187859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 6, 32, 33, 42, 75, 74], ⟨457, true, (93641/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 27, 13, 83, 84, 80, 40], ⟨368, true, (122459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 25, 29, 15, 85, 81, 41], ⟨378, true, (46493/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [50, 76, 24, 85, 44, 77, 48], ⟨569, true, (38539/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [58, 10, 84, 35, 9, 60], ⟨247, false, (23393/50000)⟩⟩]
def state41 : List Endpoint := [⟨247, false, (23393/50000)⟩, ⟨569, true, (38539/250000)⟩, ⟨378, true, (46493/250000)⟩, ⟨368, true, (122459/1000000)⟩, ⟨457, true, (93641/500000)⟩, ⟨169, true, (187859/1000000)⟩, ⟨136, false, (92477/200000)⟩, ⟨345, false, (7249/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 31, 14, 30, 95, 48, 94], ⟨26, true, (37181/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 30, 83, 16, 9], ⟨357, false, (533553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 31, 84, 17, 9, 56], ⟨457, false, (268803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 37, 38, 86, 87, 83, 46], ⟨468, true, (33053/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 79, 39, 86, 49, 80, 5], ⟨579, true, (154849/1000000)⟩⟩, ⟨.polynomial 61, [94, 40], ⟨35, true, (706857/1000000)⟩⟩, ⟨.polynomial 62, [84, 39], ⟨249, true, (7099/10000)⟩⟩, ⟨.polynomial 63, [33, 79], ⟨289, true, (707353/1000000)⟩⟩]
def state42 : List Endpoint := [⟨289, true, (707353/1000000)⟩, ⟨249, true, (7099/10000)⟩, ⟨35, true, (706857/1000000)⟩, ⟨579, true, (154849/1000000)⟩, ⟨468, true, (33053/250000)⟩, ⟨457, false, (268803/1000000)⟩, ⟨357, false, (533553/1000000)⟩, ⟨26, true, (37181/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [42, 83], ⟨135, true, (142099/200000)⟩⟩, ⟨.polynomial 1, [8, 102, 96], ⟨24, true, (74381/200000)⟩⟩, ⟨.polynomial 65, [102, 101, 14], ⟨45, true, (186641/500000)⟩⟩, ⟨.polynomial 67, [104, 36, 7], ⟨48, true, (55479/125000)⟩⟩, ⟨.polynomial 70, [98, 97, 7], ⟨259, true, (340849/1000000)⟩⟩, ⟨.polynomial 72, [96, 94, 14], ⟨359, true, (85039/250000)⟩⟩, ⟨.polynomial 73, [96, 16, 87], ⟨138, true, (92993/250000)⟩⟩, ⟨.polynomial 75, [93, 11, 87], ⟨478, true, (79553/250000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (79553/250000)⟩, ⟨138, true, (92993/250000)⟩, ⟨359, true, (85039/250000)⟩, ⟨259, true, (340849/1000000)⟩, ⟨48, true, (55479/125000)⟩, ⟨45, true, (186641/500000)⟩, ⟨24, true, (74381/200000)⟩, ⟨135, true, (142099/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨478, true, (79553/250000)⟩, ⟨138, true, (92993/250000)⟩, ⟨359, true, (85039/250000)⟩, ⟨259, true, (340849/1000000)⟩, ⟨48, true, (55479/125000)⟩, ⟨45, true, (186641/500000)⟩, ⟨24, true, (74381/200000)⟩, ⟨135, true, (142099/200000)⟩, ⟨289, true, (707353/1000000)⟩, ⟨249, true, (7099/10000)⟩, ⟨35, true, (706857/1000000)⟩, ⟨579, true, (154849/1000000)⟩, ⟨468, true, (33053/250000)⟩, ⟨457, false, (268803/1000000)⟩, ⟨357, false, (533553/1000000)⟩, ⟨247, false, (23393/50000)⟩, ⟨368, true, (122459/1000000)⟩, ⟨169, true, (187859/1000000)⟩, ⟨136, false, (92477/200000)⟩, ⟨789, true, (5921/20000)⟩, ⟨578, true, (332303/1000000)⟩, ⟨136, true, (293007/1000000)⟩, ⟨128, true, (489289/1000000)⟩, ⟨247, true, (293503/1000000)⟩, ⟨18, true, (461149/1000000)⟩, ⟨56, true, (59329/200000)⟩, ⟨49, true, (252817/500000)⟩, ⟨34, true, (485711/1000000)⟩, ⟨479, true, (26741/100000)⟩, ⟨68, true, (10931/50000)⟩, ⟨36, true, (266031/1000000)⟩, ⟨147, true, (177409/1000000)⟩, ⟨157, true, (121739/500000)⟩, ⟨345, true, (129969/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 27, 28, 30, 32, 34, 35, 36, 37, 39, 40, 41, 43, 44, 45, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 77, [54, 17, 51], ⟨189, true, (373859/1000000)⟩⟩, ⟨.polynomial 12, [34, 2, 65, 8, 39], ⟨358, true, (130543/1000000)⟩⟩, ⟨.polynomial 96, [12, 62, 7, 0, 46], ⟨345, true, (32649/250000)⟩⟩, ⟨.polynomial 97, [28, 19, 32, 66, 51], ⟨568, true, (64719/500000)⟩⟩, ⟨.polynomial 79, [76, 70, 75, 27, 17], ⟨27, true, (133721/1000000)⟩⟩, ⟨.polynomial 80, [77, 37, 76, 36, 18], ⟨17, true, (145617/1000000)⟩⟩, ⟨.polynomial 81, [78, 26, 77, 6, 19], ⟨78, true, (28133/125000)⟩⟩, ⟨.polynomial 82, [79, 18, 78, 35, 20], ⟨79, true, (36523/250000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (36523/250000)⟩, ⟨78, true, (28133/125000)⟩, ⟨17, true, (145617/1000000)⟩, ⟨27, true, (133721/1000000)⟩, ⟨568, true, (64719/500000)⟩, ⟨345, true, (32649/250000)⟩, ⟨358, true, (130543/1000000)⟩, ⟨189, true, (373859/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 83, [27, 14, 16, 80, 73, 12, 53], ⟨278, true, (264339/1000000)⟩⟩, ⟨.polynomial 84, [30, 81, 64, 36, 71, 82, 56], ⟨367, true, (6729/62500)⟩⟩, ⟨.polynomial 98, [67, 82, 65, 15, 42, 83, 57], ⟨567, true, (22183/200000)⟩⟩, ⟨.polynomial 85, [63, 37, 30, 84, 62, 83, 57], ⟨679, true, (221/2000)⟩⟩, ⟨.polynomial 86, [36, 77, 11, 7, 82, 3, 55], ⟨127, true, (67007/500000)⟩⟩, ⟨.polynomial 99, [68, 10, 71, 20, 44, 76, 27], ⟨146, true, (177527/1000000)⟩⟩, ⟨.polynomial 100, [19, 30, 74, 44, 18, 77, 58], ⟨346, true, (7967/62500)⟩⟩, ⟨.polynomial 30, [25, 70, 78, 9, 40, 77, 63], ⟨157, true, (244143/1000000)⟩⟩]
def state45 : List Endpoint := [⟨157, true, (244143/1000000)⟩, ⟨346, true, (7967/62500)⟩, ⟨146, true, (177527/1000000)⟩, ⟨127, true, (67007/500000)⟩, ⟨679, true, (221/2000)⟩, ⟨567, true, (22183/200000)⟩, ⟨367, true, (6729/62500)⟩, ⟨278, true, (264339/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 104, [21, 69, 76, 10, 20, 0, 60], ⟨147, true, (44671/250000)⟩⟩, ⟨.polynomial 101, [27, 71, 80, 41, 42, 18, 52], ⟨36, true, (33413/125000)⟩⟩, ⟨.polynomial 88, [85, 71, 76, 40, 41, 72, 54], ⟨267, true, (108167/1000000)⟩⟩, ⟨.polynomial 89, [24, 71, 90, 31, 91, 15, 32], ⟨68, true, (27459/125000)⟩⟩, ⟨.polynomial 37, [43, 71, 85, 32, 29, 72, 60], ⟨479, true, (133993/500000)⟩⟩, ⟨.polynomial 102, [3, 94, 6], ⟨34, true, (15243/31250)⟩⟩, ⟨.polynomial 41, [95, 2, 34], ⟨48, true, (111221/250000)⟩⟩, ⟨.polynomial 90, [95, 15, 2], ⟨49, true, (253539/500000)⟩⟩]
def state46 : List Endpoint := [⟨49, true, (253539/500000)⟩, ⟨48, true, (111221/250000)⟩, ⟨34, true, (15243/31250)⟩, ⟨479, true, (133993/500000)⟩, ⟨68, true, (27459/125000)⟩, ⟨267, true, (108167/1000000)⟩, ⟨36, true, (33413/125000)⟩, ⟨147, true, (44671/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [95, 93, 13], ⟨56, true, (59383/200000)⟩⟩, ⟨.polynomial 91, [19, 18, 78], ⟨18, true, (463681/1000000)⟩⟩, ⟨.polynomial 45, [93, 7, 84], ⟨247, true, (294167/1000000)⟩⟩, ⟨.polynomial 92, [14, 8, 82], ⟨126, true, (335181/1000000)⟩⟩, ⟨.polynomial 103, [15, 19, 81], ⟨128, true, (491353/1000000)⟩⟩, ⟨.polynomial 93, [92, 19, 18], ⟨357, true, (311579/1000000)⟩⟩, ⟨.polynomial 51, [92, 20, 85], ⟨136, true, (9177/31250)⟩⟩, ⟨.polynomial 105, [49, 68, 85], ⟨138, false, (585237/1000000)⟩⟩]
def state47 : List Endpoint := [⟨138, false, (585237/1000000)⟩, ⟨136, true, (9177/31250)⟩, ⟨357, true, (311579/1000000)⟩, ⟨128, true, (491353/1000000)⟩, ⟨126, true, (335181/1000000)⟩, ⟨247, true, (294167/1000000)⟩, ⟨18, true, (463681/1000000)⟩, ⟨56, true, (59383/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 94, [21, 28, 84], ⟨578, true, (333353/1000000)⟩⟩, ⟨.polynomial 55, [85, 21, 84], ⟨789, true, (593/2000)⟩⟩, ⟨.polynomial 56, [11, 84], ⟨248, true, (92557/500000)⟩⟩, ⟨.polynomial 95, [9, 3], ⟨13, true, (99209/500000)⟩⟩, ⟨.polynomial 60, [33], ⟨135, false, (217351/250000)⟩⟩, ⟨.polynomial 60, [44], ⟨345, false, (57901/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [87, 101, 13, 20, 2, 1], ⟨136, false, (46159/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 35, 19, 14, 109, 95, 38], ⟨169, true, (188141/1000000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (188141/1000000)⟩, ⟨136, false, (46159/100000)⟩, ⟨345, false, (57901/200000)⟩, ⟨135, false, (217351/250000)⟩, ⟨13, true, (99209/500000)⟩, ⟨248, true, (92557/500000)⟩, ⟨789, true, (593/2000)⟩, ⟨578, true, (333353/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨169, true, (188141/1000000)⟩, ⟨136, false, (46159/100000)⟩, ⟨345, false, (57901/200000)⟩, ⟨135, false, (217351/250000)⟩, ⟨248, true, (92557/500000)⟩, ⟨789, true, (593/2000)⟩, ⟨578, true, (333353/1000000)⟩, ⟨136, true, (9177/31250)⟩, ⟨357, true, (311579/1000000)⟩, ⟨128, true, (491353/1000000)⟩, ⟨126, true, (335181/1000000)⟩, ⟨247, true, (294167/1000000)⟩, ⟨18, true, (463681/1000000)⟩, ⟨56, true, (59383/200000)⟩, ⟨49, true, (253539/500000)⟩, ⟨34, true, (15243/31250)⟩, ⟨479, true, (133993/500000)⟩, ⟨68, true, (27459/125000)⟩, ⟨267, true, (108167/1000000)⟩, ⟨36, true, (33413/125000)⟩, ⟨147, true, (44671/250000)⟩, ⟨157, true, (244143/1000000)⟩, ⟨346, true, (7967/62500)⟩, ⟨146, true, (177527/1000000)⟩, ⟨127, true, (67007/500000)⟩, ⟨679, true, (221/2000)⟩, ⟨567, true, (22183/200000)⟩, ⟨367, true, (6729/62500)⟩, ⟨278, true, (264339/1000000)⟩, ⟨79, true, (36523/250000)⟩, ⟨78, true, (28133/125000)⟩, ⟨345, true, (32649/250000)⟩, ⟨478, true, (79553/250000)⟩, ⟨138, true, (92993/250000)⟩, ⟨359, true, (85039/250000)⟩, ⟨259, true, (340849/1000000)⟩, ⟨45, true, (186641/500000)⟩, ⟨24, true, (74381/200000)⟩, ⟨579, true, (154849/1000000)⟩, ⟨247, false, (23393/50000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 40, 41, 42, 43, 45, 46, 51, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [49, 5, 29, 30, 36, 66, 65], ⟨457, true, (187813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 24, 11, 74, 75, 71, 34], ⟨368, true, (613/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 22, 26, 13, 76, 72, 35], ⟨378, true, (186627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [42, 67, 21, 76, 38, 68, 41], ⟨569, true, (483/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [49, 9, 75, 32, 8, 51], ⟨247, false, (467353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 28, 12, 27, 86, 42, 85], ⟨26, true, (37289/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 27, 74, 14, 9], ⟨357, false, (532261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 28, 75, 15, 9, 47], ⟨457, false, (67159/250000)⟩⟩]
def state49 : List Endpoint := [⟨457, false, (67159/250000)⟩, ⟨357, false, (532261/1000000)⟩, ⟨26, true, (37289/200000)⟩, ⟨247, false, (467353/1000000)⟩, ⟨569, true, (483/3125)⟩, ⟨378, true, (186627/1000000)⟩, ⟨368, true, (613/5000)⟩, ⟨457, true, (187813/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 34, 35, 77, 78, 74, 40], ⟨468, true, (2647/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 70, 36, 77, 43, 71, 5], ⟨579, true, (155199/1000000)⟩⟩, ⟨.polynomial 61, [85, 37], ⟨35, true, (353757/500000)⟩⟩, ⟨.polynomial 62, [75, 36], ⟨249, true, (14207/20000)⟩⟩, ⟨.polynomial 63, [30, 70], ⟨289, true, (708017/1000000)⟩⟩, ⟨.polynomial 0, [39, 74], ⟨135, true, (142153/200000)⟩⟩, ⟨.polynomial 1, [8, 93, 87], ⟨24, true, (74489/200000)⟩⟩, ⟨.polynomial 65, [93, 92, 14], ⟨45, true, (373813/1000000)⟩⟩]
def state50 : List Endpoint := [⟨45, true, (373813/1000000)⟩, ⟨24, true, (74489/200000)⟩, ⟨135, true, (142153/200000)⟩, ⟨289, true, (708017/1000000)⟩, ⟨249, true, (14207/20000)⟩, ⟨35, true, (353757/500000)⟩, ⟨579, true, (155199/1000000)⟩, ⟨468, true, (2647/20000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 67, [95, 33, 7], ⟨48, true, (222511/500000)⟩⟩, ⟨.polynomial 70, [89, 88, 7], ⟨259, true, (341199/1000000)⟩⟩, ⟨.polynomial 72, [87, 85, 14], ⟨359, true, (4257/12500)⟩⟩, ⟨.polynomial 73, [87, 16, 78], ⟨138, true, (372627/1000000)⟩⟩, ⟨.polynomial 75, [84, 11, 78], ⟨478, true, (6367/20000)⟩⟩, ⟨.polynomial 77, [81, 21, 78], ⟨189, true, (374141/1000000)⟩⟩, ⟨.polynomial 12, [53, 2, 92, 8, 66], ⟨358, true, (16367/125000)⟩⟩, ⟨.polynomial 96, [12, 89, 7, 0, 73], ⟨345, true, (4091/31250)⟩⟩]
def state51 : List Endpoint := [⟨345, true, (4091/31250)⟩, ⟨358, true, (16367/125000)⟩, ⟨189, true, (374141/1000000)⟩, ⟨478, true, (6367/20000)⟩, ⟨138, true, (372627/1000000)⟩, ⟨359, true, (4257/12500)⟩, ⟨259, true, (341199/1000000)⟩, ⟨48, true, (222511/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 97, [37, 22, 41, 93, 78], ⟨568, true, (16229/125000)⟩⟩, ⟨.polynomial 79, [103, 97, 102, 36, 17], ⟨27, true, (67017/500000)⟩⟩, ⟨.polynomial 80, [104, 47, 103, 46, 18], ⟨17, true, (146379/1000000)⟩⟩, ⟨.polynomial 81, [105, 33, 104, 6, 19], ⟨78, true, (45123/200000)⟩⟩, ⟨.polynomial 82, [106, 18, 105, 44, 20], ⟨79, true, (146503/1000000)⟩⟩, ⟨.polynomial 83, [34, 14, 16, 107, 100, 12, 80], ⟨278, true, (264947/1000000)⟩⟩, ⟨.polynomial 84, [37, 108, 91, 45, 98, 109, 83], ⟨367, true, (27/250)⟩⟩, ⟨.polynomial 98, [94, 109, 92, 15, 52, 110, 84], ⟨567, true, (111063/1000000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (111063/1000000)⟩, ⟨367, true, (27/250)⟩, ⟨278, true, (264947/1000000)⟩, ⟨79, true, (146503/1000000)⟩, ⟨78, true, (45123/200000)⟩, ⟨17, true, (146379/1000000)⟩, ⟨27, true, (67017/500000)⟩, ⟨568, true, (16229/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨567, true, (111063/1000000)⟩, ⟨367, true, (27/250)⟩, ⟨278, true, (264947/1000000)⟩, ⟨79, true, (146503/1000000)⟩, ⟨78, true, (45123/200000)⟩, ⟨17, true, (146379/1000000)⟩, ⟨27, true, (67017/500000)⟩, ⟨568, true, (16229/125000)⟩, ⟨345, true, (4091/31250)⟩, ⟨189, true, (374141/1000000)⟩, ⟨478, true, (6367/20000)⟩, ⟨138, true, (372627/1000000)⟩, ⟨359, true, (4257/12500)⟩, ⟨259, true, (341199/1000000)⟩, ⟨48, true, (222511/500000)⟩, ⟨45, true, (373813/1000000)⟩, ⟨24, true, (74489/200000)⟩, ⟨135, true, (142153/200000)⟩, ⟨249, true, (14207/20000)⟩, ⟨35, true, (353757/500000)⟩, ⟨579, true, (155199/1000000)⟩, ⟨468, true, (2647/20000)⟩, ⟨457, false, (67159/250000)⟩, ⟨357, false, (532261/1000000)⟩, ⟨247, false, (467353/1000000)⟩, ⟨368, true, (613/5000)⟩, ⟨136, false, (46159/100000)⟩, ⟨789, true, (593/2000)⟩, ⟨128, true, (491353/1000000)⟩, ⟨247, true, (294167/1000000)⟩, ⟨18, true, (463681/1000000)⟩, ⟨56, true, (59383/200000)⟩, ⟨49, true, (253539/500000)⟩, ⟨36, true, (33413/125000)⟩, ⟨147, true, (44671/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (149930750554349/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 30, 33, 37, 41, 43, 44, 45, 46, 51, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 85, [53, 32, 27, 74, 52, 73, 47], ⟨679, true, (55367/500000)⟩⟩, ⟨.polynomial 86, [31, 67, 10, 7, 72, 3, 45], ⟨127, true, (33631/250000)⟩⟩, ⟨.polynomial 99, [58, 10, 61, 19, 36, 66, 25], ⟨146, true, (178283/1000000)⟩⟩, ⟨.polynomial 100, [18, 28, 64, 36, 17, 67, 48], ⟨346, true, (31967/250000)⟩⟩, ⟨.polynomial 30, [23, 60, 68, 9, 35, 67, 53], ⟨157, true, (122251/500000)⟩⟩, ⟨.polynomial 104, [20, 59, 66, 10, 19, 0, 50], ⟨147, true, (35867/200000)⟩⟩, ⟨.polynomial 101, [25, 61, 70, 36, 37, 17, 42], ⟨36, true, (134013/500000)⟩⟩, ⟨.polynomial 88, [75, 61, 66, 35, 36, 62, 44], ⟨267, true, (13563/125000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (13563/125000)⟩, ⟨36, true, (134013/500000)⟩, ⟨147, true, (35867/200000)⟩, ⟨157, true, (122251/500000)⟩, ⟨346, true, (31967/250000)⟩, ⟨146, true, (178283/1000000)⟩, ⟨127, true, (33631/250000)⟩, ⟨679, true, (55367/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 89, [23, 61, 80, 29, 81, 15, 30], ⟨68, true, (220177/1000000)⟩⟩, ⟨.polynomial 37, [38, 61, 75, 30, 27, 62, 50], ⟨479, true, (268281/1000000)⟩⟩, ⟨.polynomial 102, [3, 84, 6], ⟨34, true, (244447/500000)⟩⟩, ⟨.polynomial 41, [85, 2, 32], ⟨48, true, (445527/1000000)⟩⟩, ⟨.polynomial 90, [85, 15, 2], ⟨49, true, (63473/125000)⟩⟩, ⟨.polynomial 42, [85, 83, 13], ⟨56, true, (297063/1000000)⟩⟩, ⟨.polynomial 91, [19, 18, 68], ⟨18, true, (232497/500000)⟩⟩, ⟨.polynomial 45, [83, 7, 74], ⟨247, true, (36813/125000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (36813/125000)⟩, ⟨18, true, (232497/500000)⟩, ⟨56, true, (297063/1000000)⟩, ⟨49, true, (63473/125000)⟩, ⟨48, true, (445527/1000000)⟩, ⟨34, true, (244447/500000)⟩, ⟨479, true, (268281/1000000)⟩, ⟨68, true, (220177/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 92, [14, 8, 72], ⟨126, true, (84007/250000)⟩⟩, ⟨.polynomial 103, [15, 19, 71], ⟨128, true, (492471/1000000)⟩⟩, ⟨.polynomial 93, [82, 19, 18], ⟨357, true, (312063/1000000)⟩⟩, ⟨.polynomial 51, [82, 20, 75], ⟨136, true, (147/500)⟩⟩, ⟨.polynomial 105, [46, 58, 75], ⟨138, false, (292221/500000)⟩⟩, ⟨.polynomial 94, [21, 28, 74], ⟨578, true, (66779/200000)⟩⟩, ⟨.polynomial 55, [75, 21, 74], ⟨789, true, (148367/500000)⟩⟩, ⟨.polynomial 56, [11, 74], ⟨248, true, (92691/500000)⟩⟩]
def state55 : List Endpoint := [⟨248, true, (92691/500000)⟩, ⟨789, true, (148367/500000)⟩, ⟨578, true, (66779/200000)⟩, ⟨138, false, (292221/500000)⟩, ⟨136, true, (147/500)⟩, ⟨357, true, (312063/1000000)⟩, ⟨128, true, (492471/1000000)⟩, ⟨126, true, (84007/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 95, [9, 3], ⟨13, true, (199341/1000000)⟩⟩, ⟨.polynomial 60, [33], ⟨135, false, (27159/31250)⟩⟩, ⟨.polynomial 60, [43], ⟨345, false, (57847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 91, 13, 20, 2, 1], ⟨136, false, (46117/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 35, 19, 14, 99, 85, 37], ⟨169, true, (47071/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [73, 6, 32, 33, 44, 90, 89], ⟨457, true, (47017/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 27, 13, 98, 99, 95, 41], ⟨368, true, (122669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 25, 29, 15, 100, 96, 42], ⟨378, true, (37391/200000)⟩⟩]
def state56 : List Endpoint := [⟨378, true, (37391/200000)⟩, ⟨368, true, (122669/1000000)⟩, ⟨457, true, (47017/250000)⟩, ⟨169, true, (47071/250000)⟩, ⟨136, false, (46117/100000)⟩, ⟨345, false, (57847/200000)⟩, ⟨135, false, (27159/31250)⟩, ⟨13, true, (199341/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [56, 91, 24, 100, 45, 92, 52], ⟨569, true, (154767/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [73, 10, 99, 35, 9, 75], ⟨247, false, (467091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [73, 31, 14, 30, 110, 50, 109], ⟨26, true, (186733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 30, 98, 16, 9], ⟨357, false, (265793/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 31, 99, 17, 9, 71], ⟨457, false, (268539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 37, 38, 101, 102, 98, 47], ⟨468, true, (16553/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 94, 39, 101, 50, 95, 5], ⟨579, true, (155379/1000000)⟩⟩, ⟨.polynomial 61, [109, 40], ⟨35, true, (14157/20000)⟩⟩]
def state57 : List Endpoint := [⟨35, true, (14157/20000)⟩, ⟨579, true, (155379/1000000)⟩, ⟨468, true, (16553/125000)⟩, ⟨457, false, (268539/1000000)⟩, ⟨357, false, (265793/500000)⟩, ⟨26, true, (186733/1000000)⟩, ⟨247, false, (467091/1000000)⟩, ⟨569, true, (154767/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨35, true, (14157/20000)⟩, ⟨579, true, (155379/1000000)⟩, ⟨468, true, (16553/125000)⟩, ⟨457, false, (268539/1000000)⟩, ⟨357, false, (265793/500000)⟩, ⟨26, true, (186733/1000000)⟩, ⟨247, false, (467091/1000000)⟩, ⟨569, true, (154767/1000000)⟩, ⟨378, true, (37391/200000)⟩, ⟨368, true, (122669/1000000)⟩, ⟨457, true, (47017/250000)⟩, ⟨169, true, (47071/250000)⟩, ⟨136, false, (46117/100000)⟩, ⟨789, true, (148367/500000)⟩, ⟨578, true, (66779/200000)⟩, ⟨136, true, (147/500)⟩, ⟨128, true, (492471/1000000)⟩, ⟨247, true, (36813/125000)⟩, ⟨18, true, (232497/500000)⟩, ⟨56, true, (297063/1000000)⟩, ⟨49, true, (63473/125000)⟩, ⟨34, true, (244447/500000)⟩, ⟨479, true, (268281/1000000)⟩, ⟨68, true, (220177/1000000)⟩, ⟨267, true, (13563/125000)⟩, ⟨36, true, (134013/500000)⟩, ⟨147, true, (35867/200000)⟩, ⟨157, true, (122251/500000)⟩, ⟨679, true, (55367/500000)⟩, ⟨567, true, (111063/1000000)⟩, ⟨345, true, (4091/31250)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨268, false, (24828389451/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 20, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 39, 40, 48, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 62, [52, 28], ⟨249, true, (88823/125000)⟩⟩, ⟨.polynomial 63, [25, 47], ⟨289, true, (354177/500000)⟩⟩, ⟨.polynomial 0, [31, 51], ⟨135, true, (710913/1000000)⟩⟩, ⟨.polynomial 1, [8, 70, 64], ⟨24, true, (372733/1000000)⟩⟩, ⟨.polynomial 65, [70, 69, 14], ⟨45, true, (93517/250000)⟩⟩, ⟨.polynomial 67, [72, 28, 7], ⟨48, true, (445601/1000000)⟩⟩, ⟨.polynomial 70, [66, 65, 7], ⟨259, true, (341379/1000000)⟩⟩, ⟨.polynomial 72, [64, 62, 14], ⟨359, true, (340767/1000000)⟩⟩]
def state58 : List Endpoint := [⟨359, true, (340767/1000000)⟩, ⟨259, true, (341379/1000000)⟩, ⟨48, true, (445601/1000000)⟩, ⟨45, true, (93517/250000)⟩, ⟨24, true, (372733/1000000)⟩, ⟨135, true, (710913/1000000)⟩, ⟨289, true, (354177/500000)⟩, ⟨249, true, (88823/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 73, [64, 16, 55], ⟨138, true, (74591/200000)⟩⟩, ⟨.polynomial 75, [61, 11, 55], ⟨478, true, (39803/125000)⟩⟩, ⟨.polynomial 77, [58, 21, 55], ⟨189, true, (93571/250000)⟩⟩, ⟨.polynomial 12, [41, 2, 69, 8, 46], ⟨358, true, (26227/200000)⟩⟩, ⟨.polynomial 96, [12, 66, 7, 0, 51], ⟨345, true, (131071/1000000)⟩⟩, ⟨.polynomial 97, [32, 22, 36, 70, 56], ⟨568, true, (32507/250000)⟩⟩, ⟨.polynomial 79, [80, 74, 79, 31, 17], ⟨27, true, (134199/1000000)⟩⟩, ⟨.polynomial 80, [81, 42, 80, 41, 18], ⟨17, true, (73391/500000)⟩⟩]
def state59 : List Endpoint := [⟨17, true, (73391/500000)⟩, ⟨27, true, (134199/1000000)⟩, ⟨568, true, (32507/250000)⟩, ⟨345, true, (131071/1000000)⟩, ⟨358, true, (26227/200000)⟩, ⟨189, true, (93571/250000)⟩, ⟨478, true, (39803/125000)⟩, ⟨138, true, (74591/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 81, [82, 30, 81, 6, 19], ⟨78, true, (22591/100000)⟩⟩, ⟨.polynomial 82, [83, 18, 82, 39, 20], ⟨79, true, (146721/1000000)⟩⟩, ⟨.polynomial 83, [31, 14, 16, 84, 77, 12, 58], ⟨278, true, (265261/1000000)⟩⟩, ⟨.polynomial 84, [34, 85, 68, 40, 75, 86, 61], ⟨367, true, (108179/1000000)⟩⟩, ⟨.polynomial 98, [71, 86, 69, 15, 47, 87, 62], ⟨567, true, (55569/500000)⟩⟩, ⟨.polynomial 85, [67, 41, 34, 88, 66, 87, 62], ⟨679, true, (2217/20000)⟩⟩, ⟨.polynomial 86, [40, 81, 11, 7, 86, 3, 60], ⟨127, true, (134789/1000000)⟩⟩, ⟨.polynomial 99, [72, 10, 75, 20, 49, 80, 27], ⟨146, true, (178677/1000000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (178677/1000000)⟩, ⟨127, true, (134789/1000000)⟩, ⟨679, true, (2217/20000)⟩, ⟨567, true, (55569/500000)⟩, ⟨367, true, (108179/1000000)⟩, ⟨278, true, (265261/1000000)⟩, ⟨79, true, (146721/1000000)⟩, ⟨78, true, (22591/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 100, [19, 33, 78, 49, 18, 81, 63], ⟨346, true, (128071/1000000)⟩⟩, ⟨.polynomial 30, [25, 74, 82, 9, 44, 81, 68], ⟨157, true, (24469/100000)⟩⟩, ⟨.polynomial 104, [21, 73, 80, 10, 20, 0, 65], ⟨147, true, (89831/500000)⟩⟩, ⟨.polynomial 101, [27, 75, 84, 45, 46, 18, 59], ⟨36, true, (268399/1000000)⟩⟩, ⟨.polynomial 88, [89, 75, 80, 44, 45, 76, 61], ⟨267, true, (108683/1000000)⟩⟩, ⟨.polynomial 89, [24, 75, 94, 31, 95, 15, 32], ⟨68, true, (110219/500000)⟩⟩, ⟨.polynomial 37, [47, 75, 89, 32, 29, 76, 66], ⟨479, true, (134217/500000)⟩⟩, ⟨.polynomial 102, [3, 98, 6], ⟨34, true, (48947/100000)⟩⟩]
def state61 : List Endpoint := [⟨34, true, (48947/100000)⟩, ⟨479, true, (134217/500000)⟩, ⟨68, true, (110219/500000)⟩, ⟨267, true, (108683/1000000)⟩, ⟨36, true, (268399/1000000)⟩, ⟨147, true, (89831/500000)⟩, ⟨157, true, (24469/100000)⟩, ⟨346, true, (128071/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨34, true, (48947/100000)⟩, ⟨479, true, (134217/500000)⟩, ⟨68, true, (110219/500000)⟩, ⟨267, true, (108683/1000000)⟩, ⟨36, true, (268399/1000000)⟩, ⟨147, true, (89831/500000)⟩, ⟨157, true, (24469/100000)⟩, ⟨346, true, (128071/1000000)⟩, ⟨146, true, (178677/1000000)⟩, ⟨127, true, (134789/1000000)⟩, ⟨679, true, (2217/20000)⟩, ⟨567, true, (55569/500000)⟩, ⟨367, true, (108179/1000000)⟩, ⟨278, true, (265261/1000000)⟩, ⟨79, true, (146721/1000000)⟩, ⟨78, true, (22591/100000)⟩, ⟨17, true, (73391/500000)⟩, ⟨568, true, (32507/250000)⟩, ⟨345, true, (131071/1000000)⟩, ⟨189, true, (93571/250000)⟩, ⟨478, true, (39803/125000)⟩, ⟨138, true, (74591/200000)⟩, ⟨359, true, (340767/1000000)⟩, ⟨259, true, (341379/1000000)⟩, ⟨45, true, (93517/250000)⟩, ⟨24, true, (372733/1000000)⟩, ⟨135, true, (710913/1000000)⟩, ⟨579, true, (155379/1000000)⟩, ⟨247, false, (467091/1000000)⟩, ⟨136, false, (46117/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (86340424821/400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 33, 38, 44, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 90, [63, 14, 1], ⟨49, true, (101631/200000)⟩⟩, ⟨.polynomial 42, [63, 61, 12], ⟨56, true, (148569/500000)⟩⟩, ⟨.polynomial 91, [18, 17, 47], ⟨18, true, (116423/250000)⟩⟩, ⟨.polynomial 45, [61, 6, 53], ⟨247, true, (294683/1000000)⟩⟩, ⟨.polynomial 92, [13, 7, 51], ⟨126, true, (42059/125000)⟩⟩, ⟨.polynomial 103, [14, 18, 50], ⟨128, true, (9861/20000)⟩⟩, ⟨.polynomial 93, [60, 18, 17], ⟨357, true, (312317/1000000)⟩⟩, ⟨.polynomial 51, [60, 19, 54], ⟨136, true, (294179/1000000)⟩⟩]
def state62 : List Endpoint := [⟨136, true, (294179/1000000)⟩, ⟨357, true, (312317/1000000)⟩, ⟨128, true, (9861/20000)⟩, ⟨126, true, (42059/125000)⟩, ⟨247, true, (294683/1000000)⟩, ⟨18, true, (116423/250000)⟩, ⟨56, true, (148569/500000)⟩, ⟨49, true, (101631/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 105, [37, 41, 54], ⟨138, false, (292011/500000)⟩⟩, ⟨.polynomial 94, [20, 26, 53], ⟨578, true, (167083/500000)⟩⟩, ⟨.polynomial 55, [54, 20, 53], ⟨789, true, (5937/20000)⟩⟩, ⟨.polynomial 95, [8, 2], ⟨13, true, (24979/125000)⟩⟩, ⟨.polynomial 60, [30], ⟨135, false, (868929/1000000)⟩⟩, ⟨.polynomial 60, [39], ⟨345, false, (289087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [56, 68, 12, 18, 2, 1], ⟨136, false, (115239/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [52, 32, 17, 13, 76, 63, 34], ⟨169, true, (188357/1000000)⟩⟩]
def state63 : List Endpoint := [⟨169, true, (188357/1000000)⟩, ⟨136, false, (115239/250000)⟩, ⟨345, false, (289087/1000000)⟩, ⟨135, false, (868929/1000000)⟩, ⟨13, true, (24979/125000)⟩, ⟨789, true, (5937/20000)⟩, ⟨578, true, (167083/500000)⟩, ⟨138, false, (292011/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [52, 5, 30, 31, 40, 68, 67], ⟨457, true, (188191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 25, 12, 75, 76, 72, 38], ⟨368, true, (7669/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 23, 27, 14, 77, 73, 39], ⟨378, true, (93561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [47, 69, 22, 77, 42, 70, 46], ⟨569, true, (154873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 28, 12, 27, 86, 45, 85], ⟨26, true, (186887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [8, 27, 74, 14, 8], ⟨357, false, (531239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [9, 28, 75, 15, 8, 52], ⟨457, false, (268487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 34, 35, 77, 78, 75, 43], ⟨468, true, (132463/1000000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (132463/1000000)⟩, ⟨457, false, (268487/1000000)⟩, ⟨357, false, (531239/1000000)⟩, ⟨26, true, (186887/1000000)⟩, ⟨569, true, (154873/1000000)⟩, ⟨378, true, (93561/500000)⟩, ⟨368, true, (7669/62500)⟩, ⟨457, true, (188191/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 71, 36, 77, 46, 72, 4], ⟨579, true, (155471/1000000)⟩⟩, ⟨.polynomial 61, [85, 37], ⟨35, true, (708029/1000000)⟩⟩, ⟨.polynomial 63, [29, 70], ⟨289, true, (708533/1000000)⟩⟩, ⟨.polynomial 0, [38, 74], ⟨135, true, (177747/250000)⟩⟩, ⟨.polynomial 1, [7, 92, 86], ⟨24, true, (372887/1000000)⟩⟩, ⟨.polynomial 65, [92, 91, 12], ⟨45, true, (374191/1000000)⟩⟩, ⟨.polynomial 67, [94, 32, 6], ⟨48, true, (445901/1000000)⟩⟩, ⟨.polynomial 73, [84, 12, 76], ⟨138, true, (186561/500000)⟩⟩]
def state65 : List Endpoint := [⟨138, true, (186561/500000)⟩, ⟨48, true, (445901/1000000)⟩, ⟨45, true, (374191/1000000)⟩, ⟨24, true, (372887/1000000)⟩, ⟨135, true, (177747/250000)⟩, ⟨289, true, (708533/1000000)⟩, ⟨35, true, (708029/1000000)⟩, ⟨579, true, (155471/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨138, true, (186561/500000)⟩, ⟨48, true, (445901/1000000)⟩, ⟨45, true, (374191/1000000)⟩, ⟨24, true, (372887/1000000)⟩, ⟨135, true, (177747/250000)⟩, ⟨289, true, (708533/1000000)⟩, ⟨35, true, (708029/1000000)⟩, ⟨579, true, (155471/1000000)⟩, ⟨468, true, (132463/1000000)⟩, ⟨457, false, (268487/1000000)⟩, ⟨357, false, (531239/1000000)⟩, ⟨368, true, (7669/62500)⟩, ⟨169, true, (188357/1000000)⟩, ⟨789, true, (5937/20000)⟩, ⟨578, true, (167083/500000)⟩, ⟨136, true, (294179/1000000)⟩, ⟨128, true, (9861/20000)⟩, ⟨247, true, (294683/1000000)⟩, ⟨18, true, (116423/250000)⟩, ⟨56, true, (148569/500000)⟩, ⟨49, true, (101631/200000)⟩, ⟨34, true, (48947/100000)⟩, ⟨479, true, (134217/500000)⟩, ⟨68, true, (110219/500000)⟩, ⟨36, true, (268399/1000000)⟩, ⟨147, true, (89831/500000)⟩, ⟨157, true, (24469/100000)⟩, ⟨345, true, (131071/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51608705437/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51757198041/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨156, true, (562564601249/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 21, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 50, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 75, [45, 8, 40], ⟨478, true, (318463/1000000)⟩⟩, ⟨.polynomial 77, [43, 13, 40], ⟨189, true, (374357/1000000)⟩⟩, ⟨.polynomial 12, [29, 2, 52, 6, 33], ⟨358, true, (26247/200000)⟩⟩, ⟨.polynomial 96, [9, 50, 5, 0, 37], ⟨345, true, (131151/1000000)⟩⟩, ⟨.polynomial 97, [23, 15, 27, 53, 42], ⟨568, true, (8133/62500)⟩⟩, ⟨.polynomial 79, [63, 57, 62, 22, 14], ⟨27, true, (134287/1000000)⟩⟩, ⟨.polynomial 80, [64, 32, 63, 31, 15], ⟨17, true, (146989/1000000)⟩⟩, ⟨.polynomial 81, [65, 21, 64, 6, 16], ⟨78, true, (226061/1000000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (226061/1000000)⟩, ⟨17, true, (146989/1000000)⟩, ⟨27, true, (134287/1000000)⟩, ⟨568, true, (8133/62500)⟩, ⟨345, true, (131151/1000000)⟩, ⟨358, true, (26247/200000)⟩, ⟨189, true, (374357/1000000)⟩, ⟨478, true, (318463/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 82, [66, 15, 65, 30, 17], ⟨79, true, (73417/500000)⟩⟩, ⟨.polynomial 83, [22, 12, 14, 67, 60, 10, 44], ⟨278, true, (16589/62500)⟩⟩, ⟨.polynomial 84, [25, 68, 53, 31, 58, 69, 47], ⟨367, true, (108273/1000000)⟩⟩, ⟨.polynomial 98, [55, 69, 54, 13, 37, 70, 48], ⟨567, true, (111177/1000000)⟩⟩, ⟨.polynomial 85, [52, 32, 25, 71, 51, 70, 48], ⟨679, true, (11091/100000)⟩⟩, ⟨.polynomial 86, [31, 64, 11, 7, 69, 3, 46], ⟨127, true, (134929/1000000)⟩⟩, ⟨.polynomial 99, [57, 10, 59, 18, 39, 63, 24], ⟨146, true, (89439/500000)⟩⟩, ⟨.polynomial 100, [17, 26, 62, 39, 16, 64, 49], ⟨346, true, (5127/40000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (5127/40000)⟩, ⟨146, true, (89439/500000)⟩, ⟨127, true, (134929/1000000)⟩, ⟨679, true, (11091/100000)⟩, ⟨567, true, (111177/1000000)⟩, ⟨367, true, (108273/1000000)⟩, ⟨278, true, (16589/62500)⟩, ⟨79, true, (73417/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 30, [22, 59, 65, 9, 35, 64, 54], ⟨157, true, (61197/250000)⟩⟩, ⟨.polynomial 104, [19, 58, 64, 10, 18, 0, 51], ⟨147, true, (179831/1000000)⟩⟩, ⟨.polynomial 101, [24, 60, 67, 36, 37, 18, 47], ⟨36, true, (268593/1000000)⟩⟩, ⟨.polynomial 88, [72, 60, 64, 35, 36, 61, 49], ⟨267, true, (108777/1000000)⟩⟩, ⟨.polynomial 89, [22, 60, 77, 28, 78, 15, 29], ⟨68, true, (55143/250000)⟩⟩, ⟨.polynomial 102, [2, 80, 5], ⟨34, true, (61221/125000)⟩⟩, ⟨.polynomial 42, [79, 77, 10], ⟨56, true, (297177/1000000)⟩⟩, ⟨.polynomial 92, [9, 3, 66], ⟨126, true, (168353/500000)⟩⟩]
def state68 : List Endpoint := [⟨126, true, (168353/500000)⟩, ⟨56, true, (297177/1000000)⟩, ⟨34, true, (61221/125000)⟩, ⟨68, true, (55143/250000)⟩, ⟨267, true, (108777/1000000)⟩, ⟨36, true, (268593/1000000)⟩, ⟨147, true, (179831/1000000)⟩, ⟨157, true, (61197/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨126, true, (168353/500000)⟩, ⟨56, true, (297177/1000000)⟩, ⟨34, true, (61221/125000)⟩, ⟨68, true, (55143/250000)⟩, ⟨267, true, (108777/1000000)⟩, ⟨147, true, (179831/1000000)⟩, ⟨157, true, (61197/250000)⟩, ⟨146, true, (89439/500000)⟩, ⟨679, true, (11091/100000)⟩, ⟨567, true, (111177/1000000)⟩, ⟨367, true, (108273/1000000)⟩, ⟨79, true, (73417/500000)⟩, ⟨78, true, (226061/1000000)⟩, ⟨568, true, (8133/62500)⟩, ⟨345, true, (131151/1000000)⟩, ⟨478, true, (318463/1000000)⟩, ⟨138, true, (186561/500000)⟩, ⟨45, true, (374191/1000000)⟩, ⟨135, true, (177747/250000)⟩, ⟨145, false, (153/500)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (27577183321/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 15, 16, 19, 20, 23, 24, 26, 28, 52, 56, 57, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 77, 78, 81, 82, 83] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 93, [33, 10, 9], ⟨357, true, (6249/20000)⟩⟩, ⟨.polynomial 51, [33, 11, 29], ⟨136, true, (294273/1000000)⟩⟩, ⟨.polynomial 94, [11, 15, 27], ⟨578, true, (66861/200000)⟩⟩, ⟨.polynomial 55, [28, 11, 27], ⟨789, true, (29691/100000)⟩⟩, ⟨.polynomial 60, [18], ⟨135, false, (868849/1000000)⟩⟩, ⟨.polynomial 60, [23], ⟨345, false, (72253/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [27, 2, 17, 18, 23, 37, 36], ⟨457, true, (47063/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [27, 14, 7, 42, 43, 41, 23], ⟨368, true, (61361/500000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (61361/500000)⟩, ⟨457, true, (47063/250000)⟩, ⟨345, false, (72253/250000)⟩, ⟨135, false, (868849/1000000)⟩, ⟨789, true, (29691/100000)⟩, ⟨578, true, (66861/200000)⟩, ⟨136, true, (294273/1000000)⟩, ⟨357, true, (6249/20000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [3, 14, 40, 7, 3], ⟨357, false, (531061/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [4, 15, 41, 8, 3, 28], ⟨457, false, (268461/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 19, 20, 43, 44, 41, 25], ⟨468, true, (132483/1000000)⟩⟩, ⟨.polynomial 62, [40, 19], ⟨249, true, (17769/25000)⟩⟩, ⟨.polynomial 63, [16, 37], ⟨289, true, (708627/1000000)⟩⟩, ⟨.polynomial 0, [22, 41], ⟨135, true, (711027/1000000)⟩⟩, ⟨.polynomial 65, [52, 51, 7], ⟨45, true, (93563/250000)⟩⟩, ⟨.polynomial 75, [44, 4, 40], ⟨478, true, (318483/1000000)⟩⟩]
def state70 : List Endpoint := [⟨478, true, (318483/1000000)⟩, ⟨45, true, (93563/250000)⟩, ⟨135, true, (711027/1000000)⟩, ⟨289, true, (708627/1000000)⟩, ⟨249, true, (17769/25000)⟩, ⟨468, true, (132483/1000000)⟩, ⟨457, false, (268461/1000000)⟩, ⟨357, false, (531061/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 97, [17, 8, 19, 49, 39], ⟨568, true, (6509/50000)⟩⟩, ⟨.polynomial 80, [55, 23, 54, 22, 7], ⟨17, true, (18387/125000)⟩⟩, ⟨.polynomial 81, [56, 15, 55, 2, 8], ⟨78, true, (113069/500000)⟩⟩, ⟨.polynomial 84, [17, 57, 47, 21, 51, 58, 41], ⟨367, true, (108321/1000000)⟩⟩, ⟨.polynomial 89, [5, 45, 57, 9, 58, 3, 10], ⟨68, true, (220639/1000000)⟩⟩, ⟨.polynomial 41, [60, 0, 10], ⟨48, true, (223061/500000)⟩⟩, ⟨.polynomial 91, [4, 3, 48], ⟨18, true, (233117/500000)⟩⟩, ⟨.polynomial 51, [55, 3, 51], ⟨136, true, (294321/1000000)⟩⟩]
def state71 : List Endpoint := [⟨136, true, (294321/1000000)⟩, ⟨18, true, (233117/500000)⟩, ⟨48, true, (223061/500000)⟩, ⟨68, true, (220639/1000000)⟩, ⟨367, true, (108321/1000000)⟩, ⟨78, true, (113069/500000)⟩, ⟨17, true, (18387/125000)⟩, ⟨568, true, (6509/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-223061/500000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-233117/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-708627/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-17769/25000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-711027/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-294321/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-220639/1000000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-113069/500000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (223061/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((223061/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (233117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((233117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (708627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((708627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (17769/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((17769/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (711027/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((711027/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (294321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((294321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (220639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((220639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (113069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((113069/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(410261/1000000)), ((31/251),(99463/250000)), ((595917/1000000),(220/251)), ((570253/1000000),(220/251)), ((595917/1000000),(220/251)), ((589739/1000000),(220/251)), ((576321/1000000),(194191/250000)), ((21509/62500),(1026577/2000000)), ((43301/200000),(529753/1000000)), ((349643/1000000),(327769/500000)), ((208033/250000),1), ((31/251),(194059/500000)), ((31/251),(414139/1000000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(410261/1000000)), ((31/251),(39807/100000)), ((592487/1000000),(220/251)), ((570253/1000000),(220/251)), ((595917/1000000),(220/251)), ((589739/1000000),(220/251)), ((575299/1000000),(777971/1000000)), ((34317/100000),(1026577/2000000)), ((43301/200000),(6637/12500)), ((6969/20000),(655881/1000000)), ((208033/250000),1), ((31/251),(97151/250000)), ((31/251),(207229/500000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(569627/1000000)⟩, ⟨1,0,false,(410261/1000000)⟩, ⟨1,5,true,(589739/1000000)⟩, ⟨2,1,false,(39807/100000)⟩, ⟨2,10,true,(208033/250000)⟩, ⟨3,12,false,(207229/500000)⟩, ⟨4,4,true,(595917/1000000)⟩, ⟨5,3,true,(570253/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(410261/1000000)), ((31/251),(99463/250000)), ((595917/1000000),(220/251)), ((570253/1000000),(220/251)), ((595917/1000000),(220/251)), ((589739/1000000),(220/251)), ((143969/250000),(388393/500000)), ((21509/62500),(1026577/2000000)), ((43301/200000),(21191/40000)), ((349643/1000000),(655881/1000000)), ((208033/250000),1), ((31/251),(194059/500000)), ((31/251),(207229/500000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(143969/250000)⟩, ⟨7,7,true,(21509/62500)⟩, ⟨8,9,true,(349643/1000000)⟩, ⟨9,6,false,(388393/500000)⟩, ⟨10,11,false,(194059/500000)⟩, ⟨11,2,true,(595917/1000000)⟩, ⟨12,8,false,(21191/40000)⟩, ⟨2,1,false,(99463/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨3,12,false,(414139/1000000)⟩, ⟨6,6,true,(576321/1000000)⟩, ⟨13,9,false,(327769/500000)⟩, ⟨9,6,false,(194191/250000)⟩, ⟨12,8,false,(529753/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,6,8) false :: Bracket.fact (1,7,8) true :: Bracket.fact (6,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (6,8,9) true hPRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-44801209475031/251000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1791750601811/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-384071127003/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((17590318871007/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((15628371/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-242168508279/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1245173031041/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((303452830143/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-275078740091/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11306840479761/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-16541/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-177137652813/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2605236830561/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4371692879961/100400000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-60925825989/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((152382155292749/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨189, false, (151439915849971/251000000000000)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨128, false, (25709973079/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (152382155292749/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (153177739292749/251000000000000)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (37287314749407/62750000000000)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (22589432089/200000000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (53476995663/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (1240227633/12600200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (151439915849971/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((151439915849971/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51592240841/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51592240841/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (430033434547/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((430033434547/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (151560133849971/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((151560133849971/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (73475537332853/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((73475537332853/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (233123106213359/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((233123106213359/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (24820437269/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((24820437269/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25709973079/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25709973079/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (152382155292749/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((152382155292749/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51743861407/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51743861407/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (153177739292749/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((153177739292749/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (13783895827/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((13783895827/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (37287314749407/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((37287314749407/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (37383484499407/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((37383484499407/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (564000364779/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-564000364779/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (22589432089/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-22589432089/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (53476995663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-53476995663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (1240227633/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-1240227633/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 2 4 7 9
def clause : Clause := [[(-1,[247, 689]), (1,[479, 268]), (-1,[279, 468]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (-1,[689]), (-1,[679]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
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
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (1,[567, 14]), (-1,[157, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(-1,[45, 178]), (-1,[458, 17]), (1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 33], ⟨567, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [84, 78, 64], ⟨24, true, (284429/1000000)⟩⟩, ⟨.polynomial 2, [38, 36, 34], ⟨158, true, (117/250)⟩⟩, ⟨.polynomial 3, [89, 78, 87, 84, 27], ⟨13, true, (25071/200000)⟩⟩, ⟨.polynomial 4, [90, 76, 89, 84, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [91, 69, 89, 71, 30], ⟨123, true, (7873/62500)⟩⟩, ⟨.polynomial 6, [4, 63, 90, 67, 19], ⟨29, true, (20763/200000)⟩⟩, ⟨.polynomial 7, [71, 63, 69, 64, 19], ⟨127, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (103239/1000000)⟩, ⟨29, true, (20763/200000)⟩, ⟨123, true, (7873/62500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (25071/200000)⟩, ⟨158, true, (117/250)⟩, ⟨24, true, (284429/1000000)⟩, ⟨567, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 57, 4, 58, 15], ⟨36, true, (23421/100000)⟩⟩, ⟨.polynomial 9, [3, 61, 74, 62, 14], ⟨234, true, (521/4000)⟩⟩, ⟨.polynomial 10, [64, 59, 63, 60, 17], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [65, 58, 63, 62, 19], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [90, 75, 89, 76, 37], ⟨146, true, (15189/100000)⟩⟩, ⟨.polynomial 13, [3, 53, 77, 65, 21], ⟨248, true, (14387/125000)⟩⟩, ⟨.polynomial 14, [0, 55, 75, 56, 28], ⟨489, true, (123943/1000000)⟩⟩, ⟨.polynomial 15, [68, 50, 61, 58, 22], ⟨149, true, (2259/20000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨489, true, (123943/1000000)⟩, ⟨248, true, (14387/125000)⟩, ⟨146, true, (15189/100000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (521/4000)⟩, ⟨36, true, (23421/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 49, 64, 3, 22], ⟨147, true, (847/5000)⟩⟩, ⟨.polynomial 17, [68, 50, 65, 53, 23], ⟨157, true, (195457/1000000)⟩⟩, ⟨.polynomial 18, [92, 63, 86, 68, 40], ⟨569, true, (118593/1000000)⟩⟩, ⟨.polynomial 19, [68, 46, 64, 51, 22], ⟨169, true, (160899/1000000)⟩⟩, ⟨.polynomial 20, [93, 53, 89, 2, 19], ⟨17, true, (9697/100000)⟩⟩, ⟨.polynomial 21, [16, 65, 88, 86, 30], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 22, [93, 49, 89, 54, 22], ⟨68, true, (74989/500000)⟩⟩, ⟨.polynomial 23, [16, 53, 93, 78, 38], ⟨129, true, (53341/500000)⟩⟩]
def state2 : List Endpoint := [⟨129, true, (53341/500000)⟩, ⟨68, true, (74989/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨17, true, (9697/100000)⟩, ⟨169, true, (160899/1000000)⟩, ⟨569, true, (118593/1000000)⟩, ⟨157, true, (195457/1000000)⟩, ⟨147, true, (847/5000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 50, 91, 80, 33], ⟨79, true, (53341/500000)⟩⟩, ⟨.polynomial 25, [86, 51, 81, 10, 34], ⟨479, true, (11703/50000)⟩⟩, ⟨.polynomial 26, [62, 112, 75, 111, 76, 110, 33], ⟨26, true, (64299/500000)⟩⟩, ⟨.polynomial 27, [89, 71, 1, 92, 83, 79, 39], ⟨378, true, (15439/125000)⟩⟩, ⟨.polynomial 28, [109, 61, 78, 7, 102, 76, 50], ⟨157, true, (45481/200000)⟩⟩, ⟨.polynomial 29, [108, 60, 102, 69, 105, 26, 45], ⟨457, true, (126719/1000000)⟩⟩, ⟨.polynomial 30, [104, 61, 99, 27, 103, 62, 46], ⟨567, true, (51873/500000)⟩⟩, ⟨.polynomial 31, [90, 61, 87, 28, 89, 62, 42], ⟨579, true, (29227/250000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (29227/250000)⟩, ⟨567, true, (51873/500000)⟩, ⟨457, true, (126719/1000000)⟩, ⟨157, true, (45481/200000)⟩, ⟨378, true, (15439/125000)⟩, ⟨26, true, (64299/500000)⟩, ⟨479, true, (11703/50000)⟩, ⟨79, true, (53341/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (29227/250000)⟩, ⟨567, true, (51873/500000)⟩, ⟨457, true, (126719/1000000)⟩, ⟨157, true, (45481/200000)⟩, ⟨378, true, (15439/125000)⟩, ⟨26, true, (64299/500000)⟩, ⟨79, true, (53341/500000)⟩, ⟨129, true, (53341/500000)⟩, ⟨68, true, (74989/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨17, true, (9697/100000)⟩, ⟨169, true, (160899/1000000)⟩, ⟨569, true, (118593/1000000)⟩, ⟨147, true, (847/5000)⟩, ⟨149, true, (2259/20000)⟩, ⟨146, true, (15189/100000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (23421/100000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (20763/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (151439915849971/251000000000000)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (152382155292749/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (153177739292749/251000000000000)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (37287314749407/62750000000000)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 23, 24, 25, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 77, 80, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 104, 105, 108, 109, 113, 114, 116, 118] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 48, 67, 77, 20, 49, 36], ⟨267, true, (19121/200000)⟩⟩, ⟨.polynomial 33, [84, 50, 17, 78, 10, 2, 39], ⟨367, true, (49113/500000)⟩⟩, ⟨.polynomial 34, [16, 1, 9, 59, 73, 54, 36], ⟨679, true, (24319/250000)⟩⟩, ⟨.polynomial 35, [75, 50, 71, 59, 74, 52, 35], ⟨479, true, (251639/1000000)⟩⟩, ⟨.polynomial 36, [9, 86, 77], ⟨24, true, (157299/500000)⟩⟩, ⟨.polynomial 37, [86, 85, 7], ⟨45, true, (312719/1000000)⟩⟩, ⟨.polynomial 38, [87, 16, 19], ⟨14, true, (35937/100000)⟩⟩, ⟨.polynomial 39, [89, 15, 63], ⟨48, true, (167989/500000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (167989/500000)⟩, ⟨14, true, (35937/100000)⟩, ⟨45, true, (312719/1000000)⟩, ⟨24, true, (157299/500000)⟩, ⟨479, true, (251639/1000000)⟩, ⟨679, true, (24319/250000)⟩, ⟨367, true, (49113/500000)⟩, ⟨267, true, (19121/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [88, 85, 9], ⟨56, true, (144873/500000)⟩⟩, ⟨.polynomial 41, [19, 86, 61], ⟨16, true, (28297/100000)⟩⟩, ⟨.polynomial 42, [87, 16, 7], ⟨69, true, (148479/500000)⟩⟩, ⟨.polynomial 43, [84, 10, 68], ⟨247, true, (56321/200000)⟩⟩, ⟨.polynomial 44, [81, 80, 12], ⟨259, true, (75727/250000)⟩⟩, ⟨.polynomial 45, [30, 11, 70], ⟨347, true, (19011/62500)⟩⟩, ⟨.polynomial 46, [43, 75, 17], ⟨357, false, (55609/100000)⟩⟩, ⟨.polynomial 47, [77, 75, 27], ⟨359, true, (304593/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (304593/1000000)⟩, ⟨357, false, (55609/100000)⟩, ⟨347, true, (19011/62500)⟩, ⟨259, true, (75727/250000)⟩, ⟨247, true, (56321/200000)⟩, ⟨69, true, (148479/500000)⟩, ⟨16, true, (28297/100000)⟩, ⟨56, true, (144873/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [77, 14, 68], ⟨136, true, (142113/500000)⟩⟩, ⟨.polynomial 49, [78, 21, 67], ⟨138, true, (38689/125000)⟩⟩, ⟨.polynomial 50, [33, 74, 69], ⟨148, true, (33789/100000)⟩⟩, ⟨.polynomial 51, [70, 30, 66], ⟨189, true, (346899/1000000)⟩⟩, ⟨.polynomial 52, [69, 17, 67], ⟨789, true, (70819/250000)⟩⟩, ⟨.polynomial 53, [13, 67], ⟨248, true, (70159/500000)⟩⟩, ⟨.polynomial 54, [12, 50], ⟨13, true, (38629/250000)⟩⟩, ⟨.polynomial 55, [4, 45], ⟨489, true, (8663/62500)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (8663/62500)⟩, ⟨13, true, (38629/250000)⟩, ⟨248, true, (70159/500000)⟩, ⟨789, true, (70819/250000)⟩, ⟨189, true, (346899/1000000)⟩, ⟨148, true, (33789/100000)⟩, ⟨138, true, (38689/125000)⟩, ⟨136, true, (142113/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [89], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 57, [88], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [72, 99, 108, 31, 46, 59], ⟨269, false, (293319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [73, 100, 109, 32, 20, 101], ⟨146, true, (41109/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [73, 97, 108, 112, 74, 63], ⟨247, false, (510309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [73, 91, 20, 47, 108, 45], ⟨568, true, (55487/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [72, 32, 110, 111, 22, 109], ⟨78, true, (156959/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 1, 39, 22, 109, 84, 11], ⟨169, true, (44233/250000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (44233/250000)⟩, ⟨78, true, (156959/1000000)⟩, ⟨568, true, (55487/500000)⟩, ⟨247, false, (510309/1000000)⟩, ⟨146, true, (41109/250000)⟩, ⟨269, false, (293319/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 79, 21, 40, 26, 91, 90], ⟨456, true, (116313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [69, 12, 39, 2, 27, 92, 91], ⟨457, true, (164011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 47, 53, 22, 109, 98, 16], ⟨378, true, (81281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 48, 54, 23, 22, 93, 88], ⟨579, true, (2087/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [7, 93, 35, 109, 23, 94, 0], ⟨569, true, (138647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [70, 33, 105, 25, 111, 44], ⟨127, true, (107911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [71, 34, 106, 26, 16, 105], ⟨278, true, (11893/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [72, 35, 107, 27, 70, 15], ⟨789, false, (487183/1000000)⟩⟩]
def state8 : List Endpoint := [⟨789, false, (487183/1000000)⟩, ⟨278, true, (11893/50000)⟩, ⟨127, true, (107911/1000000)⟩, ⟨569, true, (138647/1000000)⟩, ⟨579, true, (2087/15625)⟩, ⟨378, true, (81281/500000)⟩, ⟨457, true, (164011/1000000)⟩, ⟨456, true, (116313/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨789, false, (487183/1000000)⟩, ⟨278, true, (11893/50000)⟩, ⟨127, true, (107911/1000000)⟩, ⟨569, true, (138647/1000000)⟩, ⟨378, true, (81281/500000)⟩, ⟨457, true, (164011/1000000)⟩, ⟨456, true, (116313/1000000)⟩, ⟨169, true, (44233/250000)⟩, ⟨78, true, (156959/1000000)⟩, ⟨568, true, (55487/500000)⟩, ⟨146, true, (41109/250000)⟩, ⟨269, false, (293319/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (38629/250000)⟩, ⟨248, true, (70159/500000)⟩, ⟨789, true, (70819/250000)⟩, ⟨136, true, (142113/500000)⟩, ⟨359, true, (304593/1000000)⟩, ⟨357, false, (55609/100000)⟩, ⟨347, true, (19011/62500)⟩, ⟨247, true, (56321/200000)⟩, ⟨16, true, (28297/100000)⟩, ⟨56, true, (144873/500000)⟩, ⟨24, true, (157299/500000)⟩, ⟨479, true, (251639/1000000)⟩, ⟨679, true, (24319/250000)⟩, ⟨367, true, (49113/500000)⟩, ⟨267, true, (19121/200000)⟩, ⟨567, true, (51873/500000)⟩, ⟨157, true, (45481/200000)⟩, ⟨147, true, (847/5000)⟩, ⟨346, true, (2259/20000)⟩, ⟨29, true, (20763/200000)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 23, 24, 25, 26, 28, 30, 31, 35, 36, 37, 38, 39, 41, 43, 53, 57, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 26, 72, 28, 85, 22, 80], ⟨17, true, (30779/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [43, 17, 73, 2, 34, 79], ⟨79, true, (26797/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [44, 18, 74, 3, 17, 46], ⟨247, false, (48533/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 13, 20, 35, 89, 27, 88], ⟨26, true, (82429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [45, 14, 21, 36, 16, 17], ⟨456, false, (51693/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [46, 36, 72, 25, 17, 18], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 67, 23, 74, 90, 20], ⟨36, true, (120721/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [47, 68, 24, 75, 78, 77], ⟨346, true, (56843/500000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (56843/500000)⟩, ⟨36, true, (120721/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51693/250000)⟩, ⟨26, true, (82429/500000)⟩, ⟨247, false, (48533/100000)⟩, ⟨79, true, (26797/250000)⟩, ⟨17, true, (30779/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [27, 37, 35, 76, 77, 73, 70], ⟨468, true, (62053/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [48, 68, 36, 76, 79, 19], ⟨147, true, (171913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [49, 69, 37, 77, 28, 70, 13], ⟨579, true, (28903/200000)⟩⟩, ⟨.barycentric ⟨(7,8,9), 6, 0,8, false⟩, [11, 66, 37, 67, 19, 89], ⟨68, true, (81221/500000)⟩⟩, ⟨.polynomial 58, [91, 39], ⟨35, true, (174519/250000)⟩⟩, ⟨.polynomial 59, [76, 39], ⟨249, true, (348563/500000)⟩⟩, ⟨.polynomial 60, [42, 70], ⟨289, true, (139091/200000)⟩⟩, ⟨.polynomial 0, [44, 74], ⟨135, true, (175899/250000)⟩⟩]
def state10 : List Endpoint := [⟨135, true, (175899/250000)⟩, ⟨289, true, (139091/200000)⟩, ⟨249, true, (348563/500000)⟩, ⟨35, true, (174519/250000)⟩, ⟨68, true, (81221/500000)⟩, ⟨579, true, (28903/200000)⟩, ⟨147, true, (171913/1000000)⟩, ⟨468, true, (62053/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 1, [12, 99, 91], ⟨24, true, (175429/500000)⟩⟩, ⟨.polynomial 61, [10, 100, 9], ⟨34, true, (7002/15625)⟩⟩, ⟨.polynomial 62, [100, 99, 23], ⟨45, true, (350011/1000000)⟩⟩, ⟨.polynomial 63, [101, 18, 9], ⟨14, true, (388029/1000000)⟩⟩, ⟨.polynomial 64, [103, 8, 11], ⟨48, true, (94887/250000)⟩⟩, ⟨.polynomial 65, [103, 19, 46], ⟨49, true, (451827/1000000)⟩⟩, ⟨.polynomial 66, [21, 30, 79], ⟨18, true, (14923/40000)⟩⟩, ⟨.polynomial 67, [96, 95, 12], ⟨259, true, (66103/200000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (66103/200000)⟩, ⟨18, true, (14923/40000)⟩, ⟨49, true, (451827/1000000)⟩, ⟨48, true, (94887/250000)⟩, ⟨14, true, (388029/1000000)⟩, ⟨45, true, (350011/1000000)⟩, ⟨34, true, (7002/15625)⟩, ⟨24, true, (175429/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [26, 25, 81], ⟨128, true, (438771/1000000)⟩⟩, ⟨.polynomial 69, [93, 91, 28], ⟨359, true, (324647/1000000)⟩⟩, ⟨.polynomial 70, [93, 30, 83], ⟨138, true, (174281/500000)⟩⟩, ⟨.polynomial 71, [37, 18, 85], ⟨148, true, (190771/500000)⟩⟩, ⟨.polynomial 72, [91, 19, 84], ⟨478, true, (155053/500000)⟩⟩, ⟨.polynomial 2, [90, 38, 87], ⟨158, true, (242987/500000)⟩⟩, ⟨.polynomial 73, [59, 39, 86], ⟨578, true, (7693/25000)⟩⟩, ⟨.polynomial 74, [89, 38, 86], ⟨189, true, (90733/250000)⟩⟩]
def state12 : List Endpoint := [⟨189, true, (90733/250000)⟩, ⟨578, true, (7693/25000)⟩, ⟨158, true, (242987/500000)⟩, ⟨478, true, (155053/500000)⟩, ⟨148, true, (190771/500000)⟩, ⟨138, true, (174281/500000)⟩, ⟨359, true, (324647/1000000)⟩, ⟨128, true, (438771/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨189, true, (90733/250000)⟩, ⟨578, true, (7693/25000)⟩, ⟨158, true, (242987/500000)⟩, ⟨478, true, (155053/500000)⟩, ⟨148, true, (190771/500000)⟩, ⟨138, true, (174281/500000)⟩, ⟨359, true, (324647/1000000)⟩, ⟨128, true, (438771/1000000)⟩, ⟨259, true, (66103/200000)⟩, ⟨18, true, (14923/40000)⟩, ⟨49, true, (451827/1000000)⟩, ⟨48, true, (94887/250000)⟩, ⟨14, true, (388029/1000000)⟩, ⟨45, true, (350011/1000000)⟩, ⟨34, true, (7002/15625)⟩, ⟨24, true, (175429/500000)⟩, ⟨135, true, (175899/250000)⟩, ⟨289, true, (139091/200000)⟩, ⟨249, true, (348563/500000)⟩, ⟨35, true, (174519/250000)⟩, ⟨579, true, (28903/200000)⟩, ⟨468, true, (62053/500000)⟩, ⟨346, true, (56843/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (51693/250000)⟩, ⟨247, false, (48533/100000)⟩, ⟨456, true, (116313/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (70819/250000)⟩, ⟨136, true, (142113/500000)⟩, ⟨247, true, (56321/200000)⟩, ⟨56, true, (144873/500000)⟩, ⟨479, true, (251639/1000000)⟩, ⟨157, true, (45481/200000)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 29, 38, 45, 48, 49, 53, 55, 57, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [12, 74, 81, 75, 54], ⟨146, true, (16891/100000)⟩⟩, ⟨.polynomial 16, [70, 60, 67, 0, 40], ⟨147, true, (172809/1000000)⟩⟩, ⟨.polynomial 75, [83, 75, 33, 76, 26], ⟨26, true, (172147/1000000)⟩⟩, ⟨.polynomial 76, [83, 75, 82, 33, 26], ⟨27, true, (31841/250000)⟩⟩, ⟨.polynomial 77, [84, 37, 83, 2, 27], ⟨17, true, (13607/100000)⟩⟩, ⟨.polynomial 78, [85, 6, 84, 8, 28], ⟨78, true, (105029/500000)⟩⟩, ⟨.polynomial 79, [86, 26, 85, 38, 29], ⟨79, true, (13469/100000)⟩⟩, ⟨.polynomial 80, [35, 22, 24, 87, 78, 18, 56], ⟨278, true, (242737/1000000)⟩⟩]
def state13 : List Endpoint := [⟨278, true, (242737/1000000)⟩, ⟨79, true, (13469/100000)⟩, ⟨78, true, (105029/500000)⟩, ⟨17, true, (13607/100000)⟩, ⟨27, true, (31841/250000)⟩, ⟨26, true, (172147/1000000)⟩, ⟨147, true, (172809/1000000)⟩, ⟨146, true, (16891/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 81, [37, 88, 67, 22, 74, 89, 59], ⟨367, true, (101937/1000000)⟩⟩, ⟨.polynomial 82, [65, 19, 37, 90, 64, 89, 59], ⟨679, true, (102277/1000000)⟩⟩, ⟨.polynomial 83, [19, 81, 10, 6, 88, 2, 56], ⟨127, true, (59039/500000)⟩⟩, ⟨.polynomial 84, [15, 78, 16, 37, 79, 72, 52], ⟨568, true, (116659/1000000)⟩⟩, ⟨.polynomial 28, [31, 71, 79, 7, 43, 78, 64], ⟨157, true, (47773/200000)⟩⟩, ⟨.polynomial 30, [44, 70, 90, 15, 92, 71, 60], ⟨567, true, (107293/1000000)⟩⟩, ⟨.polynomial 85, [88, 71, 76, 21, 44, 72, 49], ⟨267, true, (50229/500000)⟩⟩, ⟨.polynomial 86, [28, 71, 94, 36, 95, 3, 38], ⟨68, true, (200861/1000000)⟩⟩]
def state14 : List Endpoint := [⟨68, true, (200861/1000000)⟩, ⟨267, true, (50229/500000)⟩, ⟨567, true, (107293/1000000)⟩, ⟨157, true, (47773/200000)⟩, ⟨568, true, (116659/1000000)⟩, ⟨127, true, (59039/500000)⟩, ⟨679, true, (102277/1000000)⟩, ⟨367, true, (101937/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [46, 71, 87, 37, 34, 72, 59], ⟨479, true, (130167/500000)⟩⟩, ⟨.polynomial 36, [14, 98, 91], ⟨24, true, (358147/1000000)⟩⟩, ⟨.polynomial 38, [98, 13, 16], ⟨14, true, (401879/1000000)⟩⟩, ⟨.polynomial 39, [100, 3, 40], ⟨48, true, (417967/1000000)⟩⟩, ⟨.polynomial 87, [100, 13, 3], ⟨49, true, (61003/125000)⟩⟩, ⟨.polynomial 40, [100, 98, 7], ⟨56, true, (293293/1000000)⟩⟩, ⟨.polynomial 88, [17, 16, 79], ⟨18, true, (54891/125000)⟩⟩, ⟨.polynomial 43, [97, 8, 85], ⟨247, true, (143229/500000)⟩⟩]
def state15 : List Endpoint := [⟨247, true, (143229/500000)⟩, ⟨18, true, (54891/125000)⟩, ⟨56, true, (293293/1000000)⟩, ⟨49, true, (61003/125000)⟩, ⟨48, true, (417967/1000000)⟩, ⟨14, true, (401879/1000000)⟩, ⟨24, true, (358147/1000000)⟩, ⟨479, true, (130167/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 89, [13, 9, 83], ⟨126, true, (19471/62500)⟩⟩, ⟨.polynomial 46, [65, 91, 12], ⟨357, false, (54463/100000)⟩⟩, ⟨.polynomial 90, [93, 17, 12], ⟨357, true, (30223/100000)⟩⟩, ⟨.polynomial 48, [93, 18, 86], ⟨136, true, (287937/1000000)⟩⟩, ⟨.polynomial 91, [14, 16, 84], ⟨578, true, (39619/125000)⟩⟩, ⟨.polynomial 52, [85, 19, 84], ⟨789, true, (288277/1000000)⟩⟩, ⟨.polynomial 53, [10, 84], ⟨248, true, (1091/6250)⟩⟩, ⟨.polynomial 92, [8, 69], ⟨13, true, (37563/200000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (37563/200000)⟩, ⟨248, true, (1091/6250)⟩, ⟨789, true, (288277/1000000)⟩, ⟨578, true, (39619/125000)⟩, ⟨136, true, (287937/1000000)⟩, ⟨357, true, (30223/100000)⟩, ⟨357, false, (54463/100000)⟩, ⟨126, true, (19471/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 57, [48], ⟨345, false, (74101/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [87, 107, 114, 30, 14, 108], ⟨146, true, (2673/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [82, 22, 18, 12, 112, 94, 34], ⟨169, true, (45831/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [81, 5, 28, 29, 48, 99, 98], ⟨457, true, (17753/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 2, 11, 110, 112, 104, 41], ⟨368, true, (30029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [82, 35, 26, 13, 113, 105, 42], ⟨378, true, (176523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [63, 100, 23, 112, 46, 101, 58], ⟨569, true, (4637/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [83, 22, 110, 15, 8, 56], ⟨278, true, (245811/1000000)⟩⟩]
def state17 : List Endpoint := [⟨278, true, (245811/1000000)⟩, ⟨569, true, (4637/31250)⟩, ⟨378, true, (176523/1000000)⟩, ⟨368, true, (30029/250000)⟩, ⟨457, true, (17753/100000)⟩, ⟨169, true, (45831/250000)⟩, ⟨146, true, (2673/15625)⟩, ⟨345, false, (74101/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨278, true, (245811/1000000)⟩, ⟨569, true, (4637/31250)⟩, ⟨378, true, (176523/1000000)⟩, ⟨368, true, (30029/250000)⟩, ⟨457, true, (17753/100000)⟩, ⟨169, true, (45831/250000)⟩, ⟨146, true, (2673/15625)⟩, ⟨345, false, (74101/250000)⟩, ⟨13, true, (37563/200000)⟩, ⟨248, true, (1091/6250)⟩, ⟨789, true, (288277/1000000)⟩, ⟨578, true, (39619/125000)⟩, ⟨136, true, (287937/1000000)⟩, ⟨357, true, (30223/100000)⟩, ⟨357, false, (54463/100000)⟩, ⟨247, true, (143229/500000)⟩, ⟨18, true, (54891/125000)⟩, ⟨56, true, (293293/1000000)⟩, ⟨49, true, (61003/125000)⟩, ⟨24, true, (358147/1000000)⟩, ⟨479, true, (130167/500000)⟩, ⟨68, true, (200861/1000000)⟩, ⟨267, true, (50229/500000)⟩, ⟨567, true, (107293/1000000)⟩, ⟨157, true, (47773/200000)⟩, ⟨127, true, (59039/500000)⟩, ⟨679, true, (102277/1000000)⟩, ⟨367, true, (101937/1000000)⟩, ⟨17, true, (13607/100000)⟩, ⟨478, true, (155053/500000)⟩, ⟨359, true, (324647/1000000)⟩, ⟨35, true, (174519/250000)⟩, ⟨346, true, (56843/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 35, 43, 46, 59, 62, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [42, 10, 70, 0, 9, 44], ⟨247, false, (59587/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [42, 7, 13, 33, 82, 20, 81], ⟨26, true, (180103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 62, 14, 68, 33, 10], ⟨36, true, (62313/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [43, 63, 15, 69, 72, 71], ⟨346, true, (114209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [44, 28, 69, 17, 11, 37], ⟨457, false, (270917/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [19, 28, 32, 71, 72, 68, 34], ⟨468, true, (16259/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [45, 64, 33, 71, 74, 12], ⟨147, true, (86621/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [46, 65, 34, 72, 37, 66, 8], ⟨579, true, (150481/1000000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (150481/1000000)⟩, ⟨147, true, (86621/500000)⟩, ⟨468, true, (16259/125000)⟩, ⟨457, false, (270917/1000000)⟩, ⟨346, true, (114209/1000000)⟩, ⟨36, true, (62313/250000)⟩, ⟨26, true, (180103/1000000)⟩, ⟨247, false, (59587/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [83, 35], ⟨35, true, (701787/1000000)⟩⟩, ⟨.polynomial 59, [70, 35], ⟨249, true, (702127/1000000)⟩⟩, ⟨.polynomial 60, [32, 65], ⟨289, true, (175077/250000)⟩⟩, ⟨.polynomial 0, [34, 69], ⟨135, true, (707143/1000000)⟩⟩, ⟨.polynomial 1, [10, 91, 84], ⟨24, true, (366103/1000000)⟩⟩, ⟨.polynomial 61, [10, 92, 9], ⟨34, true, (456461/1000000)⟩⟩, ⟨.polynomial 62, [92, 91, 18], ⟨45, true, (36353/100000)⟩⟩, ⟨.polynomial 63, [93, 43, 8], ⟨14, true, (50289/125000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (50289/125000)⟩, ⟨45, true, (36353/100000)⟩, ⟨34, true, (456461/1000000)⟩, ⟨24, true, (366103/1000000)⟩, ⟨135, true, (707143/1000000)⟩, ⟨289, true, (175077/250000)⟩, ⟨249, true, (702127/1000000)⟩, ⟨35, true, (701787/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [95, 37, 10], ⟨48, true, (423933/1000000)⟩⟩, ⟨.polynomial 67, [88, 87, 9], ⟨259, true, (336481/1000000)⟩⟩, ⟨.polynomial 68, [43, 18, 74], ⟨128, true, (456889/1000000)⟩⟩, ⟨.polynomial 69, [85, 83, 20], ⟨359, true, (20899/62500)⟩⟩, ⟨.polynomial 70, [85, 22, 76], ⟨138, true, (362523/1000000)⟩⟩, ⟨.polynomial 72, [82, 15, 76], ⟨478, true, (39509/125000)⟩⟩, ⟨.polynomial 74, [79, 27, 76], ⟨189, true, (92331/250000)⟩⟩, ⟨.polynomial 8, [14, 35, 31, 89, 63], ⟨36, true, (31309/125000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (31309/125000)⟩, ⟨189, true, (92331/250000)⟩, ⟨478, true, (39509/125000)⟩, ⟨138, true, (362523/1000000)⟩, ⟨359, true, (20899/62500)⟩, ⟨128, true, (456889/1000000)⟩, ⟨259, true, (336481/1000000)⟩, ⟨48, true, (423933/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [93, 3, 91, 12, 65], ⟨358, true, (126113/1000000)⟩⟩, ⟨.polynomial 12, [9, 97, 104, 98, 78], ⟨146, true, (171139/1000000)⟩⟩, ⟨.polynomial 93, [17, 89, 11, 1, 73], ⟨345, true, (7923/62500)⟩⟩, ⟨.polynomial 16, [95, 85, 92, 1, 66], ⟨147, true, (34651/200000)⟩⟩, ⟨.polynomial 94, [45, 31, 49, 94, 79], ⟨568, true, (123199/1000000)⟩⟩, ⟨.polynomial 76, [107, 100, 106, 44, 24], ⟨27, true, (130259/1000000)⟩⟩, ⟨.polynomial 77, [108, 54, 107, 2, 25], ⟨17, true, (141471/1000000)⟩⟩, ⟨.polynomial 78, [109, 42, 108, 9, 26], ⟨78, true, (217303/1000000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (217303/1000000)⟩, ⟨17, true, (141471/1000000)⟩, ⟨27, true, (130259/1000000)⟩, ⟨568, true, (123199/1000000)⟩, ⟨147, true, (34651/200000)⟩, ⟨345, true, (7923/62500)⟩, ⟨146, true, (171139/1000000)⟩, ⟨358, true, (126113/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨78, true, (217303/1000000)⟩, ⟨17, true, (141471/1000000)⟩, ⟨27, true, (130259/1000000)⟩, ⟨568, true, (123199/1000000)⟩, ⟨147, true, (34651/200000)⟩, ⟨345, true, (7923/62500)⟩, ⟨36, true, (31309/125000)⟩, ⟨189, true, (92331/250000)⟩, ⟨478, true, (39509/125000)⟩, ⟨138, true, (362523/1000000)⟩, ⟨359, true, (20899/62500)⟩, ⟨128, true, (456889/1000000)⟩, ⟨259, true, (336481/1000000)⟩, ⟨48, true, (423933/1000000)⟩, ⟨45, true, (36353/100000)⟩, ⟨34, true, (456461/1000000)⟩, ⟨24, true, (366103/1000000)⟩, ⟨135, true, (707143/1000000)⟩, ⟨289, true, (175077/250000)⟩, ⟨249, true, (702127/1000000)⟩, ⟨35, true, (701787/1000000)⟩, ⟨579, true, (150481/1000000)⟩, ⟨468, true, (16259/125000)⟩, ⟨457, false, (270917/1000000)⟩, ⟨26, true, (180103/1000000)⟩, ⟨247, false, (59587/125000)⟩, ⟨368, true, (30029/250000)⟩, ⟨789, true, (288277/1000000)⟩, ⟨136, true, (287937/1000000)⟩, ⟨247, true, (143229/500000)⟩, ⟨18, true, (54891/125000)⟩, ⟨56, true, (293293/1000000)⟩, ⟨49, true, (61003/125000)⟩, ⟨479, true, (130167/500000)⟩, ⟨157, true, (47773/200000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 35, 42, 44, 47, 48, 49, 50, 52, 56, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 79, [78, 21, 77, 33, 23], ⟨79, true, (141023/1000000)⟩⟩, ⟨.polynomial 80, [28, 17, 19, 79, 71, 14, 50], ⟨278, true, (1279/5000)⟩⟩, ⟨.polynomial 81, [30, 80, 61, 17, 68, 81, 53], ⟨367, true, (4137/40000)⟩⟩, ⟨.polynomial 95, [64, 81, 62, 17, 37, 82, 54], ⟨567, true, (109229/1000000)⟩⟩, ⟨.polynomial 82, [60, 36, 31, 83, 59, 82, 54], ⟨679, true, (21473/200000)⟩⟩, ⟨.polynomial 83, [35, 75, 12, 7, 81, 3, 52], ⟨127, true, (128621/1000000)⟩⟩, ⟨.polynomial 96, [20, 32, 70, 12, 19, 73, 54], ⟨346, true, (3793/31250)⟩⟩, ⟨.polynomial 28, [27, 66, 74, 8, 38, 73, 59], ⟨157, true, (48311/200000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (48311/200000)⟩, ⟨346, true, (3793/31250)⟩, ⟨127, true, (128621/1000000)⟩, ⟨679, true, (21473/200000)⟩, ⟨567, true, (109229/1000000)⟩, ⟨367, true, (4137/40000)⟩, ⟨278, true, (1279/5000)⟩, ⟨79, true, (141023/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 97, [28, 66, 75, 38, 39, 17, 44], ⟨36, true, (129703/500000)⟩⟩, ⟨.polynomial 85, [81, 66, 71, 20, 38, 67, 46], ⟨267, true, (20659/200000)⟩⟩, ⟨.polynomial 86, [24, 66, 87, 32, 88, 13, 33], ⟨68, true, (105867/500000)⟩⟩, ⟨.polynomial 35, [40, 66, 81, 33, 30, 67, 55], ⟨479, true, (264069/1000000)⟩⟩, ⟨.polynomial 98, [3, 91, 5], ⟨34, true, (236891/500000)⟩⟩, ⟨.polynomial 38, [91, 14, 17], ⟨14, true, (203863/500000)⟩⟩, ⟨.polynomial 39, [93, 3, 36], ⟨48, true, (217403/500000)⟩⟩, ⟨.polynomial 87, [93, 14, 3], ⟨49, true, (124523/250000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (124523/250000)⟩, ⟨48, true, (217403/500000)⟩, ⟨14, true, (203863/500000)⟩, ⟨34, true, (236891/500000)⟩, ⟨479, true, (264069/1000000)⟩, ⟨68, true, (105867/500000)⟩, ⟨267, true, (20659/200000)⟩, ⟨36, true, (129703/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [93, 91, 12], ⟨56, true, (295229/1000000)⟩⟩, ⟨.polynomial 88, [18, 17, 74], ⟨18, true, (225887/500000)⟩⟩, ⟨.polynomial 43, [90, 8, 80], ⟨247, true, (57859/200000)⟩⟩, ⟨.polynomial 89, [13, 9, 78], ⟨126, true, (81229/250000)⟩⟩, ⟨.polynomial 99, [14, 18, 77], ⟨128, true, (477421/1000000)⟩⟩, ⟨.polynomial 90, [88, 18, 17], ⟨357, true, (152827/500000)⟩⟩, ⟨.polynomial 48, [88, 19, 81], ⟨136, true, (11577/40000)⟩⟩, ⟨.polynomial 91, [19, 26, 79], ⟨578, true, (81357/250000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (81357/250000)⟩, ⟨136, true, (11577/40000)⟩, ⟨357, true, (152827/500000)⟩, ⟨128, true, (477421/1000000)⟩, ⟨126, true, (81229/250000)⟩, ⟨247, true, (57859/200000)⟩, ⟨18, true, (225887/500000)⟩, ⟨56, true, (295229/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [80, 19, 79], ⟨789, true, (58673/200000)⟩⟩, ⟨.polynomial 53, [10, 79], ⟨248, true, (181593/1000000)⟩⟩, ⟨.polynomial 57, [31], ⟨135, false, (54577/62500)⟩⟩, ⟨.polynomial 57, [44], ⟨345, false, (292857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [82, 100, 107, 52, 14, 101], ⟨146, true, (10749/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 32, 18, 12, 105, 89, 36], ⟨169, true, (93037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 5, 29, 30, 44, 94, 93], ⟨457, true, (183547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 2, 11, 103, 105, 99, 40], ⟨368, true, (121597/1000000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (121597/1000000)⟩, ⟨457, true, (183547/1000000)⟩, ⟨169, true, (93037/500000)⟩, ⟨146, true, (10749/62500)⟩, ⟨345, false, (292857/1000000)⟩, ⟨135, false, (54577/62500)⟩, ⟨248, true, (181593/1000000)⟩, ⟨789, true, (58673/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 36, 26, 13, 106, 100, 41], ⟨378, true, (90979/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [58, 95, 23, 105, 45, 96, 54], ⟨569, true, (30343/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [77, 9, 104, 32, 8, 79], ⟨247, false, (235431/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [77, 6, 12, 28, 116, 51, 115], ⟨26, true, (9159/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 28, 102, 14, 9], ⟨357, false, (538677/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 29, 103, 15, 9, 72], ⟨457, false, (16861/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 34, 35, 105, 106, 102, 46], ⟨468, true, (16439/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [80, 98, 36, 105, 108, 10], ⟨147, true, (10839/62500)⟩⟩]
def state26 : List Endpoint := [⟨147, true, (10839/62500)⟩, ⟨468, true, (16439/125000)⟩, ⟨457, false, (16861/62500)⟩, ⟨357, false, (538677/1000000)⟩, ⟨26, true, (9159/50000)⟩, ⟨247, false, (235431/500000)⟩, ⟨569, true, (30343/200000)⟩, ⟨378, true, (90979/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨147, true, (10839/62500)⟩, ⟨468, true, (16439/125000)⟩, ⟨457, false, (16861/62500)⟩, ⟨357, false, (538677/1000000)⟩, ⟨26, true, (9159/50000)⟩, ⟨247, false, (235431/500000)⟩, ⟨569, true, (30343/200000)⟩, ⟨378, true, (90979/500000)⟩, ⟨368, true, (121597/1000000)⟩, ⟨457, true, (183547/1000000)⟩, ⟨169, true, (93037/500000)⟩, ⟨789, true, (58673/200000)⟩, ⟨578, true, (81357/250000)⟩, ⟨136, true, (11577/40000)⟩, ⟨128, true, (477421/1000000)⟩, ⟨247, true, (57859/200000)⟩, ⟨18, true, (225887/500000)⟩, ⟨56, true, (295229/1000000)⟩, ⟨49, true, (124523/250000)⟩, ⟨34, true, (236891/500000)⟩, ⟨479, true, (264069/1000000)⟩, ⟨68, true, (105867/500000)⟩, ⟨267, true, (20659/200000)⟩, ⟨36, true, (129703/500000)⟩, ⟨157, true, (48311/200000)⟩, ⟨679, true, (21473/200000)⟩, ⟨567, true, (109229/1000000)⟩, ⟨367, true, (4137/40000)⟩, ⟨17, true, (141471/1000000)⟩, ⟨345, true, (7923/62500)⟩, ⟨359, true, (20899/62500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨136, false, (233123106213359/502000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 35, 36, 37, 41, 45, 50, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [37, 55, 27, 62, 30, 56, 6], ⟨579, true, (76549/500000)⟩⟩, ⟨.polynomial 58, [72, 28], ⟨35, true, (28131/40000)⟩⟩, ⟨.polynomial 59, [60, 27], ⟨249, true, (141443/200000)⟩⟩, ⟨.polynomial 60, [25, 55], ⟨289, true, (140629/200000)⟩⟩, ⟨.polynomial 0, [30, 59], ⟨135, true, (709079/1000000)⟩⟩, ⟨.polynomial 1, [9, 80, 73], ⟨24, true, (18459/50000)⟩⟩, ⟨.polynomial 62, [80, 79, 15], ⟨45, true, (369547/1000000)⟩⟩, ⟨.polynomial 63, [81, 35, 7], ⟨14, true, (81579/200000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (81579/200000)⟩, ⟨45, true, (369547/1000000)⟩, ⟨24, true, (18459/50000)⟩, ⟨135, true, (709079/1000000)⟩, ⟨289, true, (140629/200000)⟩, ⟨249, true, (141443/200000)⟩, ⟨35, true, (28131/40000)⟩, ⟨579, true, (76549/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 64, [83, 29, 9], ⟨48, true, (218123/500000)⟩⟩, ⟨.polynomial 67, [76, 75, 8], ⟨259, true, (169549/500000)⟩⟩, ⟨.polynomial 69, [73, 71, 16], ⟨359, true, (67543/200000)⟩⟩, ⟨.polynomial 70, [73, 18, 64], ⟨138, true, (183979/500000)⟩⟩, ⟨.polynomial 72, [70, 13, 64], ⟨478, true, (39689/125000)⟩⟩, ⟨.polynomial 74, [67, 23, 64], ⟨189, true, (186037/500000)⟩⟩, ⟨.polynomial 11, [43, 2, 78, 9, 52], ⟨358, true, (64227/500000)⟩⟩, ⟨.polynomial 12, [7, 83, 90, 84, 65], ⟨146, true, (172011/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (172011/1000000)⟩, ⟨358, true, (64227/500000)⟩, ⟨189, true, (186037/500000)⟩, ⟨478, true, (39689/125000)⟩, ⟨138, true, (183979/500000)⟩, ⟨359, true, (67543/200000)⟩, ⟨259, true, (169549/500000)⟩, ⟨48, true, (218123/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 93, [14, 76, 9, 1, 60], ⟨345, true, (128779/1000000)⟩⟩, ⟨.polynomial 16, [82, 72, 79, 1, 54], ⟨147, true, (17343/100000)⟩⟩, ⟨.polynomial 94, [35, 26, 39, 81, 66], ⟨568, true, (397/3125)⟩⟩, ⟨.polynomial 76, [93, 86, 92, 34, 21], ⟨27, true, (32947/250000)⟩⟩, ⟨.polynomial 77, [94, 44, 93, 2, 22], ⟨17, true, (143057/1000000)⟩⟩, ⟨.polynomial 78, [95, 33, 94, 8, 23], ⟨78, true, (5541/25000)⟩⟩, ⟨.polynomial 79, [96, 21, 95, 42, 24], ⟨79, true, (14381/100000)⟩⟩, ⟨.polynomial 80, [34, 17, 19, 97, 89, 14, 68], ⟨278, true, (130441/500000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (130441/500000)⟩, ⟨79, true, (14381/100000)⟩, ⟨78, true, (5541/25000)⟩, ⟨17, true, (143057/1000000)⟩, ⟨27, true, (32947/250000)⟩, ⟨568, true, (397/3125)⟩, ⟨147, true, (17343/100000)⟩, ⟨345, true, (128779/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 81, [37, 98, 79, 43, 86, 99, 71], ⟨367, true, (26437/250000)⟩⟩, ⟨.polynomial 95, [82, 99, 80, 18, 49, 100, 72], ⟨567, true, (22061/200000)⟩⟩, ⟨.polynomial 82, [78, 44, 37, 101, 77, 100, 72], ⟨679, true, (109237/1000000)⟩⟩, ⟨.polynomial 83, [43, 93, 13, 7, 99, 3, 70], ⟨127, true, (3289/25000)⟩⟩, ⟨.polynomial 100, [83, 11, 86, 23, 10, 91, 31], ⟨146, true, (87297/500000)⟩⟩, ⟨.polynomial 96, [22, 37, 89, 52, 20, 92, 73], ⟨346, true, (125079/1000000)⟩⟩, ⟨.polynomial 28, [28, 85, 93, 9, 47, 92, 78], ⟨157, true, (12131/50000)⟩⟩, ⟨.polynomial 101, [24, 84, 91, 10, 22, 0, 75], ⟨147, true, (35029/200000)⟩⟩]
def state30 : List Endpoint := [⟨147, true, (35029/200000)⟩, ⟨157, true, (12131/50000)⟩, ⟨346, true, (125079/1000000)⟩, ⟨146, true, (87297/500000)⟩, ⟨127, true, (3289/25000)⟩, ⟨679, true, (109237/1000000)⟩, ⟨567, true, (22061/200000)⟩, ⟨367, true, (26437/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨147, true, (35029/200000)⟩, ⟨157, true, (12131/50000)⟩, ⟨346, true, (125079/1000000)⟩, ⟨146, true, (87297/500000)⟩, ⟨127, true, (3289/25000)⟩, ⟨679, true, (109237/1000000)⟩, ⟨567, true, (22061/200000)⟩, ⟨367, true, (26437/250000)⟩, ⟨278, true, (130441/500000)⟩, ⟨79, true, (14381/100000)⟩, ⟨78, true, (5541/25000)⟩, ⟨17, true, (143057/1000000)⟩, ⟨568, true, (397/3125)⟩, ⟨345, true, (128779/1000000)⟩, ⟨189, true, (186037/500000)⟩, ⟨478, true, (39689/125000)⟩, ⟨138, true, (183979/500000)⟩, ⟨359, true, (67543/200000)⟩, ⟨259, true, (169549/500000)⟩, ⟨45, true, (369547/1000000)⟩, ⟨24, true, (18459/50000)⟩, ⟨135, true, (709079/1000000)⟩, ⟨249, true, (141443/200000)⟩, ⟨35, true, (28131/40000)⟩, ⟨579, true, (76549/500000)⟩, ⟨468, true, (16439/125000)⟩, ⟨457, false, (16861/62500)⟩, ⟨247, false, (235431/500000)⟩, ⟨128, true, (477421/1000000)⟩, ⟨247, true, (57859/200000)⟩, ⟨18, true, (225887/500000)⟩, ⟨56, true, (295229/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 37, 46, 47, 48, 49, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 97, [23, 54, 63, 30, 31, 16, 33], ⟨36, true, (263827/1000000)⟩⟩, ⟨.polynomial 85, [68, 54, 59, 29, 30, 55, 35], ⟨267, true, (106181/1000000)⟩⟩, ⟨.polynomial 86, [21, 54, 73, 27, 74, 14, 28], ⟨68, true, (54131/250000)⟩⟩, ⟨.polynomial 35, [32, 54, 68, 28, 25, 55, 43], ⟨479, true, (266279/1000000)⟩⟩, ⟨.polynomial 98, [3, 77, 6], ⟨34, true, (240953/500000)⟩⟩, ⟨.polynomial 39, [78, 2, 30], ⟨48, true, (110259/250000)⟩⟩, ⟨.polynomial 87, [78, 15, 2], ⟨49, true, (503089/1000000)⟩⟩, ⟨.polynomial 40, [78, 76, 13], ⟨56, true, (59261/200000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (59261/200000)⟩, ⟨49, true, (503089/1000000)⟩, ⟨48, true, (110259/250000)⟩, ⟨34, true, (240953/500000)⟩, ⟨479, true, (266279/1000000)⟩, ⟨68, true, (54131/250000)⟩, ⟨267, true, (106181/1000000)⟩, ⟨36, true, (263827/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 88, [19, 18, 61], ⟨18, true, (457697/1000000)⟩⟩, ⟨.polynomial 43, [76, 7, 67], ⟨247, true, (292181/1000000)⟩⟩, ⟨.polynomial 89, [14, 8, 65], ⟨126, true, (330741/1000000)⟩⟩, ⟨.polynomial 99, [15, 19, 64], ⟨128, true, (242721/500000)⟩⟩, ⟨.polynomial 90, [75, 19, 18], ⟨357, true, (309053/1000000)⟩⟩, ⟨.polynomial 48, [75, 20, 68], ⟨136, true, (72937/250000)⟩⟩, ⟨.polynomial 91, [20, 26, 66], ⟨578, true, (66069/200000)⟩⟩, ⟨.polynomial 52, [67, 20, 66], ⟨789, true, (295237/1000000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (295237/1000000)⟩, ⟨578, true, (66069/200000)⟩, ⟨136, true, (72937/250000)⟩, ⟨357, true, (309053/1000000)⟩, ⟨128, true, (242721/500000)⟩, ⟨126, true, (330741/1000000)⟩, ⟨247, true, (292181/1000000)⟩, ⟨18, true, (457697/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [10, 66], ⟨248, true, (92097/500000)⟩⟩, ⟨.polynomial 92, [8, 54], ⟨13, true, (195757/1000000)⟩⟩, ⟨.polynomial 57, [31], ⟨135, false, (871221/1000000)⟩⟩, ⟨.polynomial 57, [40], ⟨345, false, (290921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [69, 83, 12, 19, 2, 1], ⟨136, false, (7242/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 33, 18, 13, 91, 77, 35], ⟨169, true, (93671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 6, 31, 32, 41, 82, 81], ⟨457, true, (186151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 26, 12, 90, 91, 87, 39], ⟨368, true, (61087/500000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (61087/500000)⟩, ⟨457, true, (186151/1000000)⟩, ⟨169, true, (93671/500000)⟩, ⟨136, false, (7242/15625)⟩, ⟨345, false, (290921/1000000)⟩, ⟨135, false, (871221/1000000)⟩, ⟨13, true, (195757/1000000)⟩, ⟨248, true, (92097/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 24, 28, 14, 92, 88, 40], ⟨378, true, (184657/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [52, 83, 23, 92, 43, 84, 49], ⟨569, true, (38369/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [65, 10, 91, 34, 9, 67], ⟨247, false, (234357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [65, 30, 13, 29, 102, 47, 101], ⟨26, true, (5779/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 29, 90, 15, 9], ⟨357, false, (535601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 30, 91, 16, 9, 61], ⟨457, false, (269137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 36, 37, 93, 94, 90, 45], ⟨468, true, (131983/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 86, 38, 93, 48, 87, 5], ⟨579, true, (154237/1000000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (154237/1000000)⟩, ⟨468, true, (131983/1000000)⟩, ⟨457, false, (269137/1000000)⟩, ⟨357, false, (535601/1000000)⟩, ⟨26, true, (5779/31250)⟩, ⟨247, false, (234357/500000)⟩, ⟨569, true, (38369/250000)⟩, ⟨378, true, (184657/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨579, true, (154237/1000000)⟩, ⟨468, true, (131983/1000000)⟩, ⟨457, false, (269137/1000000)⟩, ⟨357, false, (535601/1000000)⟩, ⟨26, true, (5779/31250)⟩, ⟨247, false, (234357/500000)⟩, ⟨569, true, (38369/250000)⟩, ⟨378, true, (184657/1000000)⟩, ⟨368, true, (61087/500000)⟩, ⟨457, true, (186151/1000000)⟩, ⟨169, true, (93671/500000)⟩, ⟨789, true, (295237/1000000)⟩, ⟨578, true, (66069/200000)⟩, ⟨136, true, (72937/250000)⟩, ⟨128, true, (242721/500000)⟩, ⟨247, true, (292181/1000000)⟩, ⟨18, true, (457697/1000000)⟩, ⟨56, true, (59261/200000)⟩, ⟨49, true, (503089/1000000)⟩, ⟨34, true, (240953/500000)⟩, ⟨479, true, (266279/1000000)⟩, ⟨68, true, (54131/250000)⟩, ⟨267, true, (106181/1000000)⟩, ⟨36, true, (263827/1000000)⟩, ⟨147, true, (35029/200000)⟩, ⟨157, true, (12131/50000)⟩, ⟨679, true, (109237/1000000)⟩, ⟨567, true, (22061/200000)⟩, ⟨367, true, (26437/250000)⟩, ⟨345, true, (128779/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [67, 28], ⟨35, true, (352799/500000)⟩⟩, ⟨.polynomial 59, [57, 27], ⟨249, true, (709087/1000000)⟩⟩, ⟨.polynomial 60, [24, 52], ⟨289, true, (706031/1000000)⟩⟩, ⟨.polynomial 0, [30, 56], ⟨135, true, (142031/200000)⟩⟩, ⟨.polynomial 1, [8, 75, 69], ⟨24, true, (23183/62500)⟩⟩, ⟨.polynomial 62, [75, 74, 14], ⟨45, true, (372151/1000000)⟩⟩, ⟨.polynomial 64, [77, 27, 7], ⟨48, true, (441507/1000000)⟩⟩, ⟨.polynomial 67, [71, 70, 7], ⟨259, true, (340237/1000000)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (340237/1000000)⟩, ⟨48, true, (441507/1000000)⟩, ⟨45, true, (372151/1000000)⟩, ⟨24, true, (23183/62500)⟩, ⟨135, true, (142031/200000)⟩, ⟨289, true, (706031/1000000)⟩, ⟨249, true, (709087/1000000)⟩, ⟨35, true, (352799/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 69, [69, 67, 14], ⟨359, true, (84869/250000)⟩⟩, ⟨.polynomial 70, [69, 16, 60], ⟨138, true, (370657/1000000)⟩⟩, ⟨.polynomial 72, [66, 11, 60], ⟨478, true, (317983/1000000)⟩⟩, ⟨.polynomial 74, [63, 21, 60], ⟨189, true, (186671/500000)⟩⟩, ⟨.polynomial 11, [41, 2, 74, 8, 48], ⟨358, true, (129809/1000000)⟩⟩, ⟨.polynomial 93, [12, 71, 7, 0, 55], ⟨345, true, (64991/500000)⟩⟩, ⟨.polynomial 94, [31, 22, 35, 75, 60], ⟨568, true, (32187/250000)⟩⟩, ⟨.polynomial 76, [85, 79, 84, 30, 17], ⟨27, true, (66549/500000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (66549/500000)⟩, ⟨568, true, (32187/250000)⟩, ⟨345, true, (64991/500000)⟩, ⟨358, true, (129809/1000000)⟩, ⟨189, true, (186671/500000)⟩, ⟨478, true, (317983/1000000)⟩, ⟨138, true, (370657/1000000)⟩, ⟨359, true, (84869/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 77, [86, 41, 85, 40, 18], ⟨17, true, (72179/500000)⟩⟩, ⟨.polynomial 78, [87, 29, 86, 6, 19], ⟨78, true, (224029/1000000)⟩⟩, ⟨.polynomial 79, [88, 18, 87, 38, 20], ⟨79, true, (36327/250000)⟩⟩, ⟨.polynomial 80, [30, 14, 16, 89, 82, 12, 62], ⟨278, true, (10531/40000)⟩⟩, ⟨.polynomial 81, [33, 90, 73, 39, 80, 91, 65], ⟨367, true, (53519/500000)⟩⟩, ⟨.polynomial 95, [76, 91, 74, 15, 46, 92, 66], ⟨567, true, (55379/500000)⟩⟩, ⟨.polynomial 82, [72, 40, 33, 93, 71, 92, 66], ⟨679, true, (22017/200000)⟩⟩, ⟨.polynomial 83, [39, 86, 11, 7, 91, 3, 64], ⟨127, true, (133191/1000000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (133191/1000000)⟩, ⟨679, true, (22017/200000)⟩, ⟨567, true, (55379/500000)⟩, ⟨367, true, (53519/500000)⟩, ⟨278, true, (10531/40000)⟩, ⟨79, true, (36327/250000)⟩, ⟨78, true, (224029/1000000)⟩, ⟨17, true, (72179/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 100, [77, 10, 80, 20, 48, 85, 27], ⟨146, true, (17629/100000)⟩⟩, ⟨.polynomial 96, [19, 33, 83, 48, 18, 86, 67], ⟨346, true, (126713/1000000)⟩⟩, ⟨.polynomial 28, [25, 79, 87, 9, 43, 86, 72], ⟨157, true, (243619/1000000)⟩⟩, ⟨.polynomial 101, [21, 78, 85, 10, 20, 0, 69], ⟨147, true, (177519/1000000)⟩⟩, ⟨.polynomial 97, [27, 80, 89, 44, 45, 18, 59], ⟨36, true, (16639/62500)⟩⟩, ⟨.polynomial 85, [94, 80, 85, 43, 44, 81, 61], ⟨267, true, (13441/125000)⟩⟩, ⟨.polynomial 86, [24, 80, 99, 31, 100, 15, 32], ⟨68, true, (218691/1000000)⟩⟩, ⟨.polynomial 35, [46, 80, 94, 32, 29, 81, 69], ⟨479, true, (133757/500000)⟩⟩]
def state38 : List Endpoint := [⟨479, true, (133757/500000)⟩, ⟨68, true, (218691/1000000)⟩, ⟨267, true, (13441/125000)⟩, ⟨36, true, (16639/62500)⟩, ⟨147, true, (177519/1000000)⟩, ⟨157, true, (243619/1000000)⟩, ⟨346, true, (126713/1000000)⟩, ⟨146, true, (17629/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨479, true, (133757/500000)⟩, ⟨68, true, (218691/1000000)⟩, ⟨267, true, (13441/125000)⟩, ⟨36, true, (16639/62500)⟩, ⟨147, true, (177519/1000000)⟩, ⟨157, true, (243619/1000000)⟩, ⟨346, true, (126713/1000000)⟩, ⟨146, true, (17629/100000)⟩, ⟨127, true, (133191/1000000)⟩, ⟨679, true, (22017/200000)⟩, ⟨567, true, (55379/500000)⟩, ⟨367, true, (53519/500000)⟩, ⟨278, true, (10531/40000)⟩, ⟨79, true, (36327/250000)⟩, ⟨78, true, (224029/1000000)⟩, ⟨17, true, (72179/500000)⟩, ⟨568, true, (32187/250000)⟩, ⟨345, true, (64991/500000)⟩, ⟨189, true, (186671/500000)⟩, ⟨478, true, (317983/1000000)⟩, ⟨138, true, (370657/1000000)⟩, ⟨359, true, (84869/250000)⟩, ⟨259, true, (340237/1000000)⟩, ⟨45, true, (372151/1000000)⟩, ⟨24, true, (23183/62500)⟩, ⟨135, true, (142031/200000)⟩, ⟨579, true, (154237/1000000)⟩, ⟨468, true, (131983/1000000)⟩, ⟨247, false, (234357/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨138, false, (73475537332853/125500000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 37, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 98, [3, 70, 6], ⟨34, true, (485937/1000000)⟩⟩, ⟨.polynomial 39, [71, 2, 28], ⟨48, true, (221837/500000)⟩⟩, ⟨.polynomial 87, [71, 15, 2], ⟨49, true, (252911/500000)⟩⟩, ⟨.polynomial 40, [71, 69, 13], ⟨56, true, (148379/500000)⟩⟩, ⟨.polynomial 88, [19, 18, 54], ⟨18, true, (461387/1000000)⟩⟩, ⟨.polynomial 43, [69, 7, 60], ⟨247, true, (36691/125000)⟩⟩, ⟨.polynomial 89, [14, 8, 58], ⟨126, true, (333719/1000000)⟩⟩, ⟨.polynomial 99, [15, 19, 57], ⟨128, true, (244733/500000)⟩⟩]
def state39 : List Endpoint := [⟨128, true, (244733/500000)⟩, ⟨126, true, (333719/1000000)⟩, ⟨247, true, (36691/125000)⟩, ⟨18, true, (461387/1000000)⟩, ⟨56, true, (148379/500000)⟩, ⟨49, true, (252911/500000)⟩, ⟨48, true, (221837/500000)⟩, ⟨34, true, (485937/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [68, 19, 18], ⟨357, true, (77699/250000)⟩⟩, ⟨.polynomial 48, [68, 20, 61], ⟨136, true, (146519/500000)⟩⟩, ⟨.polynomial 91, [20, 26, 59], ⟨578, true, (166253/500000)⟩⟩, ⟨.polynomial 52, [60, 20, 59], ⟨789, true, (59217/200000)⟩⟩, ⟨.polynomial 53, [10, 59], ⟨248, true, (11581/62500)⟩⟩, ⟨.polynomial 92, [8, 47], ⟨13, true, (39467/200000)⟩⟩, ⟨.polynomial 57, [31], ⟨135, false, (435009/500000)⟩⟩, ⟨.polynomial 57, [40], ⟨345, false, (57969/200000)⟩⟩]
def state40 : List Endpoint := [⟨345, false, (57969/200000)⟩, ⟨135, false, (435009/500000)⟩, ⟨13, true, (39467/200000)⟩, ⟨248, true, (11581/62500)⟩, ⟨789, true, (59217/200000)⟩, ⟨578, true, (166253/500000)⟩, ⟨136, true, (146519/500000)⟩, ⟨357, true, (77699/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [62, 76, 12, 19, 2, 1], ⟨136, false, (231101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 33, 18, 13, 84, 70, 35], ⟨169, true, (46979/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 6, 31, 32, 41, 75, 74], ⟨457, true, (93649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 26, 12, 83, 84, 80, 39], ⟨368, true, (6123/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 24, 28, 14, 85, 81, 40], ⟨378, true, (2906/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [49, 76, 23, 85, 43, 77, 47], ⟨569, true, (30841/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [58, 10, 84, 34, 9, 60], ⟨247, false, (467749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 30, 13, 29, 95, 47, 94], ⟨26, true, (185919/1000000)⟩⟩]
def state41 : List Endpoint := [⟨26, true, (185919/1000000)⟩, ⟨247, false, (467749/1000000)⟩, ⟨569, true, (30841/200000)⟩, ⟨378, true, (2906/15625)⟩, ⟨368, true, (6123/50000)⟩, ⟨457, true, (93649/500000)⟩, ⟨169, true, (46979/250000)⟩, ⟨136, false, (231101/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 29, 83, 15, 9], ⟨357, false, (533399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 30, 84, 16, 9, 54], ⟨457, false, (268767/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 36, 37, 86, 87, 83, 45], ⟨468, true, (66113/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 79, 38, 86, 48, 80, 5], ⟨579, true, (38727/250000)⟩⟩, ⟨.polynomial 58, [94, 39], ⟨35, true, (88361/125000)⟩⟩, ⟨.polynomial 59, [84, 38], ⟨249, true, (141987/200000)⟩⟩, ⟨.polynomial 60, [32, 79], ⟨289, true, (353689/500000)⟩⟩, ⟨.polynomial 0, [41, 83], ⟨135, true, (44413/62500)⟩⟩]
def state42 : List Endpoint := [⟨135, true, (44413/62500)⟩, ⟨289, true, (353689/500000)⟩, ⟨249, true, (141987/200000)⟩, ⟨35, true, (88361/125000)⟩, ⟨579, true, (38727/250000)⟩, ⟨468, true, (66113/500000)⟩, ⟨457, false, (268767/1000000)⟩, ⟨357, false, (533399/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [8, 102, 96], ⟨24, true, (371919/1000000)⟩⟩, ⟨.polynomial 62, [102, 101, 14], ⟨45, true, (186649/500000)⟩⟩, ⟨.polynomial 64, [104, 35, 7], ⟨48, true, (443917/1000000)⟩⟩, ⟨.polynomial 67, [98, 97, 7], ⟨259, true, (85227/250000)⟩⟩, ⟨.polynomial 69, [96, 94, 14], ⟨359, true, (68041/200000)⟩⟩, ⟨.polynomial 70, [96, 16, 87], ⟨138, true, (23249/62500)⟩⟩, ⟨.polynomial 72, [93, 11, 87], ⟨478, true, (159113/500000)⟩⟩, ⟨.polynomial 74, [90, 21, 87], ⟨189, true, (93479/250000)⟩⟩]
def state43 : List Endpoint := [⟨189, true, (93479/250000)⟩, ⟨478, true, (159113/500000)⟩, ⟨138, true, (23249/62500)⟩, ⟨359, true, (68041/200000)⟩, ⟨259, true, (85227/250000)⟩, ⟨48, true, (443917/1000000)⟩, ⟨45, true, (186649/500000)⟩, ⟨24, true, (371919/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨189, true, (93479/250000)⟩, ⟨478, true, (159113/500000)⟩, ⟨138, true, (23249/62500)⟩, ⟨359, true, (68041/200000)⟩, ⟨259, true, (85227/250000)⟩, ⟨48, true, (443917/1000000)⟩, ⟨45, true, (186649/500000)⟩, ⟨24, true, (371919/1000000)⟩, ⟨135, true, (44413/62500)⟩, ⟨289, true, (353689/500000)⟩, ⟨249, true, (141987/200000)⟩, ⟨35, true, (88361/125000)⟩, ⟨579, true, (38727/250000)⟩, ⟨468, true, (66113/500000)⟩, ⟨457, false, (268767/1000000)⟩, ⟨357, false, (533399/1000000)⟩, ⟨247, false, (467749/1000000)⟩, ⟨368, true, (6123/50000)⟩, ⟨136, false, (231101/500000)⟩, ⟨789, true, (59217/200000)⟩, ⟨578, true, (166253/500000)⟩, ⟨136, true, (146519/500000)⟩, ⟨128, true, (244733/500000)⟩, ⟨247, true, (36691/125000)⟩, ⟨18, true, (461387/1000000)⟩, ⟨56, true, (148379/500000)⟩, ⟨49, true, (252911/500000)⟩, ⟨34, true, (485937/1000000)⟩, ⟨479, true, (133757/500000)⟩, ⟨68, true, (218691/1000000)⟩, ⟨36, true, (16639/62500)⟩, ⟨147, true, (177519/1000000)⟩, ⟨157, true, (243619/1000000)⟩, ⟨345, true, (64991/500000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (37383484499407/62750000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 28, 29, 30, 32, 34, 35, 36, 37, 39, 40, 41, 43, 44, 45, 57, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 11, [33, 2, 65, 8, 39], ⟨358, true, (130563/1000000)⟩⟩, ⟨.polynomial 93, [12, 62, 7, 0, 46], ⟨345, true, (13061/100000)⟩⟩, ⟨.polynomial 94, [27, 19, 31, 66, 51], ⟨568, true, (129529/1000000)⟩⟩, ⟨.polynomial 76, [76, 70, 75, 26, 17], ⟨27, true, (33437/250000)⟩⟩, ⟨.polynomial 77, [77, 36, 76, 35, 18], ⟨17, true, (36431/250000)⟩⟩, ⟨.polynomial 78, [78, 25, 77, 6, 19], ⟨78, true, (225169/1000000)⟩⟩, ⟨.polynomial 79, [79, 18, 78, 34, 20], ⟨79, true, (18271/125000)⟩⟩, ⟨.polynomial 80, [26, 14, 16, 80, 73, 12, 53], ⟨278, true, (6611/25000)⟩⟩]
def state44 : List Endpoint := [⟨278, true, (6611/25000)⟩, ⟨79, true, (18271/125000)⟩, ⟨78, true, (225169/1000000)⟩, ⟨17, true, (36431/250000)⟩, ⟨27, true, (33437/250000)⟩, ⟨568, true, (129529/1000000)⟩, ⟨345, true, (13061/100000)⟩, ⟨358, true, (130563/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 81, [29, 81, 64, 35, 71, 82, 56], ⟨367, true, (21539/200000)⟩⟩, ⟨.polynomial 95, [67, 82, 65, 15, 41, 83, 57], ⟨567, true, (111023/1000000)⟩⟩, ⟨.polynomial 82, [63, 36, 29, 84, 62, 83, 57], ⟨679, true, (1727/15625)⟩⟩, ⟨.polynomial 83, [35, 77, 11, 7, 82, 3, 55], ⟨127, true, (13407/100000)⟩⟩, ⟨.polynomial 100, [68, 10, 71, 20, 43, 76, 27], ⟨146, true, (8881/50000)⟩⟩, ⟨.polynomial 96, [19, 30, 74, 43, 18, 77, 58], ⟨346, true, (7969/62500)⟩⟩, ⟨.polynomial 28, [25, 70, 78, 9, 39, 77, 63], ⟨157, true, (6107/25000)⟩⟩, ⟨.polynomial 101, [21, 69, 76, 10, 20, 0, 60], ⟨147, true, (17879/100000)⟩⟩]
def state45 : List Endpoint := [⟨147, true, (17879/100000)⟩, ⟨157, true, (6107/25000)⟩, ⟨346, true, (7969/62500)⟩, ⟨146, true, (8881/50000)⟩, ⟨127, true, (13407/100000)⟩, ⟨679, true, (1727/15625)⟩, ⟨567, true, (111023/1000000)⟩, ⟨367, true, (21539/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 97, [27, 71, 80, 40, 41, 18, 51], ⟨36, true, (10699/40000)⟩⟩, ⟨.polynomial 85, [85, 71, 76, 39, 40, 72, 53], ⟨267, true, (3381/31250)⟩⟩, ⟨.polynomial 86, [24, 71, 90, 31, 91, 15, 32], ⟨68, true, (219743/1000000)⟩⟩, ⟨.polynomial 35, [42, 71, 85, 32, 29, 72, 60], ⟨479, true, (268089/1000000)⟩⟩, ⟨.polynomial 98, [3, 94, 6], ⟨34, true, (487979/1000000)⟩⟩, ⟨.polynomial 39, [95, 2, 34], ⟨48, true, (444969/1000000)⟩⟩, ⟨.polynomial 87, [95, 15, 2], ⟨49, true, (507257/1000000)⟩⟩, ⟨.polynomial 40, [95, 93, 13], ⟨56, true, (297023/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (297023/1000000)⟩, ⟨49, true, (507257/1000000)⟩, ⟨48, true, (444969/1000000)⟩, ⟨34, true, (487979/1000000)⟩, ⟨479, true, (268089/1000000)⟩, ⟨68, true, (219743/1000000)⟩, ⟨267, true, (3381/31250)⟩, ⟨36, true, (10699/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 88, [19, 18, 78], ⟨18, true, (463893/1000000)⟩⟩, ⟨.polynomial 43, [93, 7, 84], ⟨247, true, (18387/62500)⟩⟩, ⟨.polynomial 89, [14, 8, 82], ⟨126, true, (167631/500000)⟩⟩, ⟨.polynomial 99, [15, 19, 81], ⟨128, true, (49151/100000)⟩⟩, ⟨.polynomial 90, [92, 19, 18], ⟨357, true, (155859/500000)⟩⟩, ⟨.polynomial 48, [92, 20, 85], ⟨136, true, (58739/200000)⟩⟩, ⟨.polynomial 102, [48, 67, 85], ⟨138, false, (584219/1000000)⟩⟩, ⟨.polynomial 91, [21, 28, 84], ⟨578, true, (20847/62500)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (20847/62500)⟩, ⟨138, false, (584219/1000000)⟩, ⟨136, true, (58739/200000)⟩, ⟨357, true, (155859/500000)⟩, ⟨128, true, (49151/100000)⟩, ⟨126, true, (167631/500000)⟩, ⟨247, true, (18387/62500)⟩, ⟨18, true, (463893/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [85, 21, 84], ⟨789, true, (18533/62500)⟩⟩, ⟨.polynomial 53, [11, 84], ⟨248, true, (185837/1000000)⟩⟩, ⟨.polynomial 92, [9, 3], ⟨13, true, (198971/1000000)⟩⟩, ⟨.polynomial 57, [33], ⟨135, false, (86939/100000)⟩⟩, ⟨.polynomial 57, [44], ⟨345, false, (18087/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [87, 101, 13, 20, 2, 1], ⟨136, false, (461417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 35, 19, 14, 109, 95, 38], ⟨169, true, (37639/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [83, 6, 32, 33, 45, 100, 99], ⟨457, true, (46957/250000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (46957/250000)⟩, ⟨169, true, (37639/200000)⟩, ⟨136, false, (461417/1000000)⟩, ⟨345, false, (18087/62500)⟩, ⟨135, false, (86939/100000)⟩, ⟨13, true, (198971/1000000)⟩, ⟨248, true, (185837/1000000)⟩, ⟨789, true, (18533/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨457, true, (46957/250000)⟩, ⟨169, true, (37639/200000)⟩, ⟨136, false, (461417/1000000)⟩, ⟨345, false, (18087/62500)⟩, ⟨135, false, (86939/100000)⟩, ⟨248, true, (185837/1000000)⟩, ⟨789, true, (18533/62500)⟩, ⟨578, true, (20847/62500)⟩, ⟨136, true, (58739/200000)⟩, ⟨357, true, (155859/500000)⟩, ⟨128, true, (49151/100000)⟩, ⟨126, true, (167631/500000)⟩, ⟨247, true, (18387/62500)⟩, ⟨18, true, (463893/1000000)⟩, ⟨56, true, (297023/1000000)⟩, ⟨49, true, (507257/1000000)⟩, ⟨34, true, (487979/1000000)⟩, ⟨479, true, (268089/1000000)⟩, ⟨68, true, (219743/1000000)⟩, ⟨267, true, (3381/31250)⟩, ⟨36, true, (10699/40000)⟩, ⟨147, true, (17879/100000)⟩, ⟨157, true, (6107/25000)⟩, ⟨346, true, (7969/62500)⟩, ⟨146, true, (8881/50000)⟩, ⟨127, true, (13407/100000)⟩, ⟨679, true, (1727/15625)⟩, ⟨567, true, (111023/1000000)⟩, ⟨367, true, (21539/200000)⟩, ⟨278, true, (6611/25000)⟩, ⟨345, true, (13061/100000)⟩, ⟨478, true, (159113/500000)⟩, ⟨138, true, (23249/62500)⟩, ⟨359, true, (68041/200000)⟩, ⟨259, true, (85227/250000)⟩, ⟨24, true, (371919/1000000)⟩, ⟨579, true, (38727/250000)⟩, ⟨247, false, (467749/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 38, 41, 42, 43, 44, 47, 52, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 24, 11, 71, 72, 68, 32], ⟨368, true, (122601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 22, 26, 13, 73, 69, 33], ⟨378, true, (186639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [39, 64, 21, 73, 36, 65, 38], ⟨569, true, (154599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [47, 9, 72, 32, 8, 49], ⟨247, false, (29203/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 28, 12, 27, 83, 39, 82], ⟨26, true, (186459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 27, 71, 14, 9], ⟨357, false, (53211/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 28, 72, 15, 9, 44], ⟨457, false, (268601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 34, 35, 74, 75, 71, 38], ⟨468, true, (33091/250000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (33091/250000)⟩, ⟨457, false, (268601/1000000)⟩, ⟨357, false, (53211/100000)⟩, ⟨26, true, (186459/1000000)⟩, ⟨247, false, (29203/62500)⟩, ⟨569, true, (154599/1000000)⟩, ⟨378, true, (186639/1000000)⟩, ⟨368, true, (122601/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 67, 36, 74, 41, 68, 5], ⟨579, true, (3881/25000)⟩⟩, ⟨.polynomial 58, [82, 37], ⟨35, true, (141509/200000)⟩⟩, ⟨.polynomial 59, [72, 36], ⟨249, true, (355189/500000)⟩⟩, ⟨.polynomial 60, [30, 67], ⟨289, true, (354021/500000)⟩⟩, ⟨.polynomial 0, [39, 71], ⟨135, true, (710873/1000000)⟩⟩, ⟨.polynomial 1, [8, 90, 84], ⟨24, true, (372459/1000000)⟩⟩, ⟨.polynomial 62, [90, 89, 14], ⟨45, true, (93457/250000)⟩⟩, ⟨.polynomial 64, [92, 33, 7], ⟨48, true, (445107/1000000)⟩⟩]
def state50 : List Endpoint := [⟨48, true, (445107/1000000)⟩, ⟨45, true, (93457/250000)⟩, ⟨24, true, (372459/1000000)⟩, ⟨135, true, (710873/1000000)⟩, ⟨289, true, (354021/500000)⟩, ⟨249, true, (355189/500000)⟩, ⟨35, true, (141509/200000)⟩, ⟨579, true, (3881/25000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 67, [86, 85, 7], ⟨259, true, (8531/25000)⟩⟩, ⟨.polynomial 69, [84, 82, 14], ⟨359, true, (340599/1000000)⟩⟩, ⟨.polynomial 70, [84, 16, 75], ⟨138, true, (372639/1000000)⟩⟩, ⟨.polynomial 72, [81, 11, 75], ⟨478, true, (79591/250000)⟩⟩, ⟨.polynomial 74, [78, 21, 75], ⟨189, true, (74839/200000)⟩⟩, ⟨.polynomial 11, [51, 2, 89, 8, 64], ⟨358, true, (26191/200000)⟩⟩, ⟨.polynomial 93, [12, 86, 7, 0, 71], ⟨345, true, (65463/500000)⟩⟩, ⟨.polynomial 94, [37, 22, 41, 90, 76], ⟨568, true, (129923/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (129923/1000000)⟩, ⟨345, true, (65463/500000)⟩, ⟨358, true, (26191/200000)⟩, ⟨189, true, (74839/200000)⟩, ⟨478, true, (79591/250000)⟩, ⟨138, true, (372639/1000000)⟩, ⟨359, true, (340599/1000000)⟩, ⟨259, true, (8531/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 76, [100, 94, 99, 36, 17], ⟨27, true, (6703/50000)⟩⟩, ⟨.polynomial 77, [101, 47, 100, 46, 18], ⟨17, true, (146483/1000000)⟩⟩, ⟨.polynomial 78, [102, 33, 101, 6, 19], ⟨78, true, (112859/500000)⟩⟩, ⟨.polynomial 79, [103, 18, 102, 44, 20], ⟨79, true, (36643/250000)⟩⟩, ⟨.polynomial 80, [34, 14, 16, 104, 97, 12, 78], ⟨278, true, (132523/500000)⟩⟩, ⟨.polynomial 81, [37, 105, 88, 45, 95, 106, 81], ⟨367, true, (108029/1000000)⟩⟩, ⟨.polynomial 95, [91, 106, 89, 15, 52, 107, 82], ⟨567, true, (11117/100000)⟩⟩, ⟨.polynomial 82, [87, 46, 37, 108, 86, 107, 82], ⟨679, true, (2769/25000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (2769/25000)⟩, ⟨567, true, (11117/100000)⟩, ⟨367, true, (108029/1000000)⟩, ⟨278, true, (132523/500000)⟩, ⟨79, true, (36643/250000)⟩, ⟨78, true, (112859/500000)⟩, ⟨17, true, (146483/1000000)⟩, ⟨27, true, (6703/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨679, true, (2769/25000)⟩, ⟨567, true, (11117/100000)⟩, ⟨367, true, (108029/1000000)⟩, ⟨278, true, (132523/500000)⟩, ⟨79, true, (36643/250000)⟩, ⟨78, true, (112859/500000)⟩, ⟨17, true, (146483/1000000)⟩, ⟨27, true, (6703/50000)⟩, ⟨568, true, (129923/1000000)⟩, ⟨345, true, (65463/500000)⟩, ⟨189, true, (74839/200000)⟩, ⟨478, true, (79591/250000)⟩, ⟨138, true, (372639/1000000)⟩, ⟨359, true, (340599/1000000)⟩, ⟨259, true, (8531/25000)⟩, ⟨48, true, (445107/1000000)⟩, ⟨45, true, (93457/250000)⟩, ⟨24, true, (372459/1000000)⟩, ⟨135, true, (710873/1000000)⟩, ⟨249, true, (355189/500000)⟩, ⟨35, true, (141509/200000)⟩, ⟨579, true, (3881/25000)⟩, ⟨468, true, (33091/250000)⟩, ⟨457, false, (268601/1000000)⟩, ⟨357, false, (53211/100000)⟩, ⟨247, false, (29203/62500)⟩, ⟨368, true, (122601/1000000)⟩, ⟨136, false, (461417/1000000)⟩, ⟨128, true, (49151/100000)⟩, ⟨247, true, (18387/62500)⟩, ⟨18, true, (463893/1000000)⟩, ⟨56, true, (297023/1000000)⟩, ⟨36, true, (10699/40000)⟩, ⟨147, true, (17879/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨368, false, (430033434547/2000000000000)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨268, false, (24820437269/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 31, 34, 42, 44, 45, 46, 52, 53, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [30, 62, 10, 7, 67, 3, 42], ⟨127, true, (8411/62500)⟩⟩, ⟨.polynomial 100, [54, 10, 57, 19, 34, 61, 25], ⟨146, true, (89187/500000)⟩⟩, ⟨.polynomial 96, [18, 28, 60, 34, 17, 62, 45], ⟨346, true, (127897/1000000)⟩⟩, ⟨.polynomial 28, [23, 56, 63, 9, 34, 62, 50], ⟨157, true, (244637/1000000)⟩⟩, ⟨.polynomial 101, [20, 55, 62, 10, 19, 0, 47], ⟨147, true, (2243/12500)⟩⟩, ⟨.polynomial 97, [25, 57, 65, 35, 36, 17, 40], ⟨36, true, (8381/31250)⟩⟩, ⟨.polynomial 85, [70, 57, 62, 34, 35, 58, 42], ⟨267, true, (54263/500000)⟩⟩, ⟨.polynomial 86, [23, 57, 75, 29, 76, 15, 30], ⟨68, true, (220247/1000000)⟩⟩]
def state53 : List Endpoint := [⟨68, true, (220247/1000000)⟩, ⟨267, true, (54263/500000)⟩, ⟨36, true, (8381/31250)⟩, ⟨147, true, (2243/12500)⟩, ⟨157, true, (244637/1000000)⟩, ⟨346, true, (127897/1000000)⟩, ⟨146, true, (89187/500000)⟩, ⟨127, true, (8411/62500)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 35, [37, 57, 70, 30, 27, 58, 48], ⟨479, true, (268383/1000000)⟩⟩, ⟨.polynomial 98, [3, 79, 6], ⟨34, true, (489089/1000000)⟩⟩, ⟨.polynomial 87, [79, 14, 1], ⟨49, true, (101591/200000)⟩⟩, ⟨.polynomial 40, [79, 77, 12], ⟨56, true, (29717/100000)⟩⟩, ⟨.polynomial 88, [18, 17, 63], ⟨18, true, (465201/1000000)⟩⟩, ⟨.polynomial 43, [77, 6, 69], ⟨247, true, (147263/500000)⟩⟩, ⟨.polynomial 89, [13, 7, 67], ⟨126, true, (168051/500000)⟩⟩, ⟨.polynomial 99, [14, 18, 66], ⟨128, true, (246311/500000)⟩⟩]
def state54 : List Endpoint := [⟨128, true, (246311/500000)⟩, ⟨126, true, (168051/500000)⟩, ⟨247, true, (147263/500000)⟩, ⟨18, true, (465201/1000000)⟩, ⟨56, true, (29717/100000)⟩, ⟨49, true, (101591/200000)⟩, ⟨34, true, (489089/1000000)⟩, ⟨479, true, (268383/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 90, [76, 18, 17], ⟨357, true, (312199/1000000)⟩⟩, ⟨.polynomial 48, [76, 19, 70], ⟨136, true, (294029/1000000)⟩⟩, ⟨.polynomial 102, [45, 55, 70], ⟨138, false, (291717/500000)⟩⟩, ⟨.polynomial 91, [20, 27, 69], ⟨578, true, (334093/1000000)⟩⟩, ⟨.polynomial 52, [70, 20, 69], ⟨789, true, (7419/25000)⟩⟩, ⟨.polynomial 92, [8, 2], ⟨13, true, (199889/1000000)⟩⟩, ⟨.polynomial 57, [31], ⟨135, false, (434537/500000)⟩⟩, ⟨.polynomial 57, [41], ⟨345, false, (289127/1000000)⟩⟩]
def state55 : List Endpoint := [⟨345, false, (289127/1000000)⟩, ⟨135, false, (434537/500000)⟩, ⟨13, true, (199889/1000000)⟩, ⟨789, true, (7419/25000)⟩, ⟨578, true, (334093/1000000)⟩, ⟨138, false, (291717/500000)⟩, ⟨136, true, (294029/1000000)⟩, ⟨357, true, (312199/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [72, 84, 12, 18, 2, 1], ⟨136, false, (230499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [68, 33, 17, 13, 92, 79, 35], ⟨169, true, (188337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 5, 30, 31, 42, 84, 83], ⟨457, true, (188081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 25, 12, 91, 92, 88, 39], ⟨368, true, (12267/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 23, 27, 14, 93, 89, 40], ⟨378, true, (93483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [54, 85, 22, 93, 43, 86, 50], ⟨569, true, (154797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [69, 28, 12, 27, 102, 47, 101], ⟨26, true, (186747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [8, 27, 90, 14, 8], ⟨357, false, (531437/1000000)⟩⟩]
def state56 : List Endpoint := [⟨357, false, (531437/1000000)⟩, ⟨26, true, (186747/1000000)⟩, ⟨569, true, (154797/1000000)⟩, ⟨378, true, (93483/500000)⟩, ⟨368, true, (12267/100000)⟩, ⟨457, true, (188081/1000000)⟩, ⟨169, true, (188337/1000000)⟩, ⟨136, false, (230499/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨357, false, (531437/1000000)⟩, ⟨26, true, (186747/1000000)⟩, ⟨569, true, (154797/1000000)⟩, ⟨378, true, (93483/500000)⟩, ⟨368, true, (12267/100000)⟩, ⟨457, true, (188081/1000000)⟩, ⟨169, true, (188337/1000000)⟩, ⟨136, false, (230499/500000)⟩, ⟨345, false, (289127/1000000)⟩, ⟨135, false, (434537/500000)⟩, ⟨789, true, (7419/25000)⟩, ⟨578, true, (334093/1000000)⟩, ⟨136, true, (294029/1000000)⟩, ⟨357, true, (312199/1000000)⟩, ⟨128, true, (246311/500000)⟩, ⟨247, true, (147263/500000)⟩, ⟨18, true, (465201/1000000)⟩, ⟨56, true, (29717/100000)⟩, ⟨49, true, (101591/200000)⟩, ⟨34, true, (489089/1000000)⟩, ⟨479, true, (268383/1000000)⟩, ⟨68, true, (220247/1000000)⟩, ⟨267, true, (54263/500000)⟩, ⟨36, true, (8381/31250)⟩, ⟨147, true, (2243/12500)⟩, ⟨157, true, (244637/1000000)⟩, ⟨567, true, (11117/100000)⟩, ⟨367, true, (108029/1000000)⟩, ⟨345, true, (65463/500000)⟩, ⟨478, true, (79591/250000)⟩, ⟨359, true, (340599/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51743861407/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 41, 43, 45, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [9, 25, 53, 13, 8, 31], ⟨457, false, (134253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 27, 28, 55, 56, 53, 30], ⟨468, true, (66219/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 49, 29, 55, 32, 50, 4], ⟨579, true, (19427/125000)⟩⟩, ⟨.polynomial 58, [63, 30], ⟨35, true, (707879/1000000)⟩⟩, ⟨.polynomial 60, [26, 48], ⟨289, true, (88547/125000)⟩⟩, ⟨.polynomial 0, [31, 52], ⟨135, true, (35551/50000)⟩⟩, ⟨.polynomial 1, [7, 70, 64], ⟨24, true, (372747/1000000)⟩⟩, ⟨.polynomial 62, [70, 69, 12], ⟨45, true, (374081/1000000)⟩⟩]
def state57 : List Endpoint := [⟨45, true, (374081/1000000)⟩, ⟨24, true, (372747/1000000)⟩, ⟨135, true, (35551/50000)⟩, ⟨289, true, (88547/125000)⟩, ⟨35, true, (707879/1000000)⟩, ⟨579, true, (19427/125000)⟩, ⟨468, true, (66219/500000)⟩, ⟨457, false, (134253/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 64, [72, 29, 6], ⟨48, true, (89137/200000)⟩⟩, ⟨.polynomial 70, [62, 12, 54], ⟨138, true, (186483/500000)⟩⟩, ⟨.polynomial 72, [60, 8, 54], ⟨478, true, (159219/500000)⟩⟩, ⟨.polynomial 74, [57, 17, 54], ⟨189, true, (374337/1000000)⟩⟩, ⟨.polynomial 11, [40, 2, 67, 6, 47], ⟨358, true, (65577/500000)⟩⟩, ⟨.polynomial 93, [9, 65, 5, 0, 51], ⟨345, true, (32771/250000)⟩⟩, ⟨.polynomial 94, [31, 18, 35, 68, 56], ⟨568, true, (65059/500000)⟩⟩, ⟨.polynomial 76, [78, 72, 77, 30, 14], ⟨27, true, (134223/1000000)⟩⟩]
def state58 : List Endpoint := [⟨27, true, (134223/1000000)⟩, ⟨568, true, (65059/500000)⟩, ⟨345, true, (32771/250000)⟩, ⟨358, true, (65577/500000)⟩, ⟨189, true, (374337/1000000)⟩, ⟨478, true, (159219/500000)⟩, ⟨138, true, (186483/500000)⟩, ⟨48, true, (89137/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [79, 41, 78, 40, 15], ⟨17, true, (146883/1000000)⟩⟩, ⟨.polynomial 78, [80, 28, 79, 6, 16], ⟨78, true, (226011/1000000)⟩⟩, ⟨.polynomial 79, [81, 15, 80, 38, 17], ⟨79, true, (146787/1000000)⟩⟩, ⟨.polynomial 80, [29, 12, 14, 82, 75, 10, 58], ⟨278, true, (132679/500000)⟩⟩, ⟨.polynomial 81, [32, 83, 67, 39, 73, 84, 61], ⟨367, true, (108207/1000000)⟩⟩, ⟨.polynomial 95, [70, 84, 68, 13, 46, 85, 62], ⟨567, true, (22249/200000)⟩⟩, ⟨.polynomial 82, [66, 40, 32, 86, 65, 85, 62], ⟨679, true, (55437/500000)⟩⟩, ⟨.polynomial 83, [39, 79, 11, 7, 84, 3, 60], ⟨127, true, (3371/25000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (3371/25000)⟩, ⟨679, true, (55437/500000)⟩, ⟨567, true, (22249/200000)⟩, ⟨367, true, (108207/1000000)⟩, ⟨278, true, (132679/500000)⟩, ⟨79, true, (146787/1000000)⟩, ⟨78, true, (226011/1000000)⟩, ⟨17, true, (146883/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨127, true, (3371/25000)⟩, ⟨679, true, (55437/500000)⟩, ⟨567, true, (22249/200000)⟩, ⟨367, true, (108207/1000000)⟩, ⟨79, true, (146787/1000000)⟩, ⟨78, true, (226011/1000000)⟩, ⟨17, true, (146883/1000000)⟩, ⟨568, true, (65059/500000)⟩, ⟨345, true, (32771/250000)⟩, ⟨478, true, (159219/500000)⟩, ⟨138, true, (186483/500000)⟩, ⟨48, true, (89137/200000)⟩, ⟨45, true, (374081/1000000)⟩, ⟨135, true, (35551/50000)⟩, ⟨35, true, (707879/1000000)⟩, ⟨468, true, (66219/500000)⟩, ⟨457, false, (134253/500000)⟩, ⟨368, true, (12267/100000)⟩, ⟨128, true, (246311/500000)⟩, ⟨247, true, (147263/500000)⟩, ⟨18, true, (465201/1000000)⟩, ⟨56, true, (29717/100000)⟩, ⟨36, true, (8381/31250)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51592240841/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 5, 6, 7, 9, 10, 13, 14, 15, 16, 18, 20, 22, 23, 28, 38, 39, 40, 41, 47, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 96, [12, 17, 41, 22, 11, 43, 30], ⟨346, true, (1281/10000)⟩⟩, ⟨.polynomial 28, [15, 38, 44, 7, 22, 43, 33], ⟨157, true, (30603/125000)⟩⟩, ⟨.polynomial 101, [14, 37, 43, 8, 13, 0, 32], ⟨147, true, (89883/500000)⟩⟩, ⟨.polynomial 97, [17, 39, 46, 23, 24, 13, 27], ⟨36, true, (67141/250000)⟩⟩, ⟨.polynomial 85, [50, 39, 43, 22, 23, 40, 29], ⟨267, true, (21741/200000)⟩⟩, ⟨.polynomial 86, [17, 39, 54, 20, 55, 12, 21], ⟨68, true, (110253/500000)⟩⟩, ⟨.polynomial 98, [2, 57, 5], ⟨34, true, (7651/15625)⟩⟩, ⟨.polynomial 40, [56, 55, 9], ⟨56, true, (59449/200000)⟩⟩]
def state60 : List Endpoint := [⟨56, true, (59449/200000)⟩, ⟨34, true, (7651/15625)⟩, ⟨68, true, (110253/500000)⟩, ⟨267, true, (21741/200000)⟩, ⟨36, true, (67141/250000)⟩, ⟨147, true, (89883/500000)⟩, ⟨157, true, (30603/125000)⟩, ⟨346, true, (1281/10000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 43, [54, 3, 47], ⟨247, true, (58941/200000)⟩⟩, ⟨.polynomial 90, [52, 12, 11], ⟨357, true, (78113/250000)⟩⟩, ⟨.polynomial 48, [52, 13, 47], ⟨136, true, (294207/1000000)⟩⟩, ⟨.polynomial 52, [45, 12, 44], ⟨789, true, (148437/500000)⟩⟩, ⟨.polynomial 57, [20], ⟨135, false, (217229/250000)⟩⟩, ⟨.polynomial 57, [26], ⟨345, false, (14449/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [43, 2, 18, 19, 26, 55, 54], ⟨457, true, (188203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [43, 12, 15, 6, 62, 59, 25], ⟨378, true, (187133/1000000)⟩⟩]
def state61 : List Endpoint := [⟨378, true, (187133/1000000)⟩, ⟨457, true, (188203/1000000)⟩, ⟨345, false, (14449/50000)⟩, ⟨135, false, (217229/250000)⟩, ⟨789, true, (148437/500000)⟩, ⟨136, true, (294207/1000000)⟩, ⟨357, true, (78113/250000)⟩, ⟨247, true, (58941/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨378, true, (187133/1000000)⟩, ⟨457, true, (188203/1000000)⟩, ⟨345, false, (14449/50000)⟩, ⟨135, false, (217229/250000)⟩, ⟨136, true, (294207/1000000)⟩, ⟨357, true, (78113/250000)⟩, ⟨56, true, (59449/200000)⟩, ⟨34, true, (7651/15625)⟩, ⟨68, true, (110253/500000)⟩, ⟨147, true, (89883/500000)⟩, ⟨157, true, (30603/125000)⟩, ⟨567, true, (22249/200000)⟩, ⟨367, true, (108207/1000000)⟩, ⟨345, true, (32771/250000)⟩, ⟨478, true, (159219/500000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (13783895827/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨156, true, (564000364779/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 5, 6, 8, 9, 10, 13, 14, 18, 19, 24, 25, 39, 42, 43, 46, 47, 48, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [3, 10, 27, 5, 3], ⟨357, false, (132773/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [4, 11, 28, 6, 3, 16], ⟨457, false, (134227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [1, 13, 14, 30, 31, 28, 16], ⟨468, true, (33119/250000)⟩⟩, ⟨.polynomial 58, [35, 15], ⟨35, true, (708057/1000000)⟩⟩, ⟨.polynomial 0, [15, 27], ⟨135, true, (142219/200000)⟩⟩, ⟨.polynomial 62, [39, 38, 6], ⟨45, true, (374203/1000000)⟩⟩, ⟨.polynomial 64, [41, 14, 3], ⟨48, true, (222991/500000)⟩⟩, ⟨.polynomial 70, [34, 7, 28], ⟨138, true, (373133/1000000)⟩⟩]
def state62 : List Endpoint := [⟨138, true, (373133/1000000)⟩, ⟨48, true, (222991/500000)⟩, ⟨45, true, (374203/1000000)⟩, ⟨135, true, (142219/200000)⟩, ⟨35, true, (708057/1000000)⟩, ⟨468, true, (33119/250000)⟩, ⟨457, false, (134227/500000)⟩, ⟨357, false, (132773/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 11, [21, 0, 37, 3, 25], ⟨358, true, (65627/500000)⟩⟩, ⟨.polynomial 93, [5, 35, 3, 0, 27], ⟨345, true, (32791/250000)⟩⟩, ⟨.polynomial 77, [44, 20, 43, 19, 8], ⟨17, true, (147089/1000000)⟩⟩, ⟨.polynomial 81, [15, 45, 34, 18, 38, 46, 30], ⟨367, true, (1083/10000)⟩⟩, ⟨.polynomial 95, [36, 46, 35, 6, 22, 47, 31], ⟨567, true, (27821/250000)⟩⟩, ⟨.polynomial 28, [9, 36, 41, 2, 19, 40, 33], ⟨157, true, (122461/500000)⟩⟩, ⟨.polynomial 101, [8, 35, 40, 3, 7, 0, 32], ⟨147, true, (179933/1000000)⟩⟩, ⟨.polynomial 90, [43, 3, 2], ⟨357, true, (39073/125000)⟩⟩]
def state63 : List Endpoint := [⟨357, true, (39073/125000)⟩, ⟨147, true, (179933/1000000)⟩, ⟨157, true, (122461/500000)⟩, ⟨567, true, (27821/250000)⟩, ⟨367, true, (1083/10000)⟩, ⟨17, true, (147089/1000000)⟩, ⟨345, true, (32791/250000)⟩, ⟨358, true, (65627/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨357, true, (39073/125000)⟩, ⟨147, true, (179933/1000000)⟩, ⟨157, true, (122461/500000)⟩, ⟨345, true, (32791/250000)⟩, ⟨135, true, (142219/200000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (151560133849971/251000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 6, 11, 31, 32, 37, 38, 39, 41, 43, 44, 46, 47, 48, 49, 50, 51] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 57, [3], ⟨135, false, (217209/250000)⟩⟩, ⟨.polynomial 57, [5], ⟨345, false, (57781/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [1, 4, 13, 2, 0, 7], ⟨457, false, (268427/1000000)⟩⟩, ⟨.polynomial 77, [20, 5, 19, 4, 0], ⟨17, true, (36799/250000)⟩⟩, ⟨.polynomial 41, [0, 19, 13], ⟨16, true, (83299/250000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (83299/250000)⟩, ⟨17, true, (36799/250000)⟩, ⟨457, false, (268427/1000000)⟩, ⟨345, false, (57781/200000)⟩, ⟨135, false, (217209/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
namespace CoordinateRelation1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
end CoordinateRelation1
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), (2,[6, 9]), (-1,[3, 6]), (-1,[9]), (-2,[7, 8]), (1,[7]), (1,[3, 8]), (1,[8, 13]), (-1,[6, 13]), (-1,[9, 12]), (1,[7, 12]), ((-10137/20000),[])]
namespace CoordinateRelation2
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
end CoordinateRelation2
def factor2 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), (2,[6, 9]), (-1,[6]), (-1,[4, 9]), (-2,[7, 8]), (1,[4, 7]), (1,[8]), (-1,[5, 6]), (1,[5, 8]), ((-10137/20000),[])]
namespace CoordinateRelation3
def terms : SignedPoly := [((-279/500),[]), (1,[(3,8,9)]), (1,[(3,9,1)]), (-1,[(3,6,7)]), (1,[(9,6,7)])]
end CoordinateRelation3
def factor3 : Polynomial := [(1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), (1,[5, 12]), (-1,[2, 5]), (1,[2, 9]), (-1,[2, 7]), (1,[8, 13]), (-1,[6, 13]), (-1,[9, 12]), (1,[7, 12]), ((-279/500),[])]
namespace CoordinateRelation4
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
end CoordinateRelation4
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[10]), (1,[]), (-1,[2, 11]), (1,[2, 3])]
namespace CoordinateRelation5
def terms : SignedPoly := [(0,[]), (1,[(4,5,9)]), (-1,[(5,9,1)])]
end CoordinateRelation5
def factor5 : Polynomial := [(-1,[3, 4]), (-1,[13]), (1,[]), (1,[3, 12]), (-1,[5, 12]), (1,[4, 5])]
namespace CoordinateRelation6
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
end CoordinateRelation6
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (1,[3, 4]), (-1,[2, 3])]
def factor7 : Polynomial := [(1,[2]),(-1,[4])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5]), ((151560133849971/251000000000000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-83299/250000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1]), ((-31/251),[])]
def factor21 : Polynomial := [(-1,[3]), ((220/251),[])]
def factor22 : Polynomial := [(-1,[1]), ((99463/250000),[])]
def factor23 : Polynomial := [(1,[3]), ((-570253/1000000),[])]
def factor24 : Polynomial := [(-1,[7]), ((1026577/2000000),[])]
def factor25 : Polynomial := [(1,[0]), ((-31/251),[])]
def factor26 : Polynomial := [(1,[6]), ((-576321/1000000),[])]
def factor27 : Polynomial := [(1,[9]), ((-349643/1000000),[])]
def factor28 : Polynomial := [(-1,[13]), (1,[])]
def factor29 : Polynomial := [(-1,[2]), ((220/251),[])]
def factor30 : Polynomial := [(-1,[5]), ((220/251),[])]
def factor31 : Polynomial := [(1,[11]), ((-31/251),[])]
def factor32 : Polynomial := [(1,[4]), ((-595917/1000000),[])]
def factor33 : Polynomial := [(-1,[4]), ((220/251),[])]
def factor34 : Polynomial := [(-1,[9]), ((327769/500000),[])]
def factor35 : Polynomial := [(1,[5]), ((-589739/1000000),[])]
def factor36 : Polynomial := [(-1,[12]), ((414139/1000000),[])]
def factor37 : Polynomial := [(1,[12]), ((-31/251),[])]
def factor38 : Polynomial := [(1,[7]), ((-21509/62500),[])]
def factor39 : Polynomial := [(-1,[10]), (1,[])]
def factor40 : Polynomial := [(-1,[6]), ((194191/250000),[])]
def factor41 : Polynomial := [(1,[8]), ((-43301/200000),[])]
def factor42 : Polynomial := [(1,[13]), ((-163501/200000),[])]
def factor43 : Polynomial := [(-1,[11]), ((194059/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43], [(5362,[20, 21]), (490,[22, 23]), (4075,[22, 24]), (4929,[25, 26]), (1707,[22, 27]), (3485,[22, 28]), (1777,[29, 21]), (6879,[29, 30]), (10000,[29, 24]), (8657,[29, 27]), (3503,[29, 31]), (6497,[32, 24]), (1074,[33, 34]), (1074,[33, 31]), (4934,[30, 26]), (1702,[35, 36]), (1098,[30, 37]), (8566,[38, 39]), (6354,[40, 28]), (6354,[24, 37]), (8566,[34, 39]), (8061,[41, 28]), (5995,[27, 37]), (2066,[34, 36]), (4577,[39, 42]), (4577,[43, 36]), (4996,[0, 25]), (2837,[0, 21]), (9496,[0, 30]), (8566,[0, 31]), (1777,[1]), (1074,[2]), (4577,[3]), (1074,[4]), (1777,[5]), (2851,[6]), (2764,[7]), (4614,[8]), (6084,[9]), (1,[10]), (4075,[11]), (854,[12]), (4996,[13]), (4075,[14]), (1707,[15]), (5423,[16]), (4080,[17]), (8566,[18]), (8566,[19])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation1.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation1.terms) hs (by decide +kernel) hr
    unfold factor1
    norm_num [CoordinateRelation1.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation2.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation2.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation2.terms) hs (by decide +kernel) hr
    unfold factor2
    norm_num [CoordinateRelation2.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation3.terms (by
      have hSpread := p.quad_spread (i := 7) (j := 2) (k := 3) (l := 6) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 1) (b := 3)
          (c := 8) (d := 9) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 3) (c := 8) (d := 9) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 3) (c := 8) (d := 9) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (3,9,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (3,9,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (1,8,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (1,8,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.2.2
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 9) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [CoordinateRelation3.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation3.terms) hs (by decide +kernel) hr
    unfold factor3
    norm_num [CoordinateRelation3.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation4.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [CoordinateRelation4.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation5.terms (by
      have hcap := p.radial_depth.2
      have hside := (p.square 3).2.2.2
      norm_num [CoordinateRelation5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation6.terms (by
      have h := p.upper_area.2
      norm_num [CoordinateRelation6.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.terms) hs (by decide +kernel) hr
    unfold factor6
    norm_num [CoordinateRelation6.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, false, (151560133849971/251000000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,9)) ≤ (((151560133849971/251000000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (83299/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((83299/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (99463/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (570253/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (1026577/2000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (576321/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (349643/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (595917/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (327769/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (589739/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (414139/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (21509/62500) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (194191/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (43301/200000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (163501/200000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (194059/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact weighted_false p hbox hs hstate64


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨7,(1026577/2000000),true⟩)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8)))
    (hPRS : OrientHolds true (Bracket.eval W (6,8,9))) : False := by
  have hbox := BoundsRmmmppmpppmmpp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCPS hCQS hHPR hHQR hPRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmppl
