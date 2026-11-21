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

/-! The scalar contradiction of the RE/HA route Rmmmppmpppmmpph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmpph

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

def splitBox : Box := [((31/251),(429587/1000000)), ((31/251),(422619/1000000)), ((579659/1000000),(220/251)), ((281869/500000),(220/251)), ((23177/40000),(220/251)), ((570413/1000000),(220/251)), ((115879/250000),(156699/200000)), ((1026577/2000000),(343373/500000)), ((43301/200000),(134121/250000)), ((172101/500000),(344091/500000)), ((415689/500000),1), ((31/251),(218131/500000)), ((31/251),(42093/100000)), ((163501/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,8) true, Bracket.fact (6,8,9) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-495277551361/2000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-35780130909/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-96101461217/400000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-104749616919/2000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-68600892523/2000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2654272418383/50200000000000))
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
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25692738503/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (15504359696659/25100000000000)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨146, false, (182329173/502000000)⟩, ⟨138, false, (77974350929579/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (3109765228937/5020000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742616447/63001000000)⟩, ⟨25, false, (155017050283397/251000000000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1795963191063/5020000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (495277551361/2000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (13279031629/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,6) true (209220669/504008000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((209220669/504008000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (12115295517/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((12115295517/31500500000))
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
    cap_seed hs (4,1,6) true (182329173/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((182329173/502000000))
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
    cap_seed hs (0,5,6) false (9254449242621/20080000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((9254449242621/20080000000000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51742616447/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51742616447/63001000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1795963191063/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1795963191063/5020000000000))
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
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (495277551361/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-495277551361/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (13279031629/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-13279031629/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,7,8,9⟩
def clause : Clause := [[(-1,[247, 289]), (-1,[248, 279]), (1,[249, 278])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (-1,[136, 467]), (1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (1,[17, 367]), (-1,[67, 137])]]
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
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 6 3 1 7 8
def clause : Clause := [[(-1,[137, 468]), (-1,[178, 346]), (1,[378, 146]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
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
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,4,5,9,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,5,7,8,9⟩
def clause : Clause := [[(1,[457, 489]), (-1,[458, 479]), (-1,[459, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 8 0 3 6 7
def clause : Clause := [[(-1,[36, 178]), (1,[367, 18]), (-1,[67, 138]), (-1,[37, 168])]]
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
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 66], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [80, 75, 60], ⟨24, true, (291387/1000000)⟩⟩, ⟨.polynomial 2, [20, 74, 46], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [11, 53, 25], ⟨278, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [86, 74, 85, 79, 22], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [82, 71, 81, 76, 21], ⟨37, true, (190011/1000000)⟩⟩, ⟨.polynomial 6, [88, 66, 86, 69, 27], ⟨123, true, (14793/125000)⟩⟩, ⟨.polynomial 7, [5, 58, 87, 63, 18], ⟨29, true, (52277/500000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (52277/500000)⟩, ⟨123, true, (14793/125000)⟩, ⟨37, true, (190011/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨278, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩, ⟨24, true, (291387/1000000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 58, 66, 59, 18], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [67, 58, 66, 59, 19], ⟨278, true, (230777/1000000)⟩⟩, ⟨.polynomial 10, [3, 56, 72, 57, 15], ⟨234, true, (60797/500000)⟩⟩, ⟨.polynomial 11, [59, 54, 58, 55, 17], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [60, 53, 58, 57, 19], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [2, 48, 73, 59, 20], ⟨248, true, (112341/1000000)⟩⟩, ⟨.polynomial 14, [0, 50, 70, 51, 26], ⟨489, true, (121053/1000000)⟩⟩, ⟨.polynomial 15, [62, 45, 55, 53, 21], ⟨149, true, (2259/20000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨489, true, (121053/1000000)⟩, ⟨248, true, (112341/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (60797/500000)⟩, ⟨278, true, (230777/1000000)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 43, 58, 51, 21], ⟨147, true, (72821/500000)⟩⟩, ⟨.polynomial 17, [91, 69, 86, 76, 21], ⟨26, true, (142877/1000000)⟩⟩, ⟨.polynomial 18, [90, 61, 87, 62, 19], ⟨36, true, (250023/1000000)⟩⟩, ⟨.polynomial 19, [91, 58, 84, 63, 16], ⟨569, true, (102863/1000000)⟩⟩, ⟨.polynomial 20, [8, 49, 63, 54, 24], ⟨367, true, (2509/25000)⟩⟩, ⟨.polynomial 21, [15, 50, 87, 63, 20], ⟨17, true, (4757/50000)⟩⟩, ⟨.polynomial 22, [90, 45, 86, 50, 22], ⟨68, true, (36623/250000)⟩⟩, ⟨.polynomial 23, [15, 49, 90, 72, 36], ⟨129, true, (106917/1000000)⟩⟩]
def state2 : List Endpoint := [⟨129, true, (106917/1000000)⟩, ⟨68, true, (36623/250000)⟩, ⟨17, true, (4757/50000)⟩, ⟨367, true, (2509/25000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨36, true, (250023/1000000)⟩, ⟨26, true, (142877/1000000)⟩, ⟨147, true, (72821/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 46, 88, 74, 32], ⟨79, true, (106917/1000000)⟩⟩, ⟨.polynomial 25, [81, 47, 75, 10, 33], ⟨479, true, (233753/1000000)⟩⟩, ⟨.polynomial 26, [71, 92, 69, 97, 70, 4, 27], ⟨37, true, (2393/10000)⟩⟩, ⟨.polynomial 27, [17, 63, 49, 88, 77, 64, 35], ⟨457, true, (123163/1000000)⟩⟩, ⟨.polynomial 28, [50, 87, 77, 62, 78, 61, 30], ⟨278, true, (64441/250000)⟩⟩, ⟨.polynomial 28, [51, 88, 78, 63, 79, 62, 25], ⟨469, true, (196509/1000000)⟩⟩, ⟨.polynomial 29, [72, 63, 57, 18, 71, 64, 34], ⟨378, true, (124173/1000000)⟩⟩, ⟨.polynomial 30, [108, 60, 75, 9, 103, 73, 28], ⟨157, true, (196903/1000000)⟩⟩]
def state3 : List Endpoint := [⟨157, true, (196903/1000000)⟩, ⟨378, true, (124173/1000000)⟩, ⟨469, true, (196509/1000000)⟩, ⟨278, true, (64441/250000)⟩, ⟨457, true, (123163/1000000)⟩, ⟨37, true, (2393/10000)⟩, ⟨479, true, (233753/1000000)⟩, ⟨79, true, (106917/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [86, 58, 82, 63, 85, 59, 41], ⟨579, true, (12949/125000)⟩⟩, ⟨.polynomial 32, [77, 100, 105, 73, 14, 63, 51], ⟨169, true, (25041/200000)⟩⟩, ⟨.polynomial 33, [29, 58, 83, 100, 26, 59, 47], ⟨267, true, (23921/250000)⟩⟩, ⟨.polynomial 34, [19, 0, 11, 69, 91, 64, 46], ⟨679, true, (97311/1000000)⟩⟩, ⟨.polynomial 35, [84, 65, 74, 15, 81, 70, 43], ⟨567, true, (50441/500000)⟩⟩, ⟨.polynomial 36, [19, 111, 96], ⟨24, true, (328877/1000000)⟩⟩, ⟨.polynomial 37, [56, 11, 109], ⟨357, false, (108839/200000)⟩⟩, ⟨.polynomial 38, [112, 110, 11], ⟨45, true, (309163/1000000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (309163/1000000)⟩, ⟨357, false, (108839/200000)⟩, ⟨24, true, (328877/1000000)⟩, ⟨567, true, (50441/500000)⟩, ⟨679, true, (97311/1000000)⟩, ⟨267, true, (23921/250000)⟩, ⟨169, true, (25041/200000)⟩, ⟨579, true, (12949/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (309163/1000000)⟩, ⟨357, false, (108839/200000)⟩, ⟨24, true, (328877/1000000)⟩, ⟨567, true, (50441/500000)⟩, ⟨679, true, (97311/1000000)⟩, ⟨267, true, (23921/250000)⟩, ⟨169, true, (25041/200000)⟩, ⟨579, true, (12949/125000)⟩, ⟨157, true, (196903/1000000)⟩, ⟨378, true, (124173/1000000)⟩, ⟨469, true, (196509/1000000)⟩, ⟨278, true, (64441/250000)⟩, ⟨479, true, (233753/1000000)⟩, ⟨79, true, (106917/1000000)⟩, ⟨129, true, (106917/1000000)⟩, ⟨68, true, (36623/250000)⟩, ⟨17, true, (4757/50000)⟩, ⟨367, true, (2509/25000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨36, true, (250023/1000000)⟩, ⟨26, true, (142877/1000000)⟩, ⟨147, true, (72821/500000)⟩, ⟨358, true, (2259/20000)⟩, ⟨346, true, (2259/20000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (52277/500000)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (3109765228937/5020000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742616447/63001000000)⟩, ⟨25, false, (155017050283397/251000000000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 31, 32, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 82, 84, 85, 86, 87, 88, 90, 94, 95, 96, 99, 100, 102, 104, 106, 107, 110, 111, 113, 114, 118, 120, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [76, 16, 21], ⟨14, true, (166891/500000)⟩⟩, ⟨.polynomial 40, [78, 16, 53], ⟨48, true, (83123/250000)⟩⟩, ⟨.polynomial 41, [77, 74, 5], ⟨56, true, (143441/500000)⟩⟩, ⟨.polynomial 42, [19, 75, 52], ⟨16, true, (14057/50000)⟩⟩, ⟨.polynomial 43, [76, 17, 8], ⟨69, true, (74307/250000)⟩⟩, ⟨.polynomial 44, [73, 10, 58], ⟨247, true, (70421/250000)⟩⟩, ⟨.polynomial 45, [74, 39, 16], ⟨269, false, (293493/500000)⟩⟩, ⟨.polynomial 46, [72, 71, 14], ⟨259, true, (36199/125000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (36199/125000)⟩, ⟨269, false, (293493/500000)⟩, ⟨247, true, (70421/250000)⟩, ⟨69, true, (74307/250000)⟩, ⟨16, true, (14057/50000)⟩, ⟨56, true, (143441/500000)⟩, ⟨48, true, (83123/250000)⟩, ⟨14, true, (166891/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [19, 72, 39], ⟨789, false, (525731/1000000)⟩⟩, ⟨.polynomial 48, [32, 26, 62], ⟨347, true, (30631/100000)⟩⟩, ⟨.polynomial 49, [69, 67, 28], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 50, [69, 28, 60], ⟨136, true, (7159/25000)⟩⟩, ⟨.polynomial 51, [70, 21, 59], ⟨138, true, (310173/1000000)⟩⟩, ⟨.polynomial 52, [61, 19, 58], ⟨189, true, (62241/200000)⟩⟩, ⟨.polynomial 53, [60, 18, 59], ⟨789, true, (283311/1000000)⟩⟩, ⟨.polynomial 54, [13, 59], ⟨248, true, (65741/500000)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (65741/500000)⟩, ⟨789, true, (283311/1000000)⟩, ⟨189, true, (62241/200000)⟩, ⟨138, true, (310173/1000000)⟩, ⟨136, true, (7159/25000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (30631/100000)⟩, ⟨789, false, (525731/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [12, 55], ⟨15, true, (154481/1000000)⟩⟩, ⟨.polynomial 56, [68, 8], ⟨489, true, (67809/500000)⟩⟩, ⟨.polynomial 57, [1], ⟨13, true, (154481/1000000)⟩⟩, ⟨.polynomial 58, [81], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 59, [80], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [65, 89, 98, 41, 20, 90], ⟨146, true, (154551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [65, 87, 97, 100, 66, 57], ⟨247, false, (13151/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [64, 82, 20, 42, 64], ⟨36, false, (496613/1000000)⟩⟩]
def state7 : List Endpoint := [⟨36, false, (496613/1000000)⟩, ⟨247, false, (13151/25000)⟩, ⟨146, true, (154551/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (154481/1000000)⟩, ⟨489, true, (67809/500000)⟩, ⟨15, true, (154481/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [65, 83, 21, 43, 5, 53], ⟨136, false, (480221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [66, 84, 22, 44, 99, 47], ⟨568, true, (22121/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, false⟩, [65, 29, 98, 101, 100, 41], ⟨78, true, (169601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 1, 42, 24, 100, 77, 13], ⟨169, true, (164419/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 73, 23, 43, 28, 83, 82], ⟨456, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 14, 42, 2, 29, 84, 83], ⟨457, true, (16287/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 51, 54, 24, 100, 91, 17], ⟨378, true, (81397/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 52, 55, 25, 23, 85, 81], ⟨579, true, (62833/500000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (62833/500000)⟩, ⟨378, true, (81397/500000)⟩, ⟨457, true, (16287/100000)⟩, ⟨456, true, (23187/200000)⟩, ⟨169, true, (164419/1000000)⟩, ⟨78, true, (169601/1000000)⟩, ⟨568, true, (22121/200000)⟩, ⟨136, false, (480221/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [9, 85, 37, 100, 24, 86, 0], ⟨569, true, (133531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [66, 45, 97, 27, 102, 47], ⟨127, true, (107997/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [27, 38, 98, 39, 113, 30, 107], ⟨17, true, (15351/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [66, 20, 99, 46, 60, 106], ⟨79, true, (107431/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [67, 21, 100, 47, 20, 69], ⟨247, false, (486233/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [68, 22, 101, 48, 104, 19], ⟨479, true, (29839/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [68, 16, 26, 61, 118, 40, 117], ⟨26, true, (170063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [69, 17, 27, 62, 18, 19], ⟨456, false, (206027/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, false, (206027/1000000)⟩, ⟨26, true, (170063/1000000)⟩, ⟨479, true, (29839/125000)⟩, ⟨247, false, (486233/1000000)⟩, ⟨79, true, (107431/1000000)⟩, ⟨17, true, (15351/125000)⟩, ⟨127, true, (107997/1000000)⟩, ⟨569, true, (133531/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨456, false, (206027/1000000)⟩, ⟨26, true, (170063/1000000)⟩, ⟨479, true, (29839/125000)⟩, ⟨247, false, (486233/1000000)⟩, ⟨79, true, (107431/1000000)⟩, ⟨17, true, (15351/125000)⟩, ⟨127, true, (107997/1000000)⟩, ⟨569, true, (133531/1000000)⟩, ⟨378, true, (81397/500000)⟩, ⟨457, true, (16287/100000)⟩, ⟨456, true, (23187/200000)⟩, ⟨169, true, (164419/1000000)⟩, ⟨78, true, (169601/1000000)⟩, ⟨568, true, (22121/200000)⟩, ⟨136, false, (480221/1000000)⟩, ⟨36, false, (496613/1000000)⟩, ⟨146, true, (154551/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (283311/1000000)⟩, ⟨136, true, (7159/25000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨347, true, (30631/100000)⟩, ⟨247, true, (70421/250000)⟩, ⟨56, true, (143441/500000)⟩, ⟨357, false, (108839/200000)⟩, ⟨567, true, (50441/500000)⟩, ⟨679, true, (97311/1000000)⟩, ⟨267, true, (23921/250000)⟩, ⟨157, true, (196903/1000000)⟩, ⟨278, true, (64441/250000)⟩, ⟨129, true, (106917/1000000)⟩, ⟨367, true, (2509/25000)⟩, ⟨147, true, (72821/500000)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742616447/63001000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 25, 28, 29, 30, 34, 37, 41, 43, 44, 45, 48, 51, 54, 57, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [38, 33, 63, 22, 17, 18], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [26, 27, 33, 65, 66, 61, 58], ⟨468, true, (62393/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 57, 34, 65, 68, 18], ⟨147, true, (164331/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 58, 35, 66, 24, 59, 10], ⟨579, true, (6939/50000)⟩⟩, ⟨.polynomial 0, [79, 36], ⟨35, true, (70021/100000)⟩⟩, ⟨.polynomial 60, [63, 32], ⟨249, true, (697161/1000000)⟩⟩, ⟨.polynomial 61, [34, 58], ⟨289, true, (347767/500000)⟩⟩, ⟨.polynomial 62, [33, 62], ⟨135, true, (175183/250000)⟩⟩]
def state10 : List Endpoint := [⟨135, true, (175183/250000)⟩, ⟨289, true, (347767/500000)⟩, ⟨249, true, (697161/1000000)⟩, ⟨35, true, (70021/100000)⟩, ⟨579, true, (6939/50000)⟩, ⟨147, true, (164331/1000000)⟩, ⟨468, true, (62393/500000)⟩, ⟨457, false, (273533/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 1, [9, 88, 79], ⟨24, true, (356063/1000000)⟩⟩, ⟨.polynomial 63, [88, 87, 18], ⟨45, true, (34887/100000)⟩⟩, ⟨.polynomial 64, [89, 14, 12], ⟨49, true, (439143/1000000)⟩⟩, ⟨.polynomial 65, [16, 86, 66], ⟨16, true, (38601/125000)⟩⟩, ⟨.polynomial 66, [17, 24, 65], ⟨18, true, (385409/1000000)⟩⟩, ⟨.polynomial 67, [82, 81, 9], ⟨259, true, (16239/50000)⟩⟩, ⟨.polynomial 68, [20, 44, 67], ⟨128, true, (458761/1000000)⟩⟩, ⟨.polynomial 69, [79, 77, 22], ⟨359, true, (319531/1000000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (319531/1000000)⟩, ⟨128, true, (458761/1000000)⟩, ⟨259, true, (16239/50000)⟩, ⟨18, true, (385409/1000000)⟩, ⟨16, true, (38601/125000)⟩, ⟨49, true, (439143/1000000)⟩, ⟨45, true, (34887/100000)⟩, ⟨24, true, (356063/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 70, [79, 24, 69], ⟨138, true, (174397/500000)⟩⟩, ⟨.polynomial 71, [75, 15, 69], ⟨478, true, (155393/500000)⟩⟩, ⟨.polynomial 72, [44, 31, 70], ⟨578, true, (304487/1000000)⟩⟩, ⟨.polynomial 73, [73, 30, 70], ⟨189, true, (350419/1000000)⟩⟩, ⟨.polynomial 7, [11, 51, 101, 14, 62], ⟨29, true, (23481/200000)⟩⟩, ⟨.polynomial 12, [88, 4, 86, 13, 59], ⟨358, true, (123499/1000000)⟩⟩, ⟨.polynomial 74, [94, 80, 93, 19, 25], ⟨146, true, (164169/1000000)⟩⟩, ⟨.polynomial 75, [83, 25, 82, 5, 22], ⟨489, true, (93413/500000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (93413/500000)⟩, ⟨146, true, (164169/1000000)⟩, ⟨358, true, (123499/1000000)⟩, ⟨29, true, (23481/200000)⟩, ⟨189, true, (350419/1000000)⟩, ⟨578, true, (304487/1000000)⟩, ⟨478, true, (155393/500000)⟩, ⟨138, true, (174397/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 76, [48, 2, 101, 88, 72], ⟨568, true, (57029/500000)⟩⟩, ⟨.polynomial 77, [91, 80, 88, 2, 39], ⟨147, true, (166193/1000000)⟩⟩, ⟨.polynomial 78, [106, 96, 50, 97, 26], ⟨26, true, (171477/1000000)⟩⟩, ⟨.polynomial 18, [51, 47, 15, 91, 61], ⟨36, true, (53417/200000)⟩⟩, ⟨.polynomial 79, [92, 5, 48, 38, 62], ⟨346, true, (23351/200000)⟩⟩, ⟨.polynomial 80, [108, 98, 107, 52, 28], ⟨27, true, (12739/100000)⟩⟩, ⟨.polynomial 81, [109, 59, 108, 4, 29], ⟨17, true, (123451/1000000)⟩⟩, ⟨.polynomial 82, [110, 12, 109, 13, 30], ⟨78, true, (20919/100000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (20919/100000)⟩, ⟨17, true, (123451/1000000)⟩, ⟨27, true, (12739/100000)⟩, ⟨346, true, (23351/200000)⟩, ⟨36, true, (53417/200000)⟩, ⟨26, true, (171477/1000000)⟩, ⟨147, true, (166193/1000000)⟩, ⟨568, true, (57029/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨78, true, (20919/100000)⟩, ⟨17, true, (123451/1000000)⟩, ⟨27, true, (12739/100000)⟩, ⟨346, true, (23351/200000)⟩, ⟨36, true, (53417/200000)⟩, ⟨26, true, (171477/1000000)⟩, ⟨147, true, (166193/1000000)⟩, ⟨568, true, (57029/500000)⟩, ⟨489, true, (93413/500000)⟩, ⟨358, true, (123499/1000000)⟩, ⟨29, true, (23481/200000)⟩, ⟨189, true, (350419/1000000)⟩, ⟨478, true, (155393/500000)⟩, ⟨138, true, (174397/500000)⟩, ⟨359, true, (319531/1000000)⟩, ⟨128, true, (458761/1000000)⟩, ⟨259, true, (16239/50000)⟩, ⟨18, true, (385409/1000000)⟩, ⟨49, true, (439143/1000000)⟩, ⟨45, true, (34887/100000)⟩, ⟨135, true, (175183/250000)⟩, ⟨289, true, (347767/500000)⟩, ⟨249, true, (697161/1000000)⟩, ⟨35, true, (70021/100000)⟩, ⟨579, true, (6939/50000)⟩, ⟨468, true, (62393/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨479, true, (29839/125000)⟩, ⟨247, false, (486233/1000000)⟩, ⟨36, false, (496613/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨789, true, (283311/1000000)⟩, ⟨136, true, (7159/25000)⟩, ⟨247, true, (70421/250000)⟩, ⟨56, true, (143441/500000)⟩, ⟨357, false, (108839/200000)⟩, ⟨278, true, (64441/250000)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742616447/63001000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 30, 31, 34, 35, 47, 50, 51, 52, 55, 56, 57, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 83, [79, 24, 78, 27, 26], ⟨79, true, (25669/200000)⟩⟩, ⟨.polynomial 23, [11, 12, 77, 22, 47], ⟨129, true, (120737/1000000)⟩⟩, ⟨.polynomial 84, [57, 20, 33, 82, 56, 81, 52], ⟨679, true, (20143/200000)⟩⟩, ⟨.polynomial 26, [23, 78, 35, 81, 69, 4, 40], ⟨37, true, (311/1250)⟩⟩, ⟨.polynomial 85, [21, 74, 15, 6, 80, 40, 50], ⟨127, true, (119173/1000000)⟩⟩, ⟨.polynomial 86, [63, 74, 65, 25, 11, 71, 40], ⟨146, true, (169259/1000000)⟩⟩, ⟨.polynomial 28, [37, 78, 27, 66, 76, 31, 44], ⟨278, true, (16679/62500)⟩⟩, ⟨.polynomial 30, [30, 65, 73, 8, 41, 72, 36], ⟨157, true, (207969/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (207969/1000000)⟩, ⟨278, true, (16679/62500)⟩, ⟨146, true, (169259/1000000)⟩, ⟨127, true, (119173/1000000)⟩, ⟨37, true, (311/1250)⟩, ⟨679, true, (20143/200000)⟩, ⟨129, true, (120737/1000000)⟩, ⟨79, true, (25669/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 87, [12, 64, 83, 21, 4, 65, 55], ⟨367, true, (53397/500000)⟩⟩, ⟨.polynomial 88, [81, 65, 69, 24, 42, 66, 48], ⟨267, true, (102937/1000000)⟩⟩, ⟨.polynomial 35, [79, 68, 73, 1, 30, 70, 51], ⟨567, true, (102503/1000000)⟩⟩, ⟨.polynomial 89, [30, 66, 89, 36, 90, 18, 37], ⟨68, true, (9991/50000)⟩⟩, ⟨.polynomial 36, [17, 92, 84], ⟨24, true, (357477/1000000)⟩⟩, ⟨.polynomial 37, [64, 9, 91], ⟨357, false, (106939/200000)⟩⟩, ⟨.polynomial 40, [94, 2, 39], ⟨48, true, (208803/500000)⟩⟩, ⟨.polynomial 41, [93, 90, 4], ⟨56, true, (288503/1000000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (288503/1000000)⟩, ⟨48, true, (208803/500000)⟩, ⟨357, false, (106939/200000)⟩, ⟨24, true, (357477/1000000)⟩, ⟨68, true, (9991/50000)⟩, ⟨567, true, (102503/1000000)⟩, ⟨267, true, (102937/1000000)⟩, ⟨367, true, (53397/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [17, 91, 74], ⟨16, true, (309451/1000000)⟩⟩, ⟨.polynomial 90, [18, 17, 73], ⟨18, true, (425641/1000000)⟩⟩, ⟨.polynomial 43, [93, 17, 15], ⟨69, true, (16103/50000)⟩⟩, ⟨.polynomial 44, [91, 9, 79], ⟨247, true, (288937/1000000)⟩⟩, ⟨.polynomial 91, [15, 13, 76], ⟨128, true, (479037/1000000)⟩⟩, ⟨.polynomial 92, [87, 12, 10], ⟨357, true, (302297/1000000)⟩⟩, ⟨.polynomial 50, [87, 13, 80], ⟨136, true, (146397/500000)⟩⟩, ⟨.polynomial 53, [78, 20, 77], ⟨789, true, (57343/200000)⟩⟩]
def state16 : List Endpoint := [⟨789, true, (57343/200000)⟩, ⟨136, true, (146397/500000)⟩, ⟨357, true, (302297/1000000)⟩, ⟨128, true, (479037/1000000)⟩, ⟨247, true, (288937/1000000)⟩, ⟨69, true, (16103/50000)⟩, ⟨18, true, (425641/1000000)⟩, ⟨16, true, (309451/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [9, 77], ⟨248, true, (8257/50000)⟩⟩, ⟨.polynomial 55, [8, 74], ⟨15, true, (85019/500000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (85019/500000)⟩⟩, ⟨.polynomial 59, [47], ⟨345, false, (74817/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [79, 94, 12, 32, 79], ⟨36, false, (30937/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [80, 95, 13, 33, 2, 69], ⟨136, false, (9539/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [81, 96, 14, 34, 107, 39], ⟨568, true, (57143/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [79, 0, 19, 15, 107, 90, 42], ⟨169, true, (17773/100000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (17773/100000)⟩, ⟨568, true, (57143/500000)⟩, ⟨136, false, (9539/20000)⟩, ⟨36, false, (30937/62500)⟩, ⟨345, false, (74817/250000)⟩, ⟨13, true, (85019/500000)⟩, ⟨15, true, (85019/500000)⟩, ⟨248, true, (8257/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 86, 13, 20, 51, 94, 93], ⟨456, true, (30037/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [79, 9, 32, 33, 52, 95, 94], ⟨457, true, (176699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 40, 29, 14, 107, 101, 47], ⟨378, true, (88661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [63, 95, 25, 107, 51, 96, 59], ⟨569, true, (146087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [78, 12, 106, 29, 117, 18, 112], ⟨17, true, (64147/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [79, 13, 107, 30, 12, 81], ⟨247, false, (479257/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [80, 14, 108, 31, 60, 46], ⟨479, true, (1983/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [80, 33, 16, 42, 121, 26, 120], ⟨26, true, (45337/250000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (45337/250000)⟩, ⟨479, true, (1983/8000)⟩, ⟨247, false, (479257/1000000)⟩, ⟨17, true, (64147/500000)⟩, ⟨569, true, (146087/1000000)⟩, ⟨378, true, (88661/500000)⟩, ⟨457, true, (176699/1000000)⟩, ⟨456, true, (30037/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨26, true, (45337/250000)⟩, ⟨479, true, (1983/8000)⟩, ⟨247, false, (479257/1000000)⟩, ⟨17, true, (64147/500000)⟩, ⟨569, true, (146087/1000000)⟩, ⟨378, true, (88661/500000)⟩, ⟨457, true, (176699/1000000)⟩, ⟨456, true, (30037/250000)⟩, ⟨169, true, (17773/100000)⟩, ⟨568, true, (57143/500000)⟩, ⟨136, false, (9539/20000)⟩, ⟨36, false, (30937/62500)⟩, ⟨345, false, (74817/250000)⟩, ⟨789, true, (57343/200000)⟩, ⟨136, true, (146397/500000)⟩, ⟨357, true, (302297/1000000)⟩, ⟨128, true, (479037/1000000)⟩, ⟨247, true, (288937/1000000)⟩, ⟨56, true, (288503/1000000)⟩, ⟨357, false, (106939/200000)⟩, ⟨567, true, (102503/1000000)⟩, ⟨267, true, (102937/1000000)⟩, ⟨367, true, (53397/500000)⟩, ⟨157, true, (207969/1000000)⟩, ⟨278, true, (16679/62500)⟩, ⟨146, true, (169259/1000000)⟩, ⟨679, true, (20143/200000)⟩, ⟨129, true, (120737/1000000)⟩, ⟨79, true, (25669/200000)⟩, ⟨78, true, (20919/100000)⟩, ⟨478, true, (155393/500000)⟩, ⟨359, true, (319531/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51742616447/63001000000)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 24, 26, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 52, 54, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [36, 23, 61, 15, 12, 32], ⟨457, false, (54387/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [20, 21, 23, 63, 64, 59, 31], ⟨468, true, (130879/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 56, 24, 63, 66, 27], ⟨147, true, (84163/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 57, 25, 64, 34, 58, 7], ⟨579, true, (73761/500000)⟩⟩, ⟨.polynomial 0, [75, 26], ⟨35, true, (176661/250000)⟩⟩, ⟨.polynomial 60, [61, 31], ⟨249, true, (140113/200000)⟩⟩, ⟨.polynomial 61, [27, 57], ⟨289, true, (702787/1000000)⟩⟩, ⟨.polynomial 62, [27, 61], ⟨135, true, (702353/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, true, (702353/1000000)⟩, ⟨289, true, (702787/1000000)⟩, ⟨249, true, (140113/200000)⟩, ⟨35, true, (176661/250000)⟩, ⟨579, true, (73761/500000)⟩, ⟨147, true, (84163/500000)⟩, ⟨468, true, (130879/1000000)⟩, ⟨457, false, (54387/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [8, 84, 76], ⟨24, true, (91837/250000)⟩⟩, ⟨.polynomial 63, [84, 83, 15], ⟨45, true, (362699/1000000)⟩⟩, ⟨.polynomial 93, [85, 13, 7], ⟨14, true, (19481/50000)⟩⟩, ⟨.polynomial 64, [86, 39, 12], ⟨49, true, (23461/50000)⟩⟩, ⟨.polynomial 65, [15, 83, 66], ⟨16, true, (157147/500000)⟩⟩, ⟨.polynomial 66, [16, 42, 65], ⟨18, true, (107621/250000)⟩⟩, ⟨.polynomial 67, [81, 80, 10], ⟨259, true, (166761/500000)⟩⟩, ⟨.polynomial 69, [77, 75, 19], ⟨359, true, (332087/1000000)⟩⟩]
def state20 : List Endpoint := [⟨359, true, (332087/1000000)⟩, ⟨259, true, (166761/500000)⟩, ⟨18, true, (107621/250000)⟩, ⟨16, true, (157147/500000)⟩, ⟨49, true, (23461/50000)⟩, ⟨14, true, (19481/50000)⟩, ⟨45, true, (362699/1000000)⟩, ⟨24, true, (91837/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [77, 21, 68], ⟨138, true, (181661/500000)⟩⟩, ⟨.polynomial 94, [42, 15, 70], ⟨148, true, (196569/500000)⟩⟩, ⟨.polynomial 71, [74, 16, 69], ⟨478, true, (316879/1000000)⟩⟩, ⟨.polynomial 72, [39, 28, 70], ⟨578, true, (309789/1000000)⟩⟩, ⟨.polynomial 73, [73, 28, 70], ⟨189, true, (36373/100000)⟩⟩, ⟨.polynomial 7, [12, 48, 98, 15, 62], ⟨29, true, (24987/200000)⟩⟩, ⟨.polynomial 12, [87, 5, 85, 14, 59], ⟨358, true, (62859/500000)⟩⟩, ⟨.polynomial 75, [81, 24, 80, 4, 22], ⟨489, true, (96571/500000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (96571/500000)⟩, ⟨358, true, (62859/500000)⟩, ⟨29, true, (24987/200000)⟩, ⟨189, true, (36373/100000)⟩, ⟨578, true, (309789/1000000)⟩, ⟨478, true, (316879/1000000)⟩, ⟨148, true, (196569/500000)⟩, ⟨138, true, (181661/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 95, [19, 82, 14, 1, 68], ⟨345, true, (127001/1000000)⟩⟩, ⟨.polynomial 18, [43, 39, 12, 87, 58], ⟨36, true, (273903/1000000)⟩⟩, ⟨.polynomial 80, [101, 93, 100, 43, 25], ⟨27, true, (130619/1000000)⟩⟩, ⟨.polynomial 81, [102, 50, 101, 24, 26], ⟨17, true, (12869/100000)⟩⟩, ⟨.polynomial 82, [103, 8, 102, 9, 27], ⟨78, true, (53579/250000)⟩⟩, ⟨.polynomial 83, [104, 25, 103, 30, 28], ⟨79, true, (135223/1000000)⟩⟩, ⟨.polynomial 96, [22, 106, 44, 20, 92, 19, 78], ⟨156, true, (31619/125000)⟩⟩, ⟨.polynomial 84, [82, 19, 44, 107, 81, 106, 77], ⟨679, true, (2097/20000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (2097/20000)⟩, ⟨156, true, (31619/125000)⟩, ⟨79, true, (135223/1000000)⟩, ⟨78, true, (53579/250000)⟩, ⟨17, true, (12869/100000)⟩, ⟨27, true, (130619/1000000)⟩, ⟨36, true, (273903/1000000)⟩, ⟨345, true, (127001/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [24, 103, 46, 106, 94, 4, 65], ⟨37, true, (125889/500000)⟩⟩, ⟨.polynomial 85, [19, 99, 12, 6, 105, 57, 75], ⟨127, true, (32049/250000)⟩⟩, ⟨.polynomial 86, [88, 9, 90, 26, 31, 96, 53], ⟨146, true, (173527/1000000)⟩⟩, ⟨.polynomial 28, [48, 103, 28, 91, 101, 33, 69], ⟨278, true, (135457/500000)⟩⟩, ⟨.polynomial 97, [18, 98, 19, 43, 99, 5, 73], ⟨568, true, (29589/250000)⟩⟩, ⟨.polynomial 30, [32, 91, 99, 9, 55, 98, 48], ⟨157, true, (52787/250000)⟩⟩, ⟨.polynomial 87, [12, 90, 109, 21, 5, 91, 81], ⟨367, true, (54899/500000)⟩⟩, ⟨.polynomial 88, [107, 91, 95, 55, 56, 92, 74], ⟨267, true, (106337/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (106337/1000000)⟩, ⟨367, true, (54899/500000)⟩, ⟨157, true, (52787/250000)⟩, ⟨568, true, (29589/250000)⟩, ⟨278, true, (135457/500000)⟩, ⟨146, true, (173527/1000000)⟩, ⟨127, true, (32049/250000)⟩, ⟨37, true, (125889/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨267, true, (106337/1000000)⟩, ⟨367, true, (54899/500000)⟩, ⟨157, true, (52787/250000)⟩, ⟨568, true, (29589/250000)⟩, ⟨278, true, (135457/500000)⟩, ⟨146, true, (173527/1000000)⟩, ⟨127, true, (32049/250000)⟩, ⟨37, true, (125889/500000)⟩, ⟨679, true, (2097/20000)⟩, ⟨156, true, (31619/125000)⟩, ⟨79, true, (135223/1000000)⟩, ⟨78, true, (53579/250000)⟩, ⟨17, true, (12869/100000)⟩, ⟨36, true, (273903/1000000)⟩, ⟨345, true, (127001/1000000)⟩, ⟨489, true, (96571/500000)⟩, ⟨29, true, (24987/200000)⟩, ⟨189, true, (36373/100000)⟩, ⟨478, true, (316879/1000000)⟩, ⟨138, true, (181661/500000)⟩, ⟨359, true, (332087/1000000)⟩, ⟨259, true, (166761/500000)⟩, ⟨45, true, (362699/1000000)⟩, ⟨135, true, (702353/1000000)⟩, ⟨249, true, (140113/200000)⟩, ⟨579, true, (73761/500000)⟩, ⟨147, true, (84163/500000)⟩, ⟨468, true, (130879/1000000)⟩, ⟨457, false, (54387/200000)⟩, ⟨247, false, (479257/1000000)⟩, ⟨345, false, (74817/250000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 23, 24, 25, 30, 32, 34, 36, 37, 38, 39, 42, 52, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [14, 51, 56, 1, 23, 53, 35], ⟨567, true, (103469/1000000)⟩⟩, ⟨.polynomial 89, [23, 49, 71, 28, 72, 4, 29], ⟨68, true, (209277/1000000)⟩⟩, ⟨.polynomial 98, [47, 24, 32], ⟨34, false, (101633/125000)⟩⟩, ⟨.polynomial 37, [48, 10, 73], ⟨357, false, (531717/1000000)⟩⟩, ⟨.polynomial 40, [76, 2, 31], ⟨48, true, (108289/250000)⟩⟩, ⟨.polynomial 41, [75, 72, 4], ⟨56, true, (289469/1000000)⟩⟩, ⟨.polynomial 42, [18, 73, 57], ⟨16, true, (31469/100000)⟩⟩, ⟨.polynomial 43, [74, 17, 15], ⟨69, true, (333073/1000000)⟩⟩]
def state24 : List Endpoint := [⟨69, true, (333073/1000000)⟩, ⟨16, true, (31469/100000)⟩, ⟨56, true, (289469/1000000)⟩, ⟨48, true, (108289/250000)⟩, ⟨357, false, (531717/1000000)⟩, ⟨34, false, (101633/125000)⟩, ⟨68, true, (209277/1000000)⟩, ⟨567, true, (103469/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [72, 8, 61], ⟨247, true, (292337/1000000)⟩⟩, ⟨.polynomial 91, [15, 13, 58], ⟨128, true, (49211/100000)⟩⟩, ⟨.polynomial 92, [69, 11, 9], ⟨357, true, (306267/1000000)⟩⟩, ⟨.polynomial 50, [69, 12, 62], ⟨136, true, (147899/500000)⟩⟩, ⟨.polynomial 99, [21, 15, 62], ⟨158, true, (116077/250000)⟩⟩, ⟨.polynomial 100, [12, 16, 61], ⟨578, true, (12593/40000)⟩⟩, ⟨.polynomial 53, [62, 22, 61], ⟨789, true, (5817/20000)⟩⟩, ⟨.polynomial 54, [10, 61], ⟨248, true, (171289/1000000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (171289/1000000)⟩, ⟨789, true, (5817/20000)⟩, ⟨578, true, (12593/40000)⟩, ⟨158, true, (116077/250000)⟩, ⟨136, true, (147899/500000)⟩, ⟨357, true, (306267/1000000)⟩, ⟨128, true, (49211/100000)⟩, ⟨247, true, (292337/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 55, [9, 59], ⟨15, true, (43229/250000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (43229/250000)⟩⟩, ⟨.polynomial 59, [32], ⟨135, false, (872999/1000000)⟩⟩, ⟨.polynomial 59, [42], ⟨345, false, (297647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 79, 14, 33, 65], ⟨36, false, (247013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 80, 15, 34, 3, 2], ⟨136, false, (118427/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 25, 20, 16, 90, 74, 39], ⟨169, true, (18241/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [63, 70, 15, 21, 39, 59], ⟨269, false, (560961/1000000)⟩⟩]
def state26 : List Endpoint := [⟨269, false, (560961/1000000)⟩, ⟨169, true, (18241/100000)⟩, ⟨136, false, (118427/250000)⟩, ⟨36, false, (247013/500000)⟩, ⟨345, false, (297647/1000000)⟩, ⟨135, false, (872999/1000000)⟩, ⟨13, true, (43229/250000)⟩, ⟨15, true, (43229/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 71, 16, 22, 46, 79, 78], ⟨456, true, (7601/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 10, 35, 36, 47, 80, 79], ⟨457, true, (36499/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 52, 32, 17, 91, 86, 45], ⟨378, true, (4579/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [56, 80, 27, 91, 48, 81, 52], ⟨569, true, (150253/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 36, 90, 28, 101, 21, 96], ⟨17, true, (129753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [65, 14, 91, 33, 13, 67], ⟨247, false, (47447/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [66, 15, 92, 34, 54, 45], ⟨479, true, (63241/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 40, 19, 90, 11, 62], ⟨456, false, (99949/500000)⟩⟩]
def state27 : List Endpoint := [⟨456, false, (99949/500000)⟩, ⟨479, true, (63241/250000)⟩, ⟨247, false, (47447/100000)⟩, ⟨17, true, (129753/1000000)⟩, ⟨569, true, (150253/1000000)⟩, ⟨378, true, (4579/25000)⟩, ⟨457, true, (36499/200000)⟩, ⟨456, true, (7601/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 34, 90, 21, 12, 63], ⟨457, false, (135691/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [29, 32, 34, 92, 93, 88, 51], ⟨468, true, (132157/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 85, 35, 92, 95, 39], ⟨147, true, (34063/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 86, 36, 93, 55, 87, 7], ⟨579, true, (75589/500000)⟩⟩, ⟨.polynomial 0, [103, 37], ⟨35, true, (44353/62500)⟩⟩, ⟨.polynomial 60, [90, 45], ⟨249, true, (7047/10000)⟩⟩, ⟨.polynomial 61, [38, 86], ⟨289, true, (706187/1000000)⟩⟩, ⟨.polynomial 62, [38, 90], ⟨135, true, (703319/1000000)⟩⟩]
def state28 : List Endpoint := [⟨135, true, (703319/1000000)⟩, ⟨289, true, (706187/1000000)⟩, ⟨249, true, (7047/10000)⟩, ⟨35, true, (44353/62500)⟩, ⟨579, true, (75589/500000)⟩, ⟨147, true, (34063/200000)⟩, ⟨468, true, (132157/1000000)⟩, ⟨457, false, (135691/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨135, true, (703319/1000000)⟩, ⟨289, true, (706187/1000000)⟩, ⟨249, true, (7047/10000)⟩, ⟨35, true, (44353/62500)⟩, ⟨579, true, (75589/500000)⟩, ⟨147, true, (34063/200000)⟩, ⟨468, true, (132157/1000000)⟩, ⟨457, false, (135691/500000)⟩, ⟨456, false, (99949/500000)⟩, ⟨479, true, (63241/250000)⟩, ⟨247, false, (47447/100000)⟩, ⟨17, true, (129753/1000000)⟩, ⟨569, true, (150253/1000000)⟩, ⟨378, true, (4579/25000)⟩, ⟨457, true, (36499/200000)⟩, ⟨456, true, (7601/62500)⟩, ⟨169, true, (18241/100000)⟩, ⟨36, false, (247013/500000)⟩, ⟨345, false, (297647/1000000)⟩, ⟨789, true, (5817/20000)⟩, ⟨578, true, (12593/40000)⟩, ⟨158, true, (116077/250000)⟩, ⟨136, true, (147899/500000)⟩, ⟨128, true, (49211/100000)⟩, ⟨247, true, (292337/1000000)⟩, ⟨56, true, (289469/1000000)⟩, ⟨357, false, (531717/1000000)⟩, ⟨34, false, (101633/125000)⟩, ⟨157, true, (52787/250000)⟩, ⟨278, true, (135457/500000)⟩, ⟨146, true, (173527/1000000)⟩, ⟨79, true, (135223/1000000)⟩, ⟨78, true, (53579/250000)⟩, ⟨345, true, (127001/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 25, 26, 27, 28, 30, 31, 34, 36, 37, 42, 44, 45, 50, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 63, [73, 72, 14], ⟨45, true, (73699/200000)⟩⟩, ⟨.polynomial 93, [74, 12, 6], ⟨14, true, (98267/250000)⟩⟩, ⟨.polynomial 64, [75, 33, 11], ⟨49, true, (481187/1000000)⟩⟩, ⟨.polynomial 65, [14, 72, 57], ⟨16, true, (315753/1000000)⟩⟩, ⟨.polynomial 66, [15, 36, 56], ⟨18, true, (437069/1000000)⟩⟩, ⟨.polynomial 67, [70, 69, 9], ⟨259, true, (168589/500000)⟩⟩, ⟨.polynomial 69, [67, 65, 18], ⟨359, true, (336253/1000000)⟩⟩, ⟨.polynomial 70, [67, 20, 59], ⟨138, true, (9229/25000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (9229/25000)⟩, ⟨359, true, (336253/1000000)⟩, ⟨259, true, (168589/500000)⟩, ⟨18, true, (437069/1000000)⟩, ⟨16, true, (315753/1000000)⟩, ⟨49, true, (481187/1000000)⟩, ⟨14, true, (98267/250000)⟩, ⟨45, true, (73699/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 94, [38, 14, 61], ⟨148, true, (99671/250000)⟩⟩, ⟨.polynomial 71, [65, 15, 60], ⟨478, true, (318157/1000000)⟩⟩, ⟨.polynomial 73, [63, 26, 60], ⟨189, true, (36841/100000)⟩⟩, ⟨.polynomial 12, [44, 3, 73, 11, 49], ⟨358, true, (25623/200000)⟩⟩, ⟨.polynomial 75, [70, 21, 69, 2, 19], ⟨489, true, (195717/1000000)⟩⟩, ⟨.polynomial 95, [16, 71, 12, 1, 58], ⟨345, true, (64579/500000)⟩⟩, ⟨.polynomial 18, [39, 36, 10, 75, 49], ⟨36, true, (138503/500000)⟩⟩, ⟨.polynomial 80, [88, 80, 87, 39, 22], ⟨27, true, (132051/1000000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (132051/1000000)⟩, ⟨36, true, (138503/500000)⟩, ⟨345, true, (64579/500000)⟩, ⟨489, true, (195717/1000000)⟩, ⟨358, true, (25623/200000)⟩, ⟨189, true, (36841/100000)⟩, ⟨478, true, (318157/1000000)⟩, ⟨148, true, (99671/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 81, [89, 44, 88, 21, 23], ⟨17, true, (130723/1000000)⟩⟩, ⟨.polynomial 82, [90, 37, 89, 7, 24], ⟨78, true, (54229/250000)⟩⟩, ⟨.polynomial 83, [91, 22, 90, 27, 25], ⟨79, true, (27699/200000)⟩⟩, ⟨.polynomial 96, [19, 93, 41, 18, 80, 17, 46], ⟨156, true, (259467/1000000)⟩⟩, ⟨.polynomial 84, [71, 17, 39, 94, 70, 93, 67], ⟨679, true, (53419/500000)⟩⟩, ⟨.polynomial 26, [21, 90, 43, 93, 82, 4, 56], ⟨37, true, (253123/1000000)⟩⟩, ⟨.polynomial 85, [17, 86, 11, 6, 92, 51, 65], ⟨127, true, (2041/15625)⟩⟩, ⟨.polynomial 86, [77, 9, 79, 23, 28, 84, 49], ⟨146, true, (175393/1000000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (175393/1000000)⟩, ⟨127, true, (2041/15625)⟩, ⟨37, true, (253123/1000000)⟩, ⟨679, true, (53419/500000)⟩, ⟨156, true, (259467/1000000)⟩, ⟨79, true, (27699/200000)⟩, ⟨78, true, (54229/250000)⟩, ⟨17, true, (130723/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [43, 90, 25, 80, 88, 30, 60], ⟨278, true, (54609/200000)⟩⟩, ⟨.polynomial 97, [16, 86, 17, 40, 87, 5, 63], ⟨568, true, (60527/500000)⟩⟩, ⟨.polynomial 30, [29, 80, 87, 9, 51, 86, 43], ⟨157, true, (212691/1000000)⟩⟩, ⟨.polynomial 87, [12, 79, 96, 19, 5, 80, 71], ⟨367, true, (111069/1000000)⟩⟩, ⟨.polynomial 101, [53, 80, 97, 49, 100, 81, 72], ⟨567, true, (104583/1000000)⟩⟩, ⟨.polynomial 88, [95, 81, 85, 52, 53, 82, 66], ⟨267, true, (108371/1000000)⟩⟩, ⟨.polynomial 89, [29, 81, 102, 36, 103, 4, 37], ⟨68, true, (53263/250000)⟩⟩, ⟨.polynomial 98, [79, 30, 49], ⟨34, false, (805647/1000000)⟩⟩]
def state32 : List Endpoint := [⟨34, false, (805647/1000000)⟩, ⟨68, true, (53263/250000)⟩, ⟨267, true, (108371/1000000)⟩, ⟨567, true, (104583/1000000)⟩, ⟨367, true, (111069/1000000)⟩, ⟨157, true, (212691/1000000)⟩, ⟨568, true, (60527/500000)⟩, ⟨278, true, (54609/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨34, false, (805647/1000000)⟩, ⟨68, true, (53263/250000)⟩, ⟨267, true, (108371/1000000)⟩, ⟨567, true, (104583/1000000)⟩, ⟨367, true, (111069/1000000)⟩, ⟨157, true, (212691/1000000)⟩, ⟨568, true, (60527/500000)⟩, ⟨278, true, (54609/200000)⟩, ⟨146, true, (175393/1000000)⟩, ⟨127, true, (2041/15625)⟩, ⟨37, true, (253123/1000000)⟩, ⟨679, true, (53419/500000)⟩, ⟨156, true, (259467/1000000)⟩, ⟨79, true, (27699/200000)⟩, ⟨78, true, (54229/250000)⟩, ⟨17, true, (130723/1000000)⟩, ⟨36, true, (138503/500000)⟩, ⟨345, true, (64579/500000)⟩, ⟨489, true, (195717/1000000)⟩, ⟨189, true, (36841/100000)⟩, ⟨478, true, (318157/1000000)⟩, ⟨138, true, (9229/25000)⟩, ⟨359, true, (336253/1000000)⟩, ⟨259, true, (168589/500000)⟩, ⟨45, true, (73699/200000)⟩, ⟨135, true, (703319/1000000)⟩, ⟨249, true, (7047/10000)⟩, ⟨579, true, (75589/500000)⟩, ⟨147, true, (34063/200000)⟩, ⟨468, true, (132157/1000000)⟩, ⟨456, false, (99949/500000)⟩, ⟨247, false, (47447/100000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 31, 32, 34, 36, 37, 38, 40, 42, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [46, 10, 70], ⟨357, false, (132593/250000)⟩⟩, ⟨.polynomial 102, [73, 45, 31], ⟨45, false, (567777/1000000)⟩⟩, ⟨.polynomial 39, [73, 17, 30], ⟨14, true, (197019/500000)⟩⟩, ⟨.polynomial 40, [75, 4, 32], ⟨48, true, (438209/1000000)⟩⟩, ⟨.polynomial 41, [74, 71, 7], ⟨56, true, (290583/1000000)⟩⟩, ⟨.polynomial 42, [20, 72, 57], ⟨16, true, (316723/1000000)⟩⟩, ⟨.polynomial 90, [21, 20, 56], ⟨18, true, (440639/1000000)⟩⟩, ⟨.polynomial 43, [74, 20, 18], ⟨69, true, (338333/1000000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (338333/1000000)⟩, ⟨18, true, (440639/1000000)⟩, ⟨16, true, (316723/1000000)⟩, ⟨56, true, (290583/1000000)⟩, ⟨48, true, (438209/1000000)⟩, ⟨14, true, (197019/500000)⟩, ⟨45, false, (567777/1000000)⟩, ⟨357, false, (132593/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [72, 10, 62], ⟨247, true, (294371/1000000)⟩⟩, ⟨.polynomial 91, [18, 16, 59], ⟨128, true, (496669/1000000)⟩⟩, ⟨.polynomial 92, [69, 14, 13], ⟨357, true, (77163/250000)⟩⟩, ⟨.polynomial 50, [69, 15, 63], ⟨136, true, (297069/1000000)⟩⟩, ⟨.polynomial 99, [24, 18, 63], ⟨158, true, (473521/1000000)⟩⟩, ⟨.polynomial 100, [16, 19, 62], ⟨578, true, (318637/1000000)⟩⟩, ⟨.polynomial 53, [63, 25, 62], ⟨789, true, (146419/500000)⟩⟩, ⟨.polynomial 54, [11, 62], ⟨248, true, (21661/125000)⟩⟩]
def state34 : List Endpoint := [⟨248, true, (21661/125000)⟩, ⟨789, true, (146419/500000)⟩, ⟨578, true, (318637/1000000)⟩, ⟨158, true, (473521/1000000)⟩, ⟨136, true, (297069/1000000)⟩, ⟨357, true, (77163/250000)⟩, ⟨128, true, (496669/1000000)⟩, ⟨247, true, (294371/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 103, [13, 14], ⟨15, true, (87671/500000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (87671/500000)⟩⟩, ⟨.polynomial 59, [35], ⟨135, false, (435421/500000)⟩⟩, ⟨.polynomial 59, [44], ⟨345, false, (296681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [66, 79, 15, 36, 66], ⟨36, false, (30807/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [67, 80, 16, 37, 3, 2], ⟨136, false, (58891/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 28, 23, 17, 90, 75, 41], ⟨169, true, (92153/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 71, 15, 24, 47, 79, 78], ⟨456, true, (122231/1000000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (122231/1000000)⟩, ⟨169, true, (92153/500000)⟩, ⟨136, false, (58891/125000)⟩, ⟨36, false, (30807/62500)⟩, ⟨345, false, (296681/1000000)⟩, ⟨135, false, (435421/500000)⟩, ⟨13, true, (87671/500000)⟩, ⟨15, true, (87671/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 9, 37, 38, 48, 80, 79], ⟨457, true, (185043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 53, 34, 16, 90, 85, 46], ⟨378, true, (46437/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [57, 80, 28, 90, 49, 81, 53], ⟨569, true, (19033/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [64, 12, 89, 34, 11, 66], ⟨247, false, (47227/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [65, 13, 90, 35, 54, 46], ⟨479, true, (256207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 41, 17, 88, 9, 61], ⟨456, false, (198839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [11, 35, 88, 19, 10, 62], ⟨457, false, (135523/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 34, 35, 90, 91, 87, 51], ⟨468, true, (414/3125)⟩⟩]
def state36 : List Endpoint := [⟨468, true, (414/3125)⟩, ⟨457, false, (135523/500000)⟩, ⟨456, false, (198839/1000000)⟩, ⟨479, true, (256207/1000000)⟩, ⟨247, false, (47227/100000)⟩, ⟨569, true, (19033/125000)⟩, ⟨378, true, (46437/250000)⟩, ⟨457, true, (185043/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 84, 36, 90, 93, 40], ⟨147, true, (5363/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 85, 37, 91, 55, 86, 6], ⟨579, true, (38179/250000)⟩⟩, ⟨.polynomial 0, [101, 38], ⟨35, true, (710919/1000000)⟩⟩, ⟨.polynomial 60, [89, 46], ⟨249, true, (11042/15625)⟩⟩, ⟨.polynomial 61, [38, 85], ⟨289, true, (708221/1000000)⟩⟩, ⟨.polynomial 62, [40, 89], ⟨135, true, (704433/1000000)⟩⟩, ⟨.polynomial 63, [109, 108, 13], ⟨45, true, (371043/1000000)⟩⟩, ⟨.polynomial 93, [110, 54, 6], ⟨14, true, (395339/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (395339/1000000)⟩, ⟨45, true, (371043/1000000)⟩, ⟨135, true, (704433/1000000)⟩, ⟨289, true, (708221/1000000)⟩, ⟨249, true, (11042/15625)⟩, ⟨35, true, (710919/1000000)⟩, ⟨579, true, (38179/250000)⟩, ⟨147, true, (5363/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨14, true, (395339/1000000)⟩, ⟨45, true, (371043/1000000)⟩, ⟨135, true, (704433/1000000)⟩, ⟨289, true, (708221/1000000)⟩, ⟨249, true, (11042/15625)⟩, ⟨35, true, (710919/1000000)⟩, ⟨579, true, (38179/250000)⟩, ⟨147, true, (5363/31250)⟩, ⟨468, true, (414/3125)⟩, ⟨457, false, (135523/500000)⟩, ⟨456, false, (198839/1000000)⟩, ⟨479, true, (256207/1000000)⟩, ⟨247, false, (47227/100000)⟩, ⟨569, true, (19033/125000)⟩, ⟨378, true, (46437/250000)⟩, ⟨456, true, (122231/1000000)⟩, ⟨169, true, (92153/500000)⟩, ⟨36, false, (30807/62500)⟩, ⟨345, false, (296681/1000000)⟩, ⟨789, true, (146419/500000)⟩, ⟨578, true, (318637/1000000)⟩, ⟨158, true, (473521/1000000)⟩, ⟨136, true, (297069/1000000)⟩, ⟨128, true, (496669/1000000)⟩, ⟨247, true, (294371/1000000)⟩, ⟨18, true, (440639/1000000)⟩, ⟨16, true, (316723/1000000)⟩, ⟨56, true, (290583/1000000)⟩, ⟨357, false, (132593/250000)⟩, ⟨34, false, (805647/1000000)⟩, ⟨157, true, (212691/1000000)⟩, ⟨278, true, (54609/200000)⟩, ⟨146, true, (175393/1000000)⟩, ⟨79, true, (27699/200000)⟩, ⟨345, true, (64579/500000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 25, 26, 27, 28, 30, 31, 33, 34, 35, 39, 40, 45, 47, 48, 53, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [74, 33, 11], ⟨49, true, (243851/500000)⟩⟩, ⟨.polynomial 67, [67, 66, 7], ⟨259, true, (84679/250000)⟩⟩, ⟨.polynomial 69, [64, 62, 15], ⟨359, true, (42283/125000)⟩⟩, ⟨.polynomial 70, [64, 17, 56], ⟨138, true, (92937/250000)⟩⟩, ⟨.polynomial 94, [36, 12, 58], ⟨148, true, (400873/1000000)⟩⟩, ⟨.polynomial 71, [62, 13, 57], ⟨478, true, (3981/12500)⟩⟩, ⟨.polynomial 73, [60, 22, 57], ⟨189, true, (185153/500000)⟩⟩, ⟨.polynomial 12, [41, 3, 70, 9, 46], ⟨358, true, (129523/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (129523/1000000)⟩, ⟨189, true, (185153/500000)⟩, ⟨478, true, (3981/12500)⟩, ⟨148, true, (400873/1000000)⟩, ⟨138, true, (92937/250000)⟩, ⟨359, true, (42283/125000)⟩, ⟨259, true, (84679/250000)⟩, ⟨49, true, (243851/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 95, [13, 67, 9, 0, 54], ⟨345, true, (65131/500000)⟩⟩, ⟨.polynomial 18, [36, 31, 35, 71, 45], ⟨36, true, (278907/1000000)⟩⟩, ⟨.polynomial 80, [84, 76, 83, 34, 19], ⟨27, true, (8307/62500)⟩⟩, ⟨.polynomial 81, [85, 41, 84, 18, 20], ⟨17, true, (131861/1000000)⟩⟩, ⟨.polynomial 82, [86, 32, 85, 6, 21], ⟨78, true, (54651/250000)⟩⟩, ⟨.polynomial 83, [87, 19, 86, 24, 22], ⟨79, true, (140307/1000000)⟩⟩, ⟨.polynomial 96, [16, 89, 36, 15, 76, 14, 43], ⟨156, true, (32971/125000)⟩⟩, ⟨.polynomial 84, [67, 14, 34, 90, 66, 89, 63], ⟨679, true, (107889/1000000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (107889/1000000)⟩, ⟨156, true, (32971/125000)⟩, ⟨79, true, (140307/1000000)⟩, ⟨78, true, (54651/250000)⟩, ⟨17, true, (131861/1000000)⟩, ⟨27, true, (8307/62500)⟩, ⟨36, true, (278907/1000000)⟩, ⟨345, true, (65131/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 26, [18, 86, 38, 89, 78, 4, 52], ⟨37, true, (31739/125000)⟩⟩, ⟨.polynomial 85, [42, 82, 10, 6, 88, 48, 61], ⟨127, true, (65939/500000)⟩⟩, ⟨.polynomial 86, [73, 9, 75, 20, 25, 80, 46], ⟨146, true, (35291/200000)⟩⟩, ⟨.polynomial 28, [38, 86, 22, 76, 84, 27, 56], ⟨278, true, (17131/62500)⟩⟩, ⟨.polynomial 97, [15, 82, 16, 35, 83, 5, 59], ⟨568, true, (122363/1000000)⟩⟩, ⟨.polynomial 30, [26, 76, 83, 9, 48, 82, 38], ⟨157, true, (53459/250000)⟩⟩, ⟨.polynomial 87, [12, 75, 92, 18, 5, 76, 67], ⟨367, true, (111721/1000000)⟩⟩, ⟨.polynomial 101, [50, 76, 93, 44, 96, 77, 68], ⟨567, true, (105859/1000000)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (105859/1000000)⟩, ⟨367, true, (111721/1000000)⟩, ⟨157, true, (53459/250000)⟩, ⟨568, true, (122363/1000000)⟩, ⟨278, true, (17131/62500)⟩, ⟨146, true, (35291/200000)⟩, ⟨127, true, (65939/500000)⟩, ⟨37, true, (31739/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 88, [91, 77, 81, 47, 48, 78, 62], ⟨267, true, (21837/200000)⟩⟩, ⟨.polynomial 104, [49, 18, 90, 20, 29, 78, 66], ⟨479, true, (257881/1000000)⟩⟩, ⟨.polynomial 89, [27, 78, 99, 34, 100, 5, 35], ⟨68, true, (859/4000)⟩⟩, ⟨.polynomial 98, [76, 28, 45], ⟨34, false, (802133/1000000)⟩⟩, ⟨.polynomial 37, [77, 11, 101], ⟨357, false, (529583/1000000)⟩⟩, ⟨.polynomial 102, [104, 76, 39], ⟨45, false, (283359/500000)⟩⟩, ⟨.polynomial 39, [104, 18, 37], ⟨14, true, (396477/1000000)⟩⟩, ⟨.polynomial 40, [106, 4, 39], ⟨48, true, (44023/100000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (44023/100000)⟩, ⟨14, true, (396477/1000000)⟩, ⟨45, false, (283359/500000)⟩, ⟨357, false, (529583/1000000)⟩, ⟨34, false, (802133/1000000)⟩, ⟨68, true, (859/4000)⟩, ⟨479, true, (257881/1000000)⟩, ⟨267, true, (21837/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨48, true, (44023/100000)⟩, ⟨14, true, (396477/1000000)⟩, ⟨45, false, (283359/500000)⟩, ⟨357, false, (529583/1000000)⟩, ⟨34, false, (802133/1000000)⟩, ⟨68, true, (859/4000)⟩, ⟨479, true, (257881/1000000)⟩, ⟨267, true, (21837/200000)⟩, ⟨567, true, (105859/1000000)⟩, ⟨367, true, (111721/1000000)⟩, ⟨157, true, (53459/250000)⟩, ⟨568, true, (122363/1000000)⟩, ⟨278, true, (17131/62500)⟩, ⟨146, true, (35291/200000)⟩, ⟨127, true, (65939/500000)⟩, ⟨679, true, (107889/1000000)⟩, ⟨156, true, (32971/125000)⟩, ⟨79, true, (140307/1000000)⟩, ⟨78, true, (54651/250000)⟩, ⟨17, true, (131861/1000000)⟩, ⟨36, true, (278907/1000000)⟩, ⟨345, true, (65131/500000)⟩, ⟨189, true, (185153/500000)⟩, ⟨478, true, (3981/12500)⟩, ⟨138, true, (92937/250000)⟩, ⟨359, true, (42283/125000)⟩, ⟨259, true, (84679/250000)⟩, ⟨45, true, (371043/1000000)⟩, ⟨135, true, (704433/1000000)⟩, ⟨579, true, (38179/250000)⟩, ⟨147, true, (5363/31250)⟩, ⟨247, false, (47227/100000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 30, 33, 34, 38, 39, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 105, [71, 17, 6], ⟨49, true, (122797/250000)⟩⟩, ⟨.polynomial 41, [71, 68, 9], ⟨56, true, (291859/1000000)⟩⟩, ⟨.polynomial 42, [21, 69, 54], ⟨16, true, (317861/1000000)⟩⟩, ⟨.polynomial 90, [22, 21, 53], ⟨18, true, (88693/200000)⟩⟩, ⟨.polynomial 44, [68, 11, 58], ⟨247, true, (59037/200000)⟩⟩, ⟨.polynomial 106, [19, 12, 57], ⟨126, true, (334063/1000000)⟩⟩, ⟨.polynomial 91, [20, 18, 56], ⟨128, true, (249487/500000)⟩⟩, ⟨.polynomial 92, [66, 16, 15], ⟨357, true, (15529/50000)⟩⟩]
def state42 : List Endpoint := [⟨357, true, (15529/50000)⟩, ⟨128, true, (249487/500000)⟩, ⟨126, true, (334063/1000000)⟩, ⟨247, true, (59037/200000)⟩, ⟨18, true, (88693/200000)⟩, ⟨16, true, (317861/1000000)⟩, ⟨56, true, (291859/1000000)⟩, ⟨49, true, (122797/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [66, 17, 60], ⟨136, true, (297721/1000000)⟩⟩, ⟨.polynomial 99, [25, 20, 60], ⟨158, true, (479131/1000000)⟩⟩, ⟨.polynomial 100, [18, 21, 59], ⟨578, true, (160611/500000)⟩⟩, ⟨.polynomial 53, [60, 26, 59], ⟨789, true, (293889/1000000)⟩⟩, ⟨.polynomial 54, [12, 59], ⟨248, true, (174087/1000000)⟩⟩, ⟨.polynomial 103, [14, 15], ⟨15, true, (88419/500000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (88419/500000)⟩⟩, ⟨.polynomial 59, [36], ⟨135, false, (434869/500000)⟩⟩]
def state43 : List Endpoint := [⟨135, false, (434869/500000)⟩, ⟨13, true, (88419/500000)⟩, ⟨15, true, (88419/500000)⟩, ⟨248, true, (174087/1000000)⟩, ⟨789, true, (293889/1000000)⟩, ⟨578, true, (160611/500000)⟩, ⟨158, true, (479131/1000000)⟩, ⟨136, true, (297721/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [44], ⟨345, false, (295567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 76, 15, 37, 63], ⟨36, false, (122909/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [64, 77, 16, 38, 3, 2], ⟨136, false, (469083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [62, 30, 24, 17, 87, 72, 41], ⟨169, true, (92669/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 8, 37, 38, 47, 76, 75], ⟨457, true, (186227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 34, 15, 85, 86, 81, 45], ⟨368, true, (7661/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 52, 36, 17, 87, 82, 46], ⟨378, true, (46719/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [54, 77, 30, 87, 49, 78, 52], ⟨569, true, (76573/500000)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (76573/500000)⟩, ⟨378, true, (46719/250000)⟩, ⟨368, true, (7661/62500)⟩, ⟨457, true, (186227/1000000)⟩, ⟨169, true, (92669/500000)⟩, ⟨136, false, (469083/1000000)⟩, ⟨36, false, (122909/250000)⟩, ⟨345, false, (295567/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [61, 12, 86, 36, 11, 63], ⟨247, false, (235567/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 41, 16, 84, 8, 57], ⟨456, false, (198089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 36, 84, 18, 9, 58], ⟨457, false, (54143/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 35, 36, 86, 87, 83, 50], ⟨468, true, (33149/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 80, 37, 86, 89, 41], ⟨147, true, (6903/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 81, 38, 87, 54, 82, 5], ⟨579, true, (3071/20000)⟩⟩, ⟨.polynomial 0, [97, 39], ⟨35, true, (711571/1000000)⟩⟩, ⟨.polynomial 60, [85, 46], ⟨249, true, (707739/1000000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (707739/1000000)⟩, ⟨35, true, (711571/1000000)⟩, ⟨579, true, (3071/20000)⟩, ⟨147, true, (6903/40000)⟩, ⟨468, true, (33149/250000)⟩, ⟨457, false, (54143/200000)⟩, ⟨456, false, (198089/1000000)⟩, ⟨247, false, (235567/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 61, [39, 81], ⟨289, true, (141807/200000)⟩⟩, ⟨.polynomial 62, [41, 85], ⟨135, true, (705709/1000000)⟩⟩, ⟨.polynomial 63, [105, 104, 13], ⟨45, true, (372227/1000000)⟩⟩, ⟨.polynomial 93, [106, 54, 6], ⟨14, true, (99359/250000)⟩⟩, ⟨.polynomial 107, [108, 41, 8], ⟨48, true, (220173/500000)⟩⟩, ⟨.polynomial 67, [100, 99, 7], ⟨259, true, (6791/20000)⟩⟩, ⟨.polynomial 69, [97, 95, 14], ⟨359, true, (169573/500000)⟩⟩, ⟨.polynomial 70, [97, 16, 89], ⟨138, true, (93219/250000)⟩⟩]
def state46 : List Endpoint := [⟨138, true, (93219/250000)⟩, ⟨359, true, (169573/500000)⟩, ⟨259, true, (6791/20000)⟩, ⟨48, true, (220173/500000)⟩, ⟨14, true, (99359/250000)⟩, ⟨45, true, (372227/1000000)⟩, ⟨135, true, (705709/1000000)⟩, ⟨289, true, (141807/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨138, true, (93219/250000)⟩, ⟨359, true, (169573/500000)⟩, ⟨259, true, (6791/20000)⟩, ⟨48, true, (220173/500000)⟩, ⟨14, true, (99359/250000)⟩, ⟨45, true, (372227/1000000)⟩, ⟨135, true, (705709/1000000)⟩, ⟨289, true, (141807/200000)⟩, ⟨249, true, (707739/1000000)⟩, ⟨35, true, (711571/1000000)⟩, ⟨579, true, (3071/20000)⟩, ⟨147, true, (6903/40000)⟩, ⟨468, true, (33149/250000)⟩, ⟨457, false, (54143/200000)⟩, ⟨456, false, (198089/1000000)⟩, ⟨247, false, (235567/500000)⟩, ⟨368, true, (7661/62500)⟩, ⟨169, true, (92669/500000)⟩, ⟨36, false, (122909/250000)⟩, ⟨345, false, (295567/1000000)⟩, ⟨789, true, (293889/1000000)⟩, ⟨578, true, (160611/500000)⟩, ⟨158, true, (479131/1000000)⟩, ⟨136, true, (297721/1000000)⟩, ⟨128, true, (249487/500000)⟩, ⟨247, true, (59037/200000)⟩, ⟨18, true, (88693/200000)⟩, ⟨16, true, (317861/1000000)⟩, ⟨56, true, (291859/1000000)⟩, ⟨49, true, (122797/250000)⟩, ⟨357, false, (529583/1000000)⟩, ⟨34, false, (802133/1000000)⟩, ⟨479, true, (257881/1000000)⟩, ⟨157, true, (53459/250000)⟩, ⟨278, true, (17131/62500)⟩, ⟨146, true, (35291/200000)⟩, ⟨345, true, (65131/500000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 22, 23, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 43, 44, 46, 50, 52, 53, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 94, [35, 12, 56], ⟨148, true, (402051/1000000)⟩⟩, ⟨.polynomial 71, [60, 13, 55], ⟨478, true, (79649/250000)⟩⟩, ⟨.polynomial 73, [58, 19, 55], ⟨189, true, (185669/500000)⟩⟩, ⟨.polynomial 12, [39, 3, 68, 9, 44], ⟨358, true, (65147/500000)⟩⟩, ⟨.polynomial 95, [13, 65, 9, 0, 52], ⟨345, true, (130833/1000000)⟩⟩, ⟨.polynomial 18, [33, 28, 32, 69, 43], ⟨36, true, (140267/500000)⟩⟩, ⟨.polynomial 80, [82, 74, 81, 31, 19], ⟨27, true, (26671/200000)⟩⟩, ⟨.polynomial 81, [83, 40, 82, 18, 20], ⟨17, true, (26549/200000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (26549/200000)⟩, ⟨27, true, (26671/200000)⟩, ⟨36, true, (140267/500000)⟩, ⟨345, true, (130833/1000000)⟩, ⟨358, true, (65147/500000)⟩, ⟨189, true, (185669/500000)⟩, ⟨478, true, (79649/250000)⟩, ⟨148, true, (402051/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 82, [84, 29, 83, 6, 21], ⟨78, true, (219799/1000000)⟩⟩, ⟨.polynomial 83, [85, 19, 84, 41, 22], ⟨79, true, (7067/50000)⟩⟩, ⟨.polynomial 96, [16, 87, 33, 15, 74, 14, 41], ⟨156, true, (53211/200000)⟩⟩, ⟨.polynomial 108, [75, 14, 27, 16, 7, 88, 42], ⟨568, true, (123041/1000000)⟩⟩, ⟨.polynomial 84, [66, 41, 32, 89, 65, 88, 62], ⟨679, true, (108449/1000000)⟩⟩, ⟨.polynomial 26, [19, 85, 36, 88, 77, 5, 51], ⟨37, true, (127271/500000)⟩⟩, ⟨.polynomial 85, [40, 81, 11, 7, 87, 48, 60], ⟨127, true, (66317/500000)⟩⟩, ⟨.polynomial 86, [72, 10, 74, 21, 26, 79, 45], ⟨146, true, (17721/100000)⟩⟩]
def state48 : List Endpoint := [⟨146, true, (17721/100000)⟩, ⟨127, true, (66317/500000)⟩, ⟨37, true, (127271/500000)⟩, ⟨679, true, (108449/1000000)⟩, ⟨568, true, (123041/1000000)⟩, ⟨156, true, (53211/200000)⟩, ⟨79, true, (7067/50000)⟩, ⟨78, true, (219799/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 28, [36, 85, 23, 75, 83, 28, 55], ⟨278, true, (10983/40000)⟩⟩, ⟨.polynomial 30, [26, 74, 81, 9, 45, 80, 35], ⟨157, true, (214923/1000000)⟩⟩, ⟨.polynomial 87, [12, 73, 90, 18, 4, 74, 65], ⟨367, true, (112139/1000000)⟩⟩, ⟨.polynomial 101, [47, 74, 91, 41, 94, 75, 66], ⟨567, true, (106709/1000000)⟩⟩, ⟨.polynomial 88, [89, 75, 79, 44, 45, 76, 60], ⟨267, true, (109571/1000000)⟩⟩, ⟨.polynomial 104, [46, 18, 88, 20, 29, 76, 64], ⟨479, true, (258871/1000000)⟩⟩, ⟨.polynomial 89, [27, 76, 97, 34, 98, 10, 35], ⟨68, true, (215693/1000000)⟩⟩, ⟨.polynomial 98, [74, 28, 42], ⟨34, false, (159967/200000)⟩⟩]
def state49 : List Endpoint := [⟨34, false, (159967/200000)⟩, ⟨68, true, (215693/1000000)⟩, ⟨479, true, (258871/1000000)⟩, ⟨267, true, (109571/1000000)⟩, ⟨567, true, (106709/1000000)⟩, ⟨367, true, (112139/1000000)⟩, ⟨157, true, (214923/1000000)⟩, ⟨278, true, (10983/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 37, [75, 10, 99], ⟨357, false, (528953/1000000)⟩⟩, ⟨.polynomial 102, [102, 74, 39], ⟨45, false, (35373/62500)⟩⟩, ⟨.polynomial 39, [102, 18, 37], ⟨14, true, (4979/12500)⟩⟩, ⟨.polynomial 40, [104, 4, 39], ⟨48, true, (441289/1000000)⟩⟩, ⟨.polynomial 105, [104, 18, 6], ⟨49, true, (493211/1000000)⟩⟩, ⟨.polynomial 41, [104, 101, 9], ⟨56, true, (292709/1000000)⟩⟩, ⟨.polynomial 42, [22, 102, 87], ⟨16, true, (63749/200000)⟩⟩, ⟨.polynomial 90, [23, 22, 86], ⟨18, true, (55693/125000)⟩⟩]
def state50 : List Endpoint := [⟨18, true, (55693/125000)⟩, ⟨16, true, (63749/200000)⟩, ⟨56, true, (292709/1000000)⟩, ⟨49, true, (493211/1000000)⟩, ⟨48, true, (441289/1000000)⟩, ⟨14, true, (4979/12500)⟩, ⟨45, false, (35373/62500)⟩, ⟨357, false, (528953/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨18, true, (55693/125000)⟩, ⟨16, true, (63749/200000)⟩, ⟨56, true, (292709/1000000)⟩, ⟨49, true, (493211/1000000)⟩, ⟨48, true, (441289/1000000)⟩, ⟨14, true, (4979/12500)⟩, ⟨45, false, (35373/62500)⟩, ⟨357, false, (528953/1000000)⟩, ⟨34, false, (159967/200000)⟩, ⟨68, true, (215693/1000000)⟩, ⟨479, true, (258871/1000000)⟩, ⟨267, true, (109571/1000000)⟩, ⟨567, true, (106709/1000000)⟩, ⟨367, true, (112139/1000000)⟩, ⟨157, true, (214923/1000000)⟩, ⟨278, true, (10983/40000)⟩, ⟨146, true, (17721/100000)⟩, ⟨127, true, (66317/500000)⟩, ⟨679, true, (108449/1000000)⟩, ⟨568, true, (123041/1000000)⟩, ⟨156, true, (53211/200000)⟩, ⟨79, true, (7067/50000)⟩, ⟨78, true, (219799/1000000)⟩, ⟨17, true, (26549/200000)⟩, ⟨36, true, (140267/500000)⟩, ⟨345, true, (130833/1000000)⟩, ⟨189, true, (185669/500000)⟩, ⟨478, true, (79649/250000)⟩, ⟨138, true, (93219/250000)⟩, ⟨359, true, (169573/500000)⟩, ⟨259, true, (6791/20000)⟩, ⟨45, true, (372227/1000000)⟩, ⟨135, true, (705709/1000000)⟩, ⟨579, true, (3071/20000)⟩, ⟨147, true, (6903/40000)⟩, ⟨247, false, (235567/500000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 37, 38, 42, 43, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 44, [68, 11, 58], ⟨247, true, (295571/1000000)⟩⟩, ⟨.polynomial 106, [18, 12, 57], ⟨126, true, (67041/200000)⟩⟩, ⟨.polynomial 91, [19, 17, 56], ⟨128, true, (500209/1000000)⟩⟩, ⟨.polynomial 92, [66, 16, 15], ⟨357, true, (38981/125000)⟩⟩, ⟨.polynomial 50, [66, 17, 60], ⟨136, true, (298139/1000000)⟩⟩, ⟨.polynomial 99, [25, 24, 60], ⟨158, true, (30131/62500)⟩⟩, ⟨.polynomial 100, [18, 25, 59], ⟨578, true, (1291/4000)⟩⟩, ⟨.polynomial 53, [60, 25, 59], ⟨789, true, (294449/1000000)⟩⟩]
def state51 : List Endpoint := [⟨789, true, (294449/1000000)⟩, ⟨578, true, (1291/4000)⟩, ⟨158, true, (30131/62500)⟩, ⟨136, true, (298139/1000000)⟩, ⟨357, true, (38981/125000)⟩, ⟨128, true, (500209/1000000)⟩, ⟨126, true, (67041/200000)⟩, ⟨247, true, (295571/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [12, 59], ⟨248, true, (87253/500000)⟩⟩, ⟨.polynomial 103, [14, 15], ⟨15, true, (5561/31250)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (5561/31250)⟩⟩, ⟨.polynomial 59, [36], ⟨135, false, (869167/1000000)⟩⟩, ⟨.polynomial 59, [44], ⟨345, false, (294291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 76, 15, 37, 63], ⟨36, false, (245393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [64, 77, 16, 38, 3, 2], ⟨136, false, (467801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [62, 34, 24, 17, 87, 72, 41], ⟨169, true, (5811/31250)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (5811/31250)⟩, ⟨136, false, (467801/1000000)⟩, ⟨36, false, (245393/500000)⟩, ⟨345, false, (294291/1000000)⟩, ⟨135, false, (869167/1000000)⟩, ⟨13, true, (5561/31250)⟩, ⟨15, true, (5561/31250)⟩, ⟨248, true, (87253/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 8, 37, 38, 47, 76, 75], ⟨457, true, (186803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 33, 15, 85, 86, 81, 45], ⟨368, true, (15337/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 52, 35, 17, 87, 82, 46], ⟨378, true, (187379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [54, 77, 30, 87, 49, 78, 52], ⟨569, true, (7681/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [61, 12, 86, 35, 11, 63], ⟨247, false, (47053/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 41, 16, 84, 8, 57], ⟨456, false, (197453/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 36, 84, 18, 9, 58], ⟨457, false, (270363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 35, 36, 86, 87, 83, 50], ⟨468, true, (16583/125000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (16583/125000)⟩, ⟨457, false, (270363/1000000)⟩, ⟨456, false, (197453/1000000)⟩, ⟨247, false, (47053/100000)⟩, ⟨569, true, (7681/50000)⟩, ⟨378, true, (187379/1000000)⟩, ⟨368, true, (15337/125000)⟩, ⟨457, true, (186803/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 80, 37, 86, 89, 40], ⟨147, true, (86599/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 81, 38, 87, 54, 82, 5], ⟨579, true, (30797/200000)⟩⟩, ⟨.polynomial 0, [97, 39], ⟨35, true, (711989/1000000)⟩⟩, ⟨.polynomial 60, [85, 45], ⟨249, true, (708299/1000000)⟩⟩, ⟨.polynomial 61, [39, 81], ⟨289, true, (709421/1000000)⟩⟩, ⟨.polynomial 62, [41, 85], ⟨135, true, (706559/1000000)⟩⟩, ⟨.polynomial 63, [105, 104, 13], ⟨45, true, (372803/1000000)⟩⟩, ⟨.polynomial 93, [106, 54, 6], ⟨14, true, (398943/1000000)⟩⟩]
def state54 : List Endpoint := [⟨14, true, (398943/1000000)⟩, ⟨45, true, (372803/1000000)⟩, ⟨135, true, (706559/1000000)⟩, ⟨289, true, (709421/1000000)⟩, ⟨249, true, (708299/1000000)⟩, ⟨35, true, (711989/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨147, true, (86599/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨14, true, (398943/1000000)⟩, ⟨45, true, (372803/1000000)⟩, ⟨135, true, (706559/1000000)⟩, ⟨289, true, (709421/1000000)⟩, ⟨249, true, (708299/1000000)⟩, ⟨35, true, (711989/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨147, true, (86599/500000)⟩, ⟨468, true, (16583/125000)⟩, ⟨457, false, (270363/1000000)⟩, ⟨456, false, (197453/1000000)⟩, ⟨247, false, (47053/100000)⟩, ⟨569, true, (7681/50000)⟩, ⟨378, true, (187379/1000000)⟩, ⟨368, true, (15337/125000)⟩, ⟨169, true, (5811/31250)⟩, ⟨36, false, (245393/500000)⟩, ⟨345, false, (294291/1000000)⟩, ⟨789, true, (294449/1000000)⟩, ⟨578, true, (1291/4000)⟩, ⟨158, true, (30131/62500)⟩, ⟨136, true, (298139/1000000)⟩, ⟨128, true, (500209/1000000)⟩, ⟨247, true, (295571/1000000)⟩, ⟨18, true, (55693/125000)⟩, ⟨16, true, (63749/200000)⟩, ⟨56, true, (292709/1000000)⟩, ⟨49, true, (493211/1000000)⟩, ⟨357, false, (528953/1000000)⟩, ⟨34, false, (159967/200000)⟩, ⟨68, true, (215693/1000000)⟩, ⟨479, true, (258871/1000000)⟩, ⟨157, true, (214923/1000000)⟩, ⟨278, true, (10983/40000)⟩, ⟨146, true, (17721/100000)⟩, ⟨345, true, (130833/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40, 41, 42, 46, 47, 48, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 107, [76, 30, 8], ⟨48, true, (441357/1000000)⟩⟩, ⟨.polynomial 67, [68, 67, 7], ⟨259, true, (67997/200000)⟩⟩, ⟨.polynomial 69, [65, 63, 14], ⟨359, true, (16981/50000)⟩⟩, ⟨.polynomial 70, [65, 16, 57], ⟨138, true, (373379/1000000)⟩⟩, ⟨.polynomial 94, [38, 12, 59], ⟨148, true, (201437/500000)⟩⟩, ⟨.polynomial 71, [63, 13, 58], ⟨478, true, (39833/125000)⟩⟩, ⟨.polynomial 73, [61, 21, 58], ⟨189, true, (23247/62500)⟩⟩, ⟨.polynomial 12, [42, 3, 71, 9, 47], ⟨358, true, (65351/500000)⟩⟩]
def state55 : List Endpoint := [⟨358, true, (65351/500000)⟩, ⟨189, true, (23247/62500)⟩, ⟨478, true, (39833/125000)⟩, ⟨148, true, (201437/500000)⟩, ⟨138, true, (373379/1000000)⟩, ⟨359, true, (16981/50000)⟩, ⟨259, true, (67997/200000)⟩, ⟨48, true, (441357/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 95, [13, 68, 9, 0, 55], ⟨345, true, (131137/1000000)⟩⟩, ⟨.polynomial 18, [35, 30, 34, 72, 46], ⟨36, true, (70409/250000)⟩⟩, ⟨.polynomial 80, [85, 77, 84, 33, 19], ⟨27, true, (133661/1000000)⟩⟩, ⟨.polynomial 81, [86, 43, 85, 18, 20], ⟨17, true, (66753/500000)⟩⟩, ⟨.polynomial 82, [87, 31, 86, 6, 21], ⟨78, true, (110317/500000)⟩⟩, ⟨.polynomial 83, [88, 19, 87, 44, 22], ⟨79, true, (28403/200000)⟩⟩, ⟨.polynomial 96, [16, 90, 35, 15, 77, 14, 43], ⟨156, true, (267503/1000000)⟩⟩, ⟨.polynomial 108, [78, 14, 29, 16, 7, 91, 44], ⟨568, true, (15463/125000)⟩⟩]
def state56 : List Endpoint := [⟨568, true, (15463/125000)⟩, ⟨156, true, (267503/1000000)⟩, ⟨79, true, (28403/200000)⟩, ⟨78, true, (110317/500000)⟩, ⟨17, true, (66753/500000)⟩, ⟨27, true, (133661/1000000)⟩, ⟨36, true, (70409/250000)⟩, ⟨345, true, (131137/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 84, [69, 43, 34, 92, 68, 91, 65], ⟨679, true, (3399/31250)⟩⟩, ⟨.polynomial 26, [19, 88, 38, 91, 80, 5, 54], ⟨37, true, (254997/1000000)⟩⟩, ⟨.polynomial 85, [42, 84, 11, 7, 90, 51, 63], ⟨127, true, (16641/125000)⟩⟩, ⟨.polynomial 86, [75, 10, 77, 21, 26, 82, 47], ⟨146, true, (88867/500000)⟩⟩, ⟨.polynomial 28, [38, 88, 23, 78, 86, 28, 58], ⟨278, true, (13741/50000)⟩⟩, ⟨.polynomial 30, [26, 77, 84, 9, 47, 83, 37], ⟨157, true, (674/3125)⟩⟩, ⟨.polynomial 87, [12, 76, 93, 18, 4, 77, 68], ⟨367, true, (112393/1000000)⟩⟩, ⟨.polynomial 101, [49, 77, 94, 43, 97, 78, 69], ⟨567, true, (5359/50000)⟩⟩]
def state57 : List Endpoint := [⟨567, true, (5359/50000)⟩, ⟨367, true, (112393/1000000)⟩, ⟨157, true, (674/3125)⟩, ⟨278, true, (13741/50000)⟩, ⟨146, true, (88867/500000)⟩, ⟨127, true, (16641/125000)⟩, ⟨37, true, (254997/1000000)⟩, ⟨679, true, (3399/31250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 88, [92, 78, 82, 46, 47, 79, 63], ⟨267, true, (109771/1000000)⟩⟩, ⟨.polynomial 104, [48, 18, 91, 20, 29, 79, 67], ⟨479, true, (129711/500000)⟩⟩, ⟨.polynomial 89, [27, 79, 100, 34, 101, 10, 35], ⟨68, true, (216423/1000000)⟩⟩, ⟨.polynomial 98, [77, 28, 44], ⟨34, false, (797983/1000000)⟩⟩, ⟨.polynomial 37, [78, 10, 102], ⟨357, false, (264249/500000)⟩⟩, ⟨.polynomial 102, [105, 77, 39], ⟨45, false, (141333/250000)⟩⟩, ⟨.polynomial 39, [105, 18, 37], ⟨14, true, (49963/125000)⟩⟩, ⟨.polynomial 40, [107, 4, 39], ⟨48, true, (442087/1000000)⟩⟩]
def state58 : List Endpoint := [⟨48, true, (442087/1000000)⟩, ⟨14, true, (49963/125000)⟩, ⟨45, false, (141333/250000)⟩, ⟨357, false, (264249/500000)⟩, ⟨34, false, (797983/1000000)⟩, ⟨68, true, (216423/1000000)⟩, ⟨479, true, (129711/500000)⟩, ⟨267, true, (109771/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨48, true, (442087/1000000)⟩, ⟨14, true, (49963/125000)⟩, ⟨45, false, (141333/250000)⟩, ⟨357, false, (264249/500000)⟩, ⟨34, false, (797983/1000000)⟩, ⟨68, true, (216423/1000000)⟩, ⟨479, true, (129711/500000)⟩, ⟨267, true, (109771/1000000)⟩, ⟨567, true, (5359/50000)⟩, ⟨367, true, (112393/1000000)⟩, ⟨157, true, (674/3125)⟩, ⟨278, true, (13741/50000)⟩, ⟨146, true, (88867/500000)⟩, ⟨127, true, (16641/125000)⟩, ⟨679, true, (3399/31250)⟩, ⟨568, true, (15463/125000)⟩, ⟨156, true, (267503/1000000)⟩, ⟨79, true, (28403/200000)⟩, ⟨78, true, (110317/500000)⟩, ⟨17, true, (66753/500000)⟩, ⟨36, true, (70409/250000)⟩, ⟨345, true, (131137/1000000)⟩, ⟨189, true, (23247/62500)⟩, ⟨478, true, (39833/125000)⟩, ⟨138, true, (373379/1000000)⟩, ⟨359, true, (16981/50000)⟩, ⟨259, true, (67997/200000)⟩, ⟨45, true, (372803/1000000)⟩, ⟨135, true, (706559/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨147, true, (86599/500000)⟩, ⟨247, false, (47053/100000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (155233058283397/251000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 30, 33, 34, 38, 39, 43, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 105, [71, 17, 6], ⟨49, true, (494437/1000000)⟩⟩, ⟨.polynomial 41, [71, 68, 9], ⟨56, true, (14659/50000)⟩⟩, ⟨.polynomial 42, [21, 69, 54], ⟨16, true, (159753/500000)⟩⟩, ⟨.polynomial 90, [22, 21, 53], ⟨18, true, (22357/50000)⟩⟩, ⟨.polynomial 44, [68, 11, 58], ⟨247, true, (295771/1000000)⟩⟩, ⟨.polynomial 106, [18, 12, 57], ⟨126, true, (335899/1000000)⟩⟩, ⟨.polynomial 91, [19, 17, 56], ⟨128, true, (125237/250000)⟩⟩, ⟨.polynomial 92, [66, 16, 15], ⟨357, true, (312573/1000000)⟩⟩]
def state59 : List Endpoint := [⟨357, true, (312573/1000000)⟩, ⟨128, true, (125237/250000)⟩, ⟨126, true, (335899/1000000)⟩, ⟨247, true, (295771/1000000)⟩, ⟨18, true, (22357/50000)⟩, ⟨16, true, (159753/500000)⟩, ⟨56, true, (14659/50000)⟩, ⟨49, true, (494437/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 50, [66, 17, 60], ⟨136, true, (298393/1000000)⟩⟩, ⟨.polynomial 99, [25, 24, 60], ⟨158, true, (484207/1000000)⟩⟩, ⟨.polynomial 100, [18, 25, 59], ⟨578, true, (80971/250000)⟩⟩, ⟨.polynomial 53, [60, 25, 59], ⟨789, true, (18423/62500)⟩⟩, ⟨.polynomial 54, [12, 59], ⟨248, true, (174821/1000000)⟩⟩, ⟨.polynomial 103, [14, 15], ⟨15, true, (89409/500000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (89409/500000)⟩⟩, ⟨.polynomial 59, [36], ⟨135, false, (868863/1000000)⟩⟩]
def state60 : List Endpoint := [⟨135, false, (868863/1000000)⟩, ⟨13, true, (89409/500000)⟩, ⟨15, true, (89409/500000)⟩, ⟨248, true, (174821/1000000)⟩, ⟨789, true, (18423/62500)⟩, ⟨578, true, (80971/250000)⟩, ⟨158, true, (484207/1000000)⟩, ⟨136, true, (298393/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [44], ⟨345, false, (293441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 76, 15, 37, 63], ⟨36, false, (98063/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [64, 77, 16, 38, 3, 2], ⟨136, false, (7298/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [62, 34, 24, 17, 87, 72, 41], ⟨169, true, (186307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 8, 37, 38, 47, 76, 75], ⟨457, true, (93549/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 33, 15, 85, 86, 81, 45], ⟨368, true, (122749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 52, 35, 17, 87, 82, 46], ⟨378, true, (187613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [54, 77, 30, 87, 49, 78, 52], ⟨569, true, (15387/100000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (15387/100000)⟩, ⟨378, true, (187613/1000000)⟩, ⟨368, true, (122749/1000000)⟩, ⟨457, true, (93549/500000)⟩, ⟨169, true, (186307/1000000)⟩, ⟨136, false, (7298/15625)⟩, ⟨36, false, (98063/200000)⟩, ⟨345, false, (293441/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [61, 12, 86, 35, 11, 63], ⟨247, false, (470177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 41, 16, 84, 8, 57], ⟨456, false, (39409/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 36, 84, 18, 9, 58], ⟨457, false, (27013/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 35, 36, 86, 87, 83, 50], ⟨468, true, (13271/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 80, 37, 86, 89, 40], ⟨147, true, (173573/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 81, 38, 87, 54, 82, 5], ⟨579, true, (6169/40000)⟩⟩, ⟨.polynomial 0, [97, 39], ⟨35, true, (712243/1000000)⟩⟩, ⟨.polynomial 60, [85, 45], ⟨249, true, (354309/500000)⟩⟩]
def state62 : List Endpoint := [⟨249, true, (354309/500000)⟩, ⟨35, true, (712243/1000000)⟩, ⟨579, true, (6169/40000)⟩, ⟨147, true, (173573/1000000)⟩, ⟨468, true, (13271/100000)⟩, ⟨457, false, (27013/100000)⟩, ⟨456, false, (39409/200000)⟩, ⟨247, false, (470177/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 61, [39, 81], ⟨289, true, (709621/1000000)⟩⟩, ⟨.polynomial 62, [41, 85], ⟨135, true, (70703/100000)⟩⟩, ⟨.polynomial 63, [105, 104, 13], ⟨45, true, (186549/500000)⟩⟩, ⟨.polynomial 93, [106, 54, 6], ⟨14, true, (400079/1000000)⟩⟩, ⟨.polynomial 107, [108, 41, 8], ⟨48, true, (442133/1000000)⟩⟩, ⟨.polynomial 67, [100, 99, 7], ⟨259, true, (13609/40000)⟩⟩, ⟨.polynomial 69, [97, 95, 14], ⟨359, true, (33987/100000)⟩⟩, ⟨.polynomial 70, [97, 16, 89], ⟨138, true, (373613/1000000)⟩⟩]
def state63 : List Endpoint := [⟨138, true, (373613/1000000)⟩, ⟨359, true, (33987/100000)⟩, ⟨259, true, (13609/40000)⟩, ⟨48, true, (442133/1000000)⟩, ⟨14, true, (400079/1000000)⟩, ⟨45, true, (186549/500000)⟩, ⟨135, true, (70703/100000)⟩, ⟨289, true, (709621/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨138, true, (373613/1000000)⟩, ⟨359, true, (33987/100000)⟩, ⟨259, true, (13609/40000)⟩, ⟨48, true, (442133/1000000)⟩, ⟨14, true, (400079/1000000)⟩, ⟨45, true, (186549/500000)⟩, ⟨135, true, (70703/100000)⟩, ⟨289, true, (709621/1000000)⟩, ⟨249, true, (354309/500000)⟩, ⟨35, true, (712243/1000000)⟩, ⟨579, true, (6169/40000)⟩, ⟨147, true, (173573/1000000)⟩, ⟨468, true, (13271/100000)⟩, ⟨457, false, (27013/100000)⟩, ⟨456, false, (39409/200000)⟩, ⟨247, false, (470177/1000000)⟩, ⟨368, true, (122749/1000000)⟩, ⟨169, true, (186307/1000000)⟩, ⟨36, false, (98063/200000)⟩, ⟨345, false, (293441/1000000)⟩, ⟨789, true, (18423/62500)⟩, ⟨578, true, (80971/250000)⟩, ⟨158, true, (484207/1000000)⟩, ⟨136, true, (298393/1000000)⟩, ⟨128, true, (125237/250000)⟩, ⟨247, true, (295771/1000000)⟩, ⟨18, true, (22357/50000)⟩, ⟨16, true, (159753/500000)⟩, ⟨56, true, (14659/50000)⟩, ⟨49, true, (494437/1000000)⟩, ⟨357, false, (264249/500000)⟩, ⟨34, false, (797983/1000000)⟩, ⟨479, true, (129711/500000)⟩, ⟨157, true, (674/3125)⟩, ⟨278, true, (13741/50000)⟩, ⟨146, true, (88867/500000)⟩, ⟨345, true, (131137/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨469, false, (12115295517/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (25897277311/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 22, 23, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 43, 44, 46, 50, 51, 52, 61, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 94, [35, 12, 53], ⟨148, true, (100861/250000)⟩⟩, ⟨.polynomial 71, [57, 13, 52], ⟨478, true, (31871/100000)⟩⟩, ⟨.polynomial 73, [55, 19, 52], ⟨189, true, (372307/1000000)⟩⟩, ⟨.polynomial 12, [39, 3, 64, 9, 44], ⟨358, true, (130917/1000000)⟩⟩, ⟨.polynomial 95, [13, 62, 9, 0, 50], ⟨345, true, (131299/1000000)⟩⟩, ⟨.polynomial 18, [33, 28, 32, 65, 43], ⟨36, true, (70581/250000)⟩⟩, ⟨.polynomial 80, [78, 70, 77, 31, 19], ⟨27, true, (26769/200000)⟩⟩, ⟨.polynomial 81, [79, 40, 78, 18, 20], ⟨17, true, (134011/1000000)⟩⟩]
def state64 : List Endpoint := [⟨17, true, (134011/1000000)⟩, ⟨27, true, (26769/200000)⟩, ⟨36, true, (70581/250000)⟩, ⟨345, true, (131299/1000000)⟩, ⟨358, true, (130917/1000000)⟩, ⟨189, true, (372307/1000000)⟩, ⟨478, true, (31871/100000)⟩, ⟨148, true, (100861/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 82, [80, 29, 79, 6, 21], ⟨78, true, (221231/1000000)⟩⟩, ⟨.polynomial 83, [81, 19, 80, 41, 22], ⟨79, true, (142409/1000000)⟩⟩, ⟨.polynomial 96, [16, 83, 33, 15, 70, 14, 41], ⟨156, true, (13427/50000)⟩⟩, ⟨.polynomial 108, [71, 14, 27, 16, 7, 84, 42], ⟨568, true, (7761/62500)⟩⟩, ⟨.polynomial 84, [63, 41, 32, 85, 62, 84, 60], ⟨679, true, (108959/1000000)⟩⟩, ⟨.polynomial 26, [19, 81, 36, 84, 73, 5, 51], ⟨37, true, (255273/1000000)⟩⟩, ⟨.polynomial 85, [40, 77, 11, 7, 83, 48, 58], ⟨127, true, (8341/62500)⟩⟩, ⟨.polynomial 86, [69, 10, 71, 21, 26, 75, 45], ⟨146, true, (11129/62500)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (11129/62500)⟩, ⟨127, true, (8341/62500)⟩, ⟨37, true, (255273/1000000)⟩, ⟨679, true, (108959/1000000)⟩, ⟨568, true, (7761/62500)⟩, ⟨156, true, (13427/50000)⟩, ⟨79, true, (142409/1000000)⟩, ⟨78, true, (221231/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 28, [36, 81, 23, 72, 79, 28, 55], ⟨278, true, (68739/250000)⟩⟩, ⟨.polynomial 30, [26, 71, 77, 9, 45, 76, 35], ⟨157, true, (5403/25000)⟩⟩, ⟨.polynomial 87, [12, 70, 86, 18, 4, 71, 63], ⟨367, true, (112541/1000000)⟩⟩, ⟨.polynomial 101, [47, 71, 87, 41, 90, 72, 64], ⟨567, true, (107499/1000000)⟩⟩, ⟨.polynomial 88, [85, 72, 76, 44, 45, 73, 60], ⟨267, true, (109887/1000000)⟩⟩, ⟨.polynomial 104, [46, 18, 84, 20, 29, 73, 63], ⟨479, true, (259741/1000000)⟩⟩, ⟨.polynomial 89, [27, 73, 93, 34, 94, 10, 35], ⟨68, true, (21689/100000)⟩⟩, ⟨.polynomial 98, [72, 28, 42], ⟨34, false, (398419/500000)⟩⟩]
def state66 : List Endpoint := [⟨34, false, (398419/500000)⟩, ⟨68, true, (21689/100000)⟩, ⟨479, true, (259741/1000000)⟩, ⟨267, true, (109887/1000000)⟩, ⟨567, true, (107499/1000000)⟩, ⟨367, true, (112541/1000000)⟩, ⟨157, true, (5403/25000)⟩, ⟨278, true, (68739/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨34, false, (398419/500000)⟩, ⟨68, true, (21689/100000)⟩, ⟨479, true, (259741/1000000)⟩, ⟨267, true, (109887/1000000)⟩, ⟨567, true, (107499/1000000)⟩, ⟨367, true, (112541/1000000)⟩, ⟨157, true, (5403/25000)⟩, ⟨278, true, (68739/250000)⟩, ⟨146, true, (11129/62500)⟩, ⟨127, true, (8341/62500)⟩, ⟨37, true, (255273/1000000)⟩, ⟨679, true, (108959/1000000)⟩, ⟨568, true, (7761/62500)⟩, ⟨156, true, (13427/50000)⟩, ⟨79, true, (142409/1000000)⟩, ⟨78, true, (221231/1000000)⟩, ⟨17, true, (134011/1000000)⟩, ⟨36, true, (70581/250000)⟩, ⟨345, true, (131299/1000000)⟩, ⟨189, true, (372307/1000000)⟩, ⟨478, true, (31871/100000)⟩, ⟨138, true, (373613/1000000)⟩, ⟨359, true, (33987/100000)⟩, ⟨259, true, (13609/40000)⟩, ⟨45, true, (186549/500000)⟩, ⟨135, true, (70703/100000)⟩, ⟨579, true, (6169/40000)⟩, ⟨147, true, (173573/1000000)⟩, ⟨456, false, (39409/200000)⟩, ⟨247, false, (470177/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 26, 29, 30, 34, 35, 38, 39, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 37, [40, 10, 62], ⟨357, false, (264111/500000)⟩⟩, ⟨.polynomial 102, [65, 39, 29], ⟨45, false, (141231/250000)⟩⟩, ⟨.polynomial 39, [65, 18, 29], ⟨14, true, (50073/125000)⟩⟩, ⟨.polynomial 105, [66, 17, 5], ⟨49, true, (9903/20000)⟩⟩, ⟨.polynomial 41, [66, 63, 8], ⟨56, true, (293499/1000000)⟩⟩, ⟨.polynomial 42, [21, 64, 50], ⟨16, true, (320011/1000000)⟩⟩, ⟨.polynomial 90, [22, 21, 49], ⟨18, true, (224121/500000)⟩⟩, ⟨.polynomial 44, [63, 10, 54], ⟨247, true, (295887/1000000)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (295887/1000000)⟩, ⟨18, true, (224121/500000)⟩, ⟨16, true, (320011/1000000)⟩, ⟨56, true, (293499/1000000)⟩, ⟨49, true, (9903/20000)⟩, ⟨14, true, (50073/125000)⟩, ⟨45, false, (141231/250000)⟩, ⟨357, false, (264111/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 106, [17, 11, 53], ⟨126, true, (336343/1000000)⟩⟩, ⟨.polynomial 91, [18, 16, 52], ⟨128, true, (125353/250000)⟩⟩, ⟨.polynomial 92, [61, 15, 14], ⟨357, true, (3913/12500)⟩⟩, ⟨.polynomial 50, [61, 16, 56], ⟨136, true, (298541/1000000)⟩⟩, ⟨.polynomial 99, [25, 24, 56], ⟨158, true, (121429/250000)⟩⟩, ⟨.polynomial 100, [17, 25, 55], ⟨578, true, (12987/40000)⟩⟩, ⟨.polynomial 53, [56, 25, 55], ⟨789, true, (294959/1000000)⟩⟩, ⟨.polynomial 103, [12, 13], ⟨15, true, (44843/250000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (44843/250000)⟩, ⟨789, true, (294959/1000000)⟩, ⟨578, true, (12987/40000)⟩, ⟨158, true, (121429/250000)⟩, ⟨136, true, (298541/1000000)⟩, ⟨357, true, (3913/12500)⟩, ⟨128, true, (125353/250000)⟩, ⟨126, true, (336343/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 57, [0], ⟨13, true, (44843/250000)⟩⟩, ⟨.polynomial 59, [35], ⟨135, false, (868701/1000000)⟩⟩, ⟨.polynomial 59, [43], ⟨345, false, (29297/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [59, 70, 14, 36, 59], ⟨36, false, (122499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [60, 71, 15, 37, 3, 2], ⟨136, false, (466607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 33, 22, 16, 81, 67, 40], ⟨169, true, (186527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [57, 7, 36, 37, 46, 71, 70], ⟨457, true, (93629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 31, 14, 79, 80, 75, 44], ⟨368, true, (61387/500000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (61387/500000)⟩, ⟨457, true, (93629/500000)⟩, ⟨169, true, (186527/1000000)⟩, ⟨136, false, (466607/1000000)⟩, ⟨36, false, (122499/250000)⟩, ⟨345, false, (29297/100000)⟩, ⟨135, false, (868701/1000000)⟩, ⟨13, true, (44843/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 51, 33, 16, 81, 76, 45], ⟨378, true, (187729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [54, 72, 28, 81, 48, 73, 51], ⟨569, true, (15401/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [8, 39, 14, 77, 7, 56], ⟨456, false, (196811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [9, 33, 77, 16, 8, 57], ⟨457, false, (27/100)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [27, 32, 33, 79, 80, 77, 48], ⟨468, true, (132739/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 74, 34, 79, 82, 37], ⟨147, true, (43453/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 75, 35, 80, 52, 76, 4], ⟨579, true, (154363/1000000)⟩⟩, ⟨.polynomial 0, [90, 36], ⟨35, true, (712391/1000000)⟩⟩]
def state70 : List Endpoint := [⟨35, true, (712391/1000000)⟩, ⟨579, true, (154363/1000000)⟩, ⟨147, true, (43453/250000)⟩, ⟨468, true, (132739/1000000)⟩, ⟨457, false, (27/100)⟩, ⟨456, false, (196811/1000000)⟩, ⟨569, true, (15401/100000)⟩, ⟨378, true, (187729/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 62, [36, 77], ⟨135, true, (707349/1000000)⟩⟩, ⟨.polynomial 63, [96, 95, 10], ⟨45, true, (186629/500000)⟩⟩, ⟨.polynomial 93, [97, 50, 4], ⟨14, true, (400823/1000000)⟩⟩, ⟨.polynomial 107, [99, 36, 6], ⟨48, true, (442629/1000000)⟩⟩, ⟨.polynomial 70, [86, 11, 79], ⟨138, true, (373729/1000000)⟩⟩, ⟨.polynomial 71, [84, 8, 79], ⟨478, true, (318739/1000000)⟩⟩, ⟨.polynomial 73, [82, 16, 79], ⟨189, true, (372527/1000000)⟩⟩, ⟨.polynomial 12, [57, 2, 91, 6, 72], ⟨358, true, (131037/1000000)⟩⟩]
def state71 : List Endpoint := [⟨358, true, (131037/1000000)⟩, ⟨189, true, (372527/1000000)⟩, ⟨478, true, (318739/1000000)⟩, ⟨138, true, (373729/1000000)⟩, ⟨48, true, (442629/1000000)⟩, ⟨14, true, (400823/1000000)⟩, ⟨45, true, (186629/500000)⟩, ⟨135, true, (707349/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨358, true, (131037/1000000)⟩, ⟨189, true, (372527/1000000)⟩, ⟨478, true, (318739/1000000)⟩, ⟨138, true, (373729/1000000)⟩, ⟨48, true, (442629/1000000)⟩, ⟨14, true, (400823/1000000)⟩, ⟨45, true, (186629/500000)⟩, ⟨135, true, (707349/1000000)⟩, ⟨35, true, (712391/1000000)⟩, ⟨579, true, (154363/1000000)⟩, ⟨147, true, (43453/250000)⟩, ⟨468, true, (132739/1000000)⟩, ⟨457, false, (27/100)⟩, ⟨456, false, (196811/1000000)⟩, ⟨368, true, (61387/500000)⟩, ⟨36, false, (122499/250000)⟩, ⟨345, false, (29297/100000)⟩, ⟨789, true, (294959/1000000)⟩, ⟨578, true, (12987/40000)⟩, ⟨158, true, (121429/250000)⟩, ⟨136, true, (298541/1000000)⟩, ⟨128, true, (125353/250000)⟩, ⟨247, true, (295887/1000000)⟩, ⟨18, true, (224121/500000)⟩, ⟨16, true, (320011/1000000)⟩, ⟨56, true, (293499/1000000)⟩, ⟨49, true, (9903/20000)⟩, ⟨357, false, (264111/500000)⟩, ⟨34, false, (398419/500000)⟩, ⟨479, true, (259741/1000000)⟩, ⟨157, true, (5403/25000)⟩, ⟨278, true, (68739/250000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (209220669/504008000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (9254449242621/20080000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 39, 40, 42, 46, 47, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 95, [8, 51, 6, 0, 39], ⟨345, true, (13139/100000)⟩⟩, ⟨.polynomial 18, [26, 21, 25, 54, 34], ⟨36, true, (282771/1000000)⟩⟩, ⟨.polynomial 80, [67, 59, 66, 24, 14], ⟨27, true, (133949/1000000)⟩⟩, ⟨.polynomial 81, [68, 33, 67, 13, 15], ⟨17, true, (134309/1000000)⟩⟩, ⟨.polynomial 82, [69, 22, 68, 6, 16], ⟨78, true, (11081/50000)⟩⟩, ⟨.polynomial 83, [70, 14, 69, 34, 17], ⟨79, true, (28527/200000)⟩⟩, ⟨.polynomial 96, [13, 72, 26, 12, 59, 11, 34], ⟨156, true, (269179/1000000)⟩⟩, ⟨.polynomial 108, [60, 11, 21, 13, 7, 73, 35], ⟨568, true, (124463/1000000)⟩⟩]
def state72 : List Endpoint := [⟨568, true, (124463/1000000)⟩, ⟨156, true, (269179/1000000)⟩, ⟨79, true, (28527/200000)⟩, ⟨78, true, (11081/50000)⟩, ⟨17, true, (134309/1000000)⟩, ⟨27, true, (133949/1000000)⟩, ⟨36, true, (282771/1000000)⟩, ⟨345, true, (13139/100000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 84, [52, 34, 25, 74, 51, 73, 49], ⟨679, true, (10907/100000)⟩⟩, ⟨.polynomial 26, [16, 70, 29, 73, 62, 5, 42], ⟨37, true, (63861/250000)⟩⟩, ⟨.polynomial 85, [33, 66, 11, 7, 72, 41, 47], ⟨127, true, (26733/200000)⟩⟩, ⟨.polynomial 86, [58, 10, 60, 18, 21, 64, 38], ⟨146, true, (5571/31250)⟩⟩, ⟨.polynomial 30, [20, 59, 65, 8, 37, 64, 27], ⟨157, true, (108203/500000)⟩⟩, ⟨.polynomial 87, [11, 58, 74, 16, 3, 59, 51], ⟨367, true, (14079/125000)⟩⟩, ⟨.polynomial 101, [39, 59, 75, 33, 78, 60, 52], ⟨567, true, (4309/40000)⟩⟩, ⟨.polynomial 88, [73, 60, 64, 36, 37, 61, 49], ⟨267, true, (54979/500000)⟩⟩]
def state73 : List Endpoint := [⟨267, true, (54979/500000)⟩, ⟨567, true, (4309/40000)⟩, ⟨367, true, (14079/125000)⟩, ⟨157, true, (108203/500000)⟩, ⟨146, true, (5571/31250)⟩, ⟨127, true, (26733/200000)⟩, ⟨37, true, (63861/250000)⟩, ⟨679, true, (10907/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 89, [22, 60, 80, 27, 81, 8, 28], ⟨68, true, (108579/500000)⟩⟩, ⟨.polynomial 98, [59, 23, 33], ⟨34, false, (796207/1000000)⟩⟩, ⟨.polynomial 37, [60, 8, 82], ⟨357, false, (528051/1000000)⟩⟩, ⟨.polynomial 102, [85, 59, 32], ⟨45, false, (56469/100000)⟩⟩, ⟨.polynomial 39, [85, 16, 30], ⟨14, true, (401121/1000000)⟩⟩, ⟨.polynomial 41, [85, 82, 6], ⟨56, true, (11749/40000)⟩⟩, ⟨.polynomial 44, [80, 6, 71], ⟨247, true, (147979/500000)⟩⟩, ⟨.polynomial 106, [12, 7, 70], ⟨126, true, (336623/1000000)⟩⟩]
def state74 : List Endpoint := [⟨126, true, (336623/1000000)⟩, ⟨247, true, (147979/500000)⟩, ⟨56, true, (11749/40000)⟩, ⟨14, true, (401121/1000000)⟩, ⟨45, false, (56469/100000)⟩, ⟨357, false, (528051/1000000)⟩, ⟨34, false, (796207/1000000)⟩, ⟨68, true, (108579/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨126, true, (336623/1000000)⟩, ⟨247, true, (147979/500000)⟩, ⟨56, true, (11749/40000)⟩, ⟨14, true, (401121/1000000)⟩, ⟨45, false, (56469/100000)⟩, ⟨357, false, (528051/1000000)⟩, ⟨34, false, (796207/1000000)⟩, ⟨68, true, (108579/500000)⟩, ⟨267, true, (54979/500000)⟩, ⟨567, true, (4309/40000)⟩, ⟨367, true, (14079/125000)⟩, ⟨157, true, (108203/500000)⟩, ⟨146, true, (5571/31250)⟩, ⟨127, true, (26733/200000)⟩, ⟨679, true, (10907/100000)⟩, ⟨568, true, (124463/1000000)⟩, ⟨156, true, (269179/1000000)⟩, ⟨79, true, (28527/200000)⟩, ⟨78, true, (11081/50000)⟩, ⟨17, true, (134309/1000000)⟩, ⟨36, true, (282771/1000000)⟩, ⟨345, true, (13139/100000)⟩, ⟨189, true, (372527/1000000)⟩, ⟨478, true, (318739/1000000)⟩, ⟨138, true, (373729/1000000)⟩, ⟨45, true, (186629/500000)⟩, ⟨135, true, (707349/1000000)⟩, ⟨147, true, (43453/250000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 30, 31, 34, 56, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 92, [45, 10, 9], ⟨357, true, (313357/1000000)⟩⟩, ⟨.polynomial 50, [45, 11, 40], ⟨136, true, (37329/125000)⟩⟩, ⟨.polynomial 99, [18, 17, 40], ⟨158, true, (243321/500000)⟩⟩, ⟨.polynomial 100, [12, 18, 39], ⟨578, true, (81297/250000)⟩⟩, ⟨.polynomial 53, [40, 18, 39], ⟨789, true, (29507/100000)⟩⟩, ⟨.polynomial 103, [8, 9], ⟨15, true, (22463/125000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (22463/125000)⟩⟩, ⟨.polynomial 59, [28], ⟨135, false, (86861/100000)⟩⟩]
def state75 : List Endpoint := [⟨135, false, (86861/100000)⟩, ⟨13, true, (22463/125000)⟩, ⟨15, true, (22463/125000)⟩, ⟨789, true, (29507/100000)⟩, ⟨578, true, (81297/250000)⟩, ⟨158, true, (243321/500000)⟩, ⟨136, true, (37329/125000)⟩, ⟨357, true, (313357/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 59, [34], ⟨345, false, (292651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [43, 54, 11, 29, 2, 1], ⟨136, false, (466297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [43, 25, 17, 12, 62, 50, 32], ⟨169, true, (186673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [42, 6, 28, 29, 36, 54, 53], ⟨457, true, (46837/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 24, 12, 60, 61, 58, 36], ⟨368, true, (61393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [43, 40, 26, 14, 62, 59, 37], ⟨378, true, (187791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [6, 25, 58, 13, 5, 42], ⟨457, false, (33739/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [20, 24, 25, 60, 61, 58, 38], ⟨468, true, (132757/1000000)⟩⟩]
def state76 : List Endpoint := [⟨468, true, (132757/1000000)⟩, ⟨457, false, (33739/125000)⟩, ⟨378, true, (187791/1000000)⟩, ⟨368, true, (61393/500000)⟩, ⟨457, true, (46837/250000)⟩, ⟨169, true, (186673/1000000)⟩, ⟨136, false, (466297/1000000)⟩, ⟨345, false, (292651/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 55, 26, 60, 63, 28], ⟨147, true, (173969/1000000)⟩⟩, ⟨.polynomial 0, [68, 27], ⟨35, true, (356241/500000)⟩⟩, ⟨.polynomial 60, [59, 32], ⟨249, true, (17723/25000)⟩⟩, ⟨.polynomial 61, [27, 55], ⟨289, true, (44363/62500)⟩⟩, ⟨.polynomial 62, [29, 59], ⟨135, true, (28303/40000)⟩⟩, ⟨.polynomial 63, [76, 75, 9], ⟨45, true, (93337/250000)⟩⟩, ⟨.polynomial 93, [77, 41, 5], ⟨14, true, (200639/500000)⟩⟩, ⟨.polynomial 107, [79, 30, 7], ⟨48, true, (88583/200000)⟩⟩]
def state77 : List Endpoint := [⟨48, true, (88583/200000)⟩, ⟨14, true, (200639/500000)⟩, ⟨45, true, (93337/250000)⟩, ⟨135, true, (28303/40000)⟩, ⟨289, true, (44363/62500)⟩, ⟨249, true, (17723/25000)⟩, ⟨35, true, (356241/500000)⟩, ⟨147, true, (173969/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨48, true, (88583/200000)⟩, ⟨14, true, (200639/500000)⟩, ⟨45, true, (93337/250000)⟩, ⟨135, true, (28303/40000)⟩, ⟨289, true, (44363/62500)⟩, ⟨249, true, (17723/25000)⟩, ⟨35, true, (356241/500000)⟩, ⟨147, true, (173969/1000000)⟩, ⟨468, true, (132757/1000000)⟩, ⟨457, false, (33739/125000)⟩, ⟨378, true, (187791/1000000)⟩, ⟨368, true, (61393/500000)⟩, ⟨169, true, (186673/1000000)⟩, ⟨578, true, (81297/250000)⟩, ⟨158, true, (243321/500000)⟩, ⟨136, true, (37329/125000)⟩, ⟨56, true, (11749/40000)⟩, ⟨34, false, (796207/1000000)⟩, ⟨157, true, (108203/500000)⟩, ⟨345, true, (13139/100000)⟩, ⟨134, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 20, 21, 22, 26, 30, 35, 45, 53, 56, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 70, [30, 10, 25], ⟨138, true, (373791/1000000)⟩⟩, ⟨.polynomial 71, [30, 9, 25], ⟨478, true, (318757/1000000)⟩⟩, ⟨.polynomial 73, [28, 14, 25], ⟨189, true, (372673/1000000)⟩⟩, ⟨.polynomial 12, [22, 2, 35, 6, 23], ⟨358, true, (131109/1000000)⟩⟩, ⟨.polynomial 81, [43, 22, 42, 11, 13], ⟨17, true, (67253/500000)⟩⟩, ⟨.polynomial 82, [44, 18, 43, 3, 14], ⟨78, true, (71/320)⟩⟩, ⟨.polynomial 96, [9, 46, 21, 8, 37, 7, 23], ⟨156, true, (269549/1000000)⟩⟩, ⟨.polynomial 108, [38, 7, 18, 9, 3, 47, 24], ⟨568, true, (124623/1000000)⟩⟩]
def state78 : List Endpoint := [⟨568, true, (124623/1000000)⟩, ⟨156, true, (269549/1000000)⟩, ⟨78, true, (71/320)⟩, ⟨17, true, (67253/500000)⟩, ⟨358, true, (131109/1000000)⟩, ⟨189, true, (372673/1000000)⟩, ⟨478, true, (318757/1000000)⟩, ⟨138, true, (373791/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 101, [24, 33, 43, 22, 46, 34, 29], ⟨567, true, (107867/1000000)⟩⟩, ⟨.polynomial 89, [11, 33, 47, 17, 48, 1, 18], ⟨68, true, (217321/1000000)⟩⟩, ⟨.polynomial 40, [50, 0, 18], ⟨48, true, (221539/500000)⟩⟩, ⟨.polynomial 41, [49, 46, 2], ⟨56, true, (293867/1000000)⟩⟩, ⟨.polynomial 90, [7, 6, 37], ⟨18, true, (449381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [35, 5, 3, 1, 49, 41, 10], ⟨169, true, (186767/1000000)⟩⟩]
def state79 : List Endpoint := [⟨169, true, (186767/1000000)⟩, ⟨18, true, (449381/1000000)⟩, ⟨56, true, (293867/1000000)⟩, ⟨48, true, (221539/500000)⟩, ⟨68, true, (217321/1000000)⟩, ⟨567, true, (107867/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-356241/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-221539/500000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-449381/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-44363/62500),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-17723/25000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-28303/40000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-269549/1000000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-293867/1000000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor18 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-372673/1000000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-186767/1000000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (1,7,8,9) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
def factor23 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (356241/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((356241/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (221539/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((221539/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (449381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((449381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (44363/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((44363/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (17723/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((17723/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (28303/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((28303/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (269549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((269549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (293867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((293867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (372673/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((372673/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (186767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((186767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have hr := quad_cost_clause p.domain hs (1,7,8,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(417393/1000000)), ((31/251),(400411/1000000)), ((338291/500000),(220/251)), ((338291/500000),(220/251)), ((338291/500000),(871457/1000000)), ((338291/500000),(220/251)), ((122763/200000),(362979/500000)), ((1026577/2000000),(29409/50000)), ((43301/200000),(478947/1000000)), ((91727/250000),(666517/1000000)), ((430651/500000),1), ((31/251),(199019/500000)), ((31/251),(375593/1000000)), ((10537/12500),1)]

def box0 : Box := [((31/251),(213557/500000)), ((31/251),(208851/500000)), ((588961/1000000),(220/251)), ((566583/1000000),(220/251)), ((23177/40000),(220/251)), ((286443/500000),(220/251)), ((115879/250000),(156699/200000)), ((1026577/2000000),(343373/500000)), ((43301/200000),(134121/250000)), ((172101/500000),(344091/500000)), ((833313/1000000),1), ((31/251),(433417/1000000)), ((31/251),(419269/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(588961/1000000)⟩, ⟨1,3,true,(566583/1000000)⟩, ⟨1,11,false,(433417/1000000)⟩, ⟨2,0,false,(213557/500000)⟩, ⟨2,5,true,(286443/500000)⟩, ⟨3,1,false,(208851/500000)⟩, ⟨3,10,true,(833313/1000000)⟩, ⟨4,12,false,(419269/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(213557/500000)), ((31/251),(208851/500000)), ((588961/1000000),(220/251)), ((3279/5000),(220/251)), ((581637/1000000),(220/251)), ((286443/500000),(220/251)), ((593933/1000000),(753993/1000000)), ((1026577/2000000),(684799/1000000)), ((43301/200000),(134121/250000)), ((174957/500000),(343783/500000)), ((833313/1000000),1), ((31/251),(433417/1000000)), ((31/251),(419269/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(141659/250000)⟩, ⟨6,4,true,(581637/1000000)⟩, ⟨7,7,false,(684799/1000000)⟩, ⟨8,9,true,(174957/500000)⟩, ⟨9,6,true,(593933/1000000)⟩, ⟨10,3,true,(3279/5000)⟩, ⟨11,9,false,(343783/500000)⟩, ⟨12,6,false,(753993/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(213557/500000)), ((31/251),(80429/200000)), ((3279/5000),(220/251)), ((3279/5000),(220/251)), ((3279/5000),(220/251)), ((3279/5000),(220/251)), ((593933/1000000),(753993/1000000)), ((1026577/2000000),(624939/1000000)), ((43301/200000),(253491/500000)), ((174957/500000),(343783/500000)), ((833313/1000000),1), ((31/251),(401783/1000000)), ((31/251),(419269/1000000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(669449/1000000)⟩, ⟨13,5,true,(3279/5000)⟩, ⟨14,8,false,(253491/500000)⟩, ⟨15,4,true,(3279/5000)⟩, ⟨16,7,false,(624939/1000000)⟩, ⟨17,2,true,(3279/5000)⟩, ⟨18,11,false,(401783/1000000)⟩, ⟨3,1,false,(80429/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(213557/500000)), ((31/251),(80429/200000)), ((3279/5000),(220/251)), ((166187/250000),(220/251)), ((3279/5000),(220/251)), ((3279/5000),(220/251)), ((122321/200000),(753993/1000000)), ((1026577/2000000),(624939/1000000)), ((43301/200000),(253491/500000)), ((358773/1000000),(680717/1000000)), ((833313/1000000),1), ((31/251),(401783/1000000)), ((31/251),(379033/1000000)), ((831863/1000000),1)]
def cutGroup3 : List Cut := [⟨4,12,false,(379033/1000000)⟩, ⟨19,13,true,(165343/200000)⟩, ⟨20,13,true,(831863/1000000)⟩, ⟨8,9,true,(358773/1000000)⟩, ⟨21,9,false,(680919/1000000)⟩, ⟨9,6,true,(122321/200000)⟩, ⟨10,3,true,(166187/250000)⟩, ⟨11,9,false,(680717/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(213557/500000)), ((31/251),(80429/200000)), ((166187/250000),(220/251)), ((166187/250000),(220/251)), ((166187/250000),(220/251)), ((166187/250000),(220/251)), ((122321/200000),(728793/1000000)), ((1026577/2000000),(299613/500000)), ((43301/200000),(240891/500000)), ((358773/1000000),(336691/500000)), ((171193/200000),1), ((31/251),(401783/1000000)), ((31/251),(379033/1000000)), ((831863/1000000),1)]
def cutGroup4 : List Cut := [⟨12,6,false,(728793/1000000)⟩, ⟨12,10,true,(171193/200000)⟩, ⟨13,5,true,(166187/250000)⟩, ⟨14,8,false,(240891/500000)⟩, ⟨15,4,true,(166187/250000)⟩, ⟨16,7,false,(299613/500000)⟩, ⟨22,9,false,(336691/500000)⟩, ⟨17,2,true,(166187/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(417393/1000000)), ((31/251),(400411/1000000)), ((166187/250000),(220/251)), ((166187/250000),(220/251)), ((166187/250000),(220/251)), ((166187/250000),(220/251)), ((122321/200000),(728793/1000000)), ((1026577/2000000),(299613/500000)), ((43301/200000),(240891/500000)), ((91727/250000),(666517/1000000)), ((171193/200000),1), ((31/251),(199019/500000)), ((31/251),(375593/1000000)), ((10537/12500),1)]
def cutGroup5 : List Cut := [⟨18,11,false,(199019/500000)⟩, ⟨23,0,false,(417393/1000000)⟩, ⟨3,1,false,(400411/1000000)⟩, ⟨4,12,false,(375593/1000000)⟩, ⟨19,13,true,(417067/500000)⟩, ⟨20,13,true,(10537/12500)⟩, ⟨8,9,true,(91727/250000)⟩, ⟨21,9,false,(666517/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(417393/1000000)), ((31/251),(400411/1000000)), ((166187/250000),(220/251)), ((338291/500000),(220/251)), ((338291/500000),(871457/1000000)), ((338291/500000),(220/251)), ((122763/200000),(362979/500000)), ((1026577/2000000),(299613/500000)), ((43301/200000),(478947/1000000)), ((91727/250000),(666517/1000000)), ((430651/500000),1), ((31/251),(199019/500000)), ((31/251),(375593/1000000)), ((10537/12500),1)]
def cutGroup6 : List Cut := [⟨9,6,true,(122763/200000)⟩, ⟨10,3,true,(338291/500000)⟩, ⟨12,6,false,(362979/500000)⟩, ⟨12,10,true,(430651/500000)⟩, ⟨13,5,true,(338291/500000)⟩, ⟨14,8,false,(478947/1000000)⟩, ⟨15,4,true,(338291/500000)⟩, ⟨16,4,false,(871457/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨16,7,false,(29409/50000)⟩, ⟨17,2,true,(338291/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-80270813369/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2315117107543/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-98536503207/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((12094622260031/251000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-31660321/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-699823333403/2000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((895976550953/62750000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-42795989307/400000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-192629829833/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3243528154573/25100000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-39527/200000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10079338749/100000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-92976412489/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5144499369/156875000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-18056973963/100000000000))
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31518869529069/62750000000000))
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

def seeds : List Endpoint := [⟨189, false, (66659260122313/125500000000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨468, false, (14597793/50200000)⟩, ⟨146, false, (182329173/502000000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨368, false, (107605825193/500000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨135, false, (109572301056737/125500000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31518869529069/62750000000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (31518869529069/62750000000000)⟩, ⟨36, false, (15653989399/31500500000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨34, false, (51647734933/63001000000)⟩, ⟨26, false, (371394780951/1000000000000)⟩, ⟨24, false, (150906747120727/251000000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (90591970209/500000000000)⟩, ⟨569, true, (1140963603/10000000000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (129165010817/500000000000)⟩, ⟨489, true, (10870301463/62500000000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (300989/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (30804971763343/251000000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (15927698943263/125500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (74675760921707/787512500000000)⟩, ⟨126, true, (699823333403/2000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93426163761/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (47237687633/500000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (15617984667/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (66659260122313/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((66659260122313/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (592239559979/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((592239559979/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (203901430115061/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((203901430115061/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (4612222903/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((4612222903/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (14597793/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((14597793/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (182329173/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((182329173/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (177711237513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((177711237513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (107605825193/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((107605825193/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (2768716804769/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((2768716804769/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (109572301056737/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((109572301056737/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (30563001/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((30563001/125500000))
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
    cap_seed hs (2,1,8) false (25748566839/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25748566839/31500500000))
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
    cap_seed hs (2,4,5) true (31518869529069/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31518869529069/62750000000000))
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
    cap_seed hs (0,1,9) false (70987077/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((70987077/251000000))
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
    cap_seed hs (0,5,6) false (93517080263343/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((93517080263343/251000000000000))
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
    cap_seed hs (0,4,5) true (31518869529069/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((31518869529069/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (15653989399/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((15653989399/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (55180806917/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((55180806917/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51647734933/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51647734933/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (371394780951/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((371394780951/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (150906747120727/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((150906747120727/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (90591970209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-90591970209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,6,9) false (1140963603/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-1140963603/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (129165010817/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-129165010817/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,8,9) false (10870301463/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-10870301463/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (300989/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-300989/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (30804971763343/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-30804971763343/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (15927698943263/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-15927698943263/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (74675760921707/787512500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-74675760921707/787512500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (699823333403/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-699823333403/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (93426163761/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-93426163761/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,8) false (47237687633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
              [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-47237687633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (80270813369/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-80270813369/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (15617984667/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-15617984667/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(-1,[456, 167]), (1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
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
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 4 5 8 9
def clause : Clause := [[(-1,[458, 679]), (-1,[589, 467]), (1,[489, 567]), (-1,[459, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 4 5 7
def clause : Clause := [[(-1,[45, 789]), (1,[457, 89]), (-1,[57, 489]), (-1,[47, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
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
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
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
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,5,9,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [[(-1,[24, 57]), (-1,[25, 47]), (1,[27, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 5 4 1 6 7
def clause : Clause := [[(-1,[146, 57]), (-1,[167, 45]), (-1,[467, 15]), (1,[147, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 8 0 3 6 7
def clause : Clause := [[(-1,[36, 178]), (1,[367, 18]), (-1,[67, 138]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 5 0 1 8 9
def clause : Clause := [[(-1,[18, 459]), (-1,[189, 45]), (1,[89, 145]), (1,[19, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,6,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    signed_clause hs C82.terms (by
      have h := p.upper_area.2
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 81, 68], ⟨24, true, (6199/20000)⟩⟩, ⟨.polynomial 1, [85, 82, 57], ⟨34, true, (134203/250000)⟩⟩, ⟨.polynomial 2, [25, 82, 79], ⟨457, false, (316293/1000000)⟩⟩, ⟨.polynomial 3, [84, 76, 45], ⟨48, true, (11219/40000)⟩⟩, ⟨.polynomial 4, [24, 81, 78], ⟨567, false, (186579/1000000)⟩⟩, ⟨.polynomial 5, [45, 43, 39], ⟨158, true, (44433/100000)⟩⟩, ⟨.polynomial 6, [5, 67, 93, 72, 20], ⟨29, true, (3349/31250)⟩⟩, ⟨.polynomial 7, [65, 56, 62, 61, 18], ⟨358, true, (57017/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (57017/500000)⟩, ⟨29, true, (3349/31250)⟩, ⟨158, true, (44433/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨48, true, (11219/40000)⟩, ⟨457, false, (316293/1000000)⟩, ⟨34, true, (134203/250000)⟩, ⟨24, true, (6199/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 76, 89, 77, 36], ⟨146, true, (37627/250000)⟩⟩, ⟨.polynomial 9, [90, 75, 88, 77, 37], ⟨469, true, (37627/250000)⟩⟩, ⟨.polynomial 10, [88, 2, 86, 63, 35], ⟨568, true, (110013/1000000)⟩⟩, ⟨.polynomial 11, [82, 46, 73, 61, 19], ⟨127, true, (7071/62500)⟩⟩, ⟨.polynomial 12, [69, 51, 60, 58, 21], ⟨149, true, (113391/1000000)⟩⟩, ⟨.polynomial 13, [70, 48, 63, 4, 21], ⟨147, true, (89/500)⟩⟩, ⟨.polynomial 14, [68, 49, 64, 54, 22], ⟨157, true, (100363/500000)⟩⟩, ⟨.polynomial 15, [96, 80, 93, 83, 21], ⟨26, true, (7787/40000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (7787/40000)⟩, ⟨157, true, (100363/500000)⟩, ⟨147, true, (89/500)⟩, ⟨149, true, (113391/1000000)⟩, ⟨127, true, (7071/62500)⟩, ⟨568, true, (110013/1000000)⟩, ⟨469, true, (37627/250000)⟩, ⟨146, true, (37627/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [97, 81, 94, 84, 43], ⟨456, true, (93151/1000000)⟩⟩, ⟨.polynomial 16, [95, 48, 91, 6, 12], ⟨68, true, (96951/500000)⟩⟩, ⟨.polynomial 17, [86, 53, 80, 61, 23], ⟨267, true, (113409/1000000)⟩⟩, ⟨.polynomial 18, [70, 49, 66, 53, 26], ⟨169, true, (160753/1000000)⟩⟩, ⟨.polynomial 19, [3, 55, 63, 60, 15], ⟨146, true, (35039/200000)⟩⟩, ⟨.polynomial 20, [0, 51, 11, 55, 22], ⟨468, true, (10229/100000)⟩⟩, ⟨.polynomial 21, [62, 52, 59, 56, 23], ⟨568, true, (23393/200000)⟩⟩, ⟨.polynomial 22, [103, 87, 100, 90, 20], ⟨27, true, (109379/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (109379/1000000)⟩, ⟨568, true, (23393/200000)⟩, ⟨468, true, (10229/100000)⟩, ⟨146, true, (35039/200000)⟩, ⟨169, true, (160753/1000000)⟩, ⟨267, true, (113409/1000000)⟩, ⟨68, true, (96951/500000)⟩, ⟨456, true, (93151/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [101, 59, 98, 9, 19], ⟨17, true, (146407/1000000)⟩⟩, ⟨.polynomial 24, [18, 57, 100, 84, 41], ⟨129, true, (107749/1000000)⟩⟩, ⟨.polynomial 25, [19, 55, 98, 86, 38], ⟨79, true, (107749/1000000)⟩⟩, ⟨.polynomial 26, [102, 63, 99, 66, 27], ⟨59, true, (153237/1000000)⟩⟩, ⟨.polynomial 27, [94, 57, 88, 69, 40], ⟨479, true, (239363/1000000)⟩⟩, ⟨.polynomial 28, [80, 109, 64, 27, 79, 110, 51], ⟨367, true, (22449/200000)⟩⟩, ⟨.polynomial 29, [80, 26, 63, 28, 79, 110, 52], ⟨378, true, (677/5000)⟩⟩, ⟨.polynomial 30, [60, 99, 90, 74, 91, 9, 34], ⟨278, true, (68299/250000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (68299/250000)⟩, ⟨378, true, (677/5000)⟩, ⟨367, true, (22449/200000)⟩, ⟨479, true, (239363/1000000)⟩, ⟨59, true, (153237/1000000)⟩, ⟨79, true, (107749/1000000)⟩, ⟨129, true, (107749/1000000)⟩, ⟨17, true, (146407/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨278, true, (68299/250000)⟩, ⟨378, true, (677/5000)⟩, ⟨367, true, (22449/200000)⟩, ⟨479, true, (239363/1000000)⟩, ⟨59, true, (153237/1000000)⟩, ⟨79, true, (107749/1000000)⟩, ⟨129, true, (107749/1000000)⟩, ⟨17, true, (146407/1000000)⟩, ⟨27, true, (109379/1000000)⟩, ⟨568, true, (23393/200000)⟩, ⟨468, true, (10229/100000)⟩, ⟨169, true, (160753/1000000)⟩, ⟨267, true, (113409/1000000)⟩, ⟨68, true, (96951/500000)⟩, ⟨26, true, (7787/40000)⟩, ⟨147, true, (89/500)⟩, ⟨149, true, (113391/1000000)⟩, ⟨127, true, (7071/62500)⟩, ⟨158, true, (44433/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨468, false, (14597793/50200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨135, false, (109572301056737/125500000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (31518869529069/62750000000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨36, false, (15653989399/31500500000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨34, false, (51647734933/63001000000)⟩, ⟨24, false, (150906747120727/251000000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (90591970209/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (129165010817/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (300989/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (15927698943263/125500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 26, 27, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 75, 76, 77, 78, 79, 82, 84, 85, 86, 87, 89, 90, 92, 95, 96, 97, 98, 100, 101, 102, 104, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 119, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [83, 49, 60, 7, 78, 58, 39], ⟨157, true, (20949/100000)⟩⟩, ⟨.polynomial 32, [68, 47, 66, 19, 67, 48, 31], ⟨579, true, (2851/25000)⟩⟩, ⟨.polynomial 33, [18, 14, 8, 55, 71, 51, 33], ⟨679, true, (4987/50000)⟩⟩, ⟨.polynomial 34, [67, 52, 59, 5, 64, 56, 31], ⟨567, true, (102919/1000000)⟩⟩, ⟨.polynomial 35, [59, 1, 54, 57, 58, 49, 23], ⟨489, true, (186381/1000000)⟩⟩, ⟨.polynomial 36, [86, 48, 82, 0, 84, 55, 38], ⟨457, true, (127809/1000000)⟩⟩, ⟨.polynomial 37, [20, 86, 76], ⟨24, true, (15227/40000)⟩⟩, ⟨.polynomial 38, [15, 84, 74], ⟨25, true, (295379/1000000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (295379/1000000)⟩, ⟨24, true, (15227/40000)⟩, ⟨457, true, (127809/1000000)⟩, ⟨489, true, (186381/1000000)⟩, ⟨567, true, (102919/1000000)⟩, ⟨679, true, (4987/50000)⟩, ⟨579, true, (2851/25000)⟩, ⟨157, true, (20949/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [88, 45, 32], ⟨45, false, (45729/100000)⟩⟩, ⟨.polynomial 40, [88, 86, 3], ⟨45, true, (313809/1000000)⟩⟩, ⟨.polynomial 40, [1, 89, 87], ⟨457, false, (27129/100000)⟩⟩, ⟨.polynomial 41, [90, 18, 26], ⟨14, true, (417407/1000000)⟩⟩, ⟨.polynomial 42, [91, 17, 15], ⟨49, true, (27507/62500)⟩⟩, ⟨.polynomial 43, [90, 87, 9], ⟨56, true, (288919/1000000)⟩⟩, ⟨.polynomial 44, [88, 19, 11], ⟨69, true, (300489/1000000)⟩⟩, ⟨.polynomial 45, [85, 27, 68], ⟨247, true, (299409/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (299409/1000000)⟩, ⟨69, true, (300489/1000000)⟩, ⟨56, true, (288919/1000000)⟩, ⟨49, true, (27507/62500)⟩, ⟨14, true, (417407/1000000)⟩, ⟨457, false, (27129/100000)⟩, ⟨45, true, (313809/1000000)⟩, ⟨45, false, (45729/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [83, 81, 14], ⟨259, true, (7501/25000)⟩⟩, ⟨.polynomial 47, [75, 19, 66], ⟨136, true, (59649/200000)⟩⟩, ⟨.polynomial 48, [76, 19, 65], ⟨138, true, (1607/5000)⟩⟩, ⟨.polynomial 49, [72, 29, 64], ⟨478, true, (28829/100000)⟩⟩, ⟨.polynomial 50, [72, 29, 68], ⟨158, true, (93659/200000)⟩⟩, ⟨.polynomial 51, [69, 32, 65], ⟨189, true, (346753/1000000)⟩⟩, ⟨.polynomial 52, [67, 19, 66], ⟨789, true, (14287/50000)⟩⟩, ⟨.polynomial 53, [11, 14], ⟨15, true, (115411/500000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (115411/500000)⟩, ⟨789, true, (14287/50000)⟩, ⟨189, true, (346753/1000000)⟩, ⟨158, true, (93659/200000)⟩, ⟨478, true, (28829/100000)⟩, ⟨138, true, (1607/5000)⟩, ⟨136, true, (59649/200000)⟩, ⟨259, true, (7501/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [48, 47], ⟨458, false, (248289/1000000)⟩⟩, ⟨.polynomial 55, [88], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [66, 86, 12, 108, 66], ⟨36, false, (493953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [18, 21, 104, 106, 20, 19], ⟨27, true, (13749/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,9, true⟩, [19, 22, 105, 107, 15, 32], ⟨79, true, (12067/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [20, 23, 106, 108, 71, 61], ⟨247, false, (458831/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [21, 24, 107, 109, 70, 94], ⟨357, false, (246903/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, false⟩, [68, 27, 105, 108, 107, 44], ⟨78, true, (221631/1000000)⟩⟩]
def state7 : List Endpoint := [⟨78, true, (221631/1000000)⟩, ⟨357, false, (246903/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨79, true, (12067/100000)⟩, ⟨27, true, (13749/100000)⟩, ⟨36, false, (493953/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [68, 41, 45, 18, 107, 83, 10], ⟨169, true, (44161/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 77, 18, 46, 23, 88, 87], ⟨456, true, (29107/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 11, 5, 2, 24, 89, 88], ⟨457, true, (20623/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 50, 52, 19, 107, 97, 16], ⟨378, true, (171021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [67, 51, 53, 20, 19, 90, 87], ⟨579, true, (67523/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [7, 90, 49, 107, 108, 52], ⟨146, true, (22093/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [8, 91, 50, 108, 21, 92, 1], ⟨569, true, (71743/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [68, 16, 104, 39, 108, 34], ⟨479, true, (123011/500000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (123011/500000)⟩, ⟨569, true, (71743/500000)⟩, ⟨146, true, (22093/125000)⟩, ⟨579, true, (67523/500000)⟩, ⟨378, true, (171021/1000000)⟩, ⟨457, true, (20623/125000)⟩, ⟨456, true, (29107/250000)⟩, ⟨169, true, (44161/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (123011/500000)⟩, ⟨569, true, (71743/500000)⟩, ⟨146, true, (22093/125000)⟩, ⟨378, true, (171021/1000000)⟩, ⟨457, true, (20623/125000)⟩, ⟨456, true, (29107/250000)⟩, ⟨169, true, (44161/250000)⟩, ⟨78, true, (221631/1000000)⟩, ⟨357, false, (246903/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨79, true, (12067/100000)⟩, ⟨27, true, (13749/100000)⟩, ⟨36, false, (493953/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨15, true, (115411/500000)⟩, ⟨789, true, (14287/50000)⟩, ⟨158, true, (93659/200000)⟩, ⟨478, true, (28829/100000)⟩, ⟨136, true, (59649/200000)⟩, ⟨247, true, (299409/1000000)⟩, ⟨56, true, (288919/1000000)⟩, ⟨457, false, (27129/100000)⟩, ⟨45, false, (45729/100000)⟩, ⟨24, true, (15227/40000)⟩, ⟨567, true, (102919/1000000)⟩, ⟨679, true, (4987/50000)⟩, ⟨157, true, (20949/100000)⟩, ⟨278, true, (68299/250000)⟩, ⟨367, true, (22449/200000)⟩, ⟨17, true, (146407/1000000)⟩, ⟨267, true, (113409/1000000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨135, false, (109572301056737/125500000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨34, false, (51647734933/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (129165010817/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (300989/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15927698943263/125500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 29, 31, 33, 36, 37, 39, 40, 42, 47, 52, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 104, 105, 107, 108, 110, 112, 113, 114, 115, 116, 117, 119, 120, 122, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 25, 29, 64, 65, 60, 18], ⟨468, true, (129779/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [38, 56, 30, 63, 64, 57, 2], ⟨579, true, (147479/1000000)⟩⟩, ⟨.polynomial 56, [75, 31], ⟨35, true, (142419/200000)⟩⟩, ⟨.polynomial 57, [61, 29], ⟨249, true, (69959/100000)⟩⟩, ⟨.polynomial 58, [35, 56], ⟨289, true, (713259/1000000)⟩⟩, ⟨.polynomial 59, [30, 60], ⟨135, true, (702769/1000000)⟩⟩, ⟨.polynomial 60, [17, 82, 74], ⟨25, true, (32349/100000)⟩⟩, ⟨.polynomial 2, [84, 83, 11], ⟨45, true, (43873/125000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (43873/125000)⟩, ⟨25, true, (32349/100000)⟩, ⟨135, true, (702769/1000000)⟩, ⟨289, true, (713259/1000000)⟩, ⟨249, true, (69959/100000)⟩, ⟨35, true, (142419/200000)⟩, ⟨579, true, (147479/1000000)⟩, ⟨468, true, (129779/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 61, [85, 18, 8], ⟨49, true, (114923/250000)⟩⟩, ⟨.polynomial 62, [39, 16, 62], ⟨18, true, (230519/500000)⟩⟩, ⟨.polynomial 63, [78, 77, 8], ⟨259, true, (333479/1000000)⟩⟩, ⟨.polynomial 64, [75, 72, 12], ⟨359, true, (164743/500000)⟩⟩, ⟨.polynomial 65, [74, 15, 65], ⟨138, true, (357021/1000000)⟩⟩, ⟨.polynomial 66, [15, 12, 67], ⟨148, true, (399523/1000000)⟩⟩, ⟨.polynomial 67, [72, 13, 66], ⟨478, true, (315779/1000000)⟩⟩, ⟨.polynomial 68, [69, 21, 66], ⟨189, true, (90661/250000)⟩⟩]
def state10 : List Endpoint := [⟨189, true, (90661/250000)⟩, ⟨478, true, (315779/1000000)⟩, ⟨148, true, (399523/1000000)⟩, ⟨138, true, (357021/1000000)⟩, ⟨359, true, (164743/500000)⟩, ⟨259, true, (333479/1000000)⟩, ⟨18, true, (230519/500000)⟩, ⟨49, true, (114923/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 69, [40, 92, 9, 93, 39], ⟨27, true, (143207/1000000)⟩⟩, ⟨.polynomial 15, [95, 86, 38, 87, 53], ⟨26, true, (99933/500000)⟩⟩, ⟨.polynomial 19, [23, 73, 76, 75, 50], ⟨146, true, (186797/1000000)⟩⟩, ⟨.polynomial 21, [76, 70, 20, 73, 52], ⟨568, true, (25239/200000)⟩⟩, ⟨.polynomial 70, [97, 18, 96, 20, 42], ⟨79, true, (67447/500000)⟩⟩, ⟨.polynomial 23, [97, 76, 94, 48, 53], ⟨17, true, (6031/40000)⟩⟩, ⟨.polynomial 71, [74, 13, 38, 100, 73, 99, 70], ⟨679, true, (103553/1000000)⟩⟩, ⟨.polynomial 72, [4, 99, 78, 15, 81, 38, 70], ⟨147, true, (47963/250000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (47963/250000)⟩, ⟨679, true, (103553/1000000)⟩, ⟨17, true, (6031/40000)⟩, ⟨79, true, (67447/500000)⟩, ⟨568, true, (25239/200000)⟩, ⟨146, true, (186797/1000000)⟩, ⟨26, true, (99933/500000)⟩, ⟨27, true, (143207/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 73, [18, 97, 43, 100, 88, 2, 58], ⟨37, true, (263717/1000000)⟩⟩, ⟨.polynomial 74, [15, 92, 9, 8, 99, 53, 68], ⟨127, true, (34289/250000)⟩⟩, ⟨.polynomial 75, [81, 92, 84, 20, 2, 90, 34], ⟨146, true, (48097/250000)⟩⟩, ⟨.polynomial 30, [43, 97, 22, 85, 94, 26, 62], ⟨278, true, (143393/500000)⟩⟩, ⟨.polynomial 31, [25, 83, 92, 6, 49, 90, 40], ⟨157, true, (43371/200000)⟩⟩, ⟨.polynomial 76, [108, 82, 102, 16, 4, 83, 74], ⟨367, true, (58161/500000)⟩⟩, ⟨.polynomial 77, [51, 83, 103, 47, 106, 84, 75], ⟨567, true, (6563/62500)⟩⟩, ⟨.polynomial 78, [51, 15, 98, 17, 27, 84, 72], ⟨479, true, (51577/200000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (51577/200000)⟩, ⟨567, true, (6563/62500)⟩, ⟨367, true, (58161/500000)⟩, ⟨157, true, (43371/200000)⟩, ⟨278, true, (143393/500000)⟩, ⟨146, true, (48097/250000)⟩, ⟨127, true, (34289/250000)⟩, ⟨37, true, (263717/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨479, true, (51577/200000)⟩, ⟨567, true, (6563/62500)⟩, ⟨367, true, (58161/500000)⟩, ⟨157, true, (43371/200000)⟩, ⟨278, true, (143393/500000)⟩, ⟨146, true, (48097/250000)⟩, ⟨127, true, (34289/250000)⟩, ⟨147, true, (47963/250000)⟩, ⟨679, true, (103553/1000000)⟩, ⟨17, true, (6031/40000)⟩, ⟨79, true, (67447/500000)⟩, ⟨568, true, (25239/200000)⟩, ⟨26, true, (99933/500000)⟩, ⟨27, true, (143207/1000000)⟩, ⟨189, true, (90661/250000)⟩, ⟨478, true, (315779/1000000)⟩, ⟨138, true, (357021/1000000)⟩, ⟨359, true, (164743/500000)⟩, ⟨259, true, (333479/1000000)⟩, ⟨45, true, (43873/125000)⟩, ⟨135, true, (702769/1000000)⟩, ⟨289, true, (713259/1000000)⟩, ⟨579, true, (147479/1000000)⟩, ⟨468, true, (129779/1000000)⟩, ⟨457, true, (20623/125000)⟩, ⟨357, false, (246903/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨247, true, (299409/1000000)⟩, ⟨457, false, (27129/100000)⟩, ⟨45, false, (45729/100000)⟩, ⟨267, true, (113409/1000000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨135, false, (109572301056737/125500000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨34, false, (51647734933/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15927698943263/125500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 24, 26, 27, 30, 31, 36, 40, 41, 45, 46, 52, 54, 55, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 79, [19, 53, 75, 23, 76, 11, 30], ⟨68, true, (208069/1000000)⟩⟩, ⟨.polynomial 37, [13, 78, 70], ⟨24, true, (192933/500000)⟩⟩, ⟨.polynomial 38, [15, 77, 69], ⟨25, true, (329207/1000000)⟩⟩, ⟨.polynomial 41, [79, 12, 10], ⟨14, true, (435627/1000000)⟩⟩, ⟨.polynomial 80, [81, 3, 27], ⟨48, true, (6732/15625)⟩⟩, ⟨.polynomial 42, [81, 15, 5], ⟨49, true, (485779/1000000)⟩⟩, ⟨.polynomial 43, [81, 78, 7], ⟨56, true, (4547/15625)⟩⟩, ⟨.polynomial 81, [70, 9, 8], ⟨357, true, (31433/100000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (31433/100000)⟩, ⟨56, true, (4547/15625)⟩, ⟨49, true, (485779/1000000)⟩, ⟨48, true, (6732/15625)⟩, ⟨14, true, (435627/1000000)⟩, ⟨25, true, (329207/1000000)⟩, ⟨24, true, (192933/500000)⟩, ⟨68, true, (208069/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [70, 10, 64], ⟨136, true, (151161/500000)⟩⟩, ⟨.polynomial 52, [62, 17, 61], ⟨789, true, (289553/1000000)⟩⟩, ⟨.polynomial 53, [6, 41], ⟨15, true, (240897/1000000)⟩⟩, ⟨.polynomial 82, [31], ⟨345, false, (297231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [62, 75, 5, 90, 62], ⟨36, false, (61483/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [63, 76, 6, 91, 2, 33], ⟨156, true, (259073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [45, 38, 89, 90, 12, 11], ⟨27, true, (5817/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [46, 39, 90, 91, 10, 89], ⟨78, true, (114381/500000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (114381/500000)⟩, ⟨27, true, (5817/40000)⟩, ⟨156, true, (259073/1000000)⟩, ⟨36, false, (61483/125000)⟩, ⟨345, false, (297231/1000000)⟩, ⟨15, true, (240897/1000000)⟩, ⟨789, true, (289553/1000000)⟩, ⟨136, true, (151161/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 27, 15, 9, 89, 73, 30], ⟨169, true, (7301/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [61, 7, 27, 1, 36, 77, 76], ⟨457, true, (7129/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 25, 24, 47, 88, 82, 34], ⟨378, true, (183189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [45, 77, 51, 88, 37, 78, 41], ⟨569, true, (9549/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [59, 23, 82, 12, 8, 47], ⟨457, false, (67807/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [46, 22, 23, 84, 85, 81, 36], ⟨468, true, (33739/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [60, 78, 24, 84, 39, 79, 2], ⟨579, true, (77723/500000)⟩⟩, ⟨.polynomial 56, [95, 25], ⟨35, true, (179043/250000)⟩⟩]
def state15 : List Endpoint := [⟨35, true, (179043/250000)⟩, ⟨579, true, (77723/500000)⟩, ⟨468, true, (33739/250000)⟩, ⟨457, false, (67807/250000)⟩, ⟨569, true, (9549/62500)⟩, ⟨378, true, (183189/1000000)⟩, ⟨457, true, (7129/40000)⟩, ⟨169, true, (7301/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 57, [82, 32], ⟨249, true, (703403/1000000)⟩⟩, ⟨.polynomial 59, [26, 81], ⟨135, true, (352429/500000)⟩⟩, ⟨.polynomial 60, [11, 101, 93], ⟨25, true, (13257/40000)⟩⟩, ⟨.polynomial 2, [103, 102, 9], ⟨45, true, (14569/40000)⟩⟩, ⟨.polynomial 62, [37, 12, 82], ⟨18, true, (472537/1000000)⟩⟩, ⟨.polynomial 63, [96, 95, 6], ⟨259, true, (170723/500000)⟩⟩, ⟨.polynomial 64, [93, 91, 10], ⟨359, true, (10587/31250)⟩⟩, ⟨.polynomial 65, [93, 12, 85], ⟨138, true, (369189/1000000)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (369189/1000000)⟩, ⟨359, true, (10587/31250)⟩, ⟨259, true, (170723/500000)⟩, ⟨18, true, (472537/1000000)⟩, ⟨45, true, (14569/40000)⟩, ⟨25, true, (13257/40000)⟩, ⟨135, true, (352429/500000)⟩, ⟨249, true, (703403/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 66, [37, 10, 87], ⟨148, true, (52543/125000)⟩⟩, ⟨.polynomial 67, [91, 11, 86], ⟨478, true, (80239/250000)⟩⟩, ⟨.polynomial 5, [20, 45, 89], ⟨158, true, (119567/250000)⟩⟩, ⟨.polynomial 68, [90, 18, 87], ⟨189, true, (14741/40000)⟩⟩, ⟨.polynomial 69, [34, 111, 9, 112, 67], ⟨27, true, (36469/250000)⟩⟩, ⟨.polynomial 7, [102, 5, 101, 11, 78], ⟨358, true, (64123/500000)⟩⟩, ⟨.polynomial 83, [14, 98, 10, 0, 85], ⟨345, true, (129281/1000000)⟩⟩, ⟨.polynomial 84, [28, 102, 32, 13, 89], ⟨156, true, (259767/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (259767/1000000)⟩, ⟨345, true, (129281/1000000)⟩, ⟨358, true, (64123/500000)⟩, ⟨27, true, (36469/250000)⟩, ⟨189, true, (14741/40000)⟩, ⟨158, true, (119567/250000)⟩, ⟨478, true, (80239/250000)⟩, ⟨148, true, (52543/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, true, (259767/1000000)⟩, ⟨345, true, (129281/1000000)⟩, ⟨27, true, (36469/250000)⟩, ⟨189, true, (14741/40000)⟩, ⟨158, true, (119567/250000)⟩, ⟨478, true, (80239/250000)⟩, ⟨148, true, (52543/125000)⟩, ⟨138, true, (369189/1000000)⟩, ⟨359, true, (10587/31250)⟩, ⟨259, true, (170723/500000)⟩, ⟨18, true, (472537/1000000)⟩, ⟨45, true, (14569/40000)⟩, ⟨135, true, (352429/500000)⟩, ⟨249, true, (703403/1000000)⟩, ⟨35, true, (179043/250000)⟩, ⟨579, true, (77723/500000)⟩, ⟨468, true, (33739/250000)⟩, ⟨457, false, (67807/250000)⟩, ⟨569, true, (9549/62500)⟩, ⟨457, true, (7129/40000)⟩, ⟨36, false, (61483/125000)⟩, ⟨345, false, (297231/1000000)⟩, ⟨15, true, (240897/1000000)⟩, ⟨789, true, (289553/1000000)⟩, ⟨136, true, (151161/500000)⟩, ⟨56, true, (4547/15625)⟩, ⟨49, true, (485779/1000000)⟩, ⟨14, true, (435627/1000000)⟩, ⟨479, true, (51577/200000)⟩, ⟨157, true, (43371/200000)⟩, ⟨278, true, (143393/500000)⟩, ⟨146, true, (48097/250000)⟩, ⟨289, true, (713259/1000000)⟩, ⟨357, false, (246903/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨247, true, (299409/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨267, true, (113409/1000000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨34, false, (51647734933/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 27, 28, 29, 30, 31, 33, 34, 36, 40, 43, 44, 45, 61, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 15, [82, 73, 25, 74, 44], ⟨26, true, (200959/1000000)⟩⟩, ⟨.polynomial 21, [1, 59, 19, 62, 42], ⟨568, true, (64783/500000)⟩⟩, ⟨.polynomial 70, [83, 17, 82, 30, 19], ⟨79, true, (35431/250000)⟩⟩, ⟨.polynomial 23, [83, 65, 80, 32, 43], ⟨17, true, (77223/500000)⟩⟩, ⟨.polynomial 85, [16, 86, 28, 15, 73, 31, 61], ⟨156, true, (131849/500000)⟩⟩, ⟨.polynomial 71, [64, 31, 28, 87, 63, 86, 60], ⟨679, true, (21449/200000)⟩⟩, ⟨.polynomial 72, [37, 86, 68, 17, 70, 28, 60], ⟨147, true, (49767/250000)⟩⟩, ⟨.polynomial 73, [19, 84, 31, 87, 76, 3, 49], ⟨37, true, (26597/100000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (26597/100000)⟩, ⟨147, true, (49767/250000)⟩, ⟨679, true, (21449/200000)⟩, ⟨156, true, (131849/500000)⟩, ⟨17, true, (77223/500000)⟩, ⟨79, true, (35431/250000)⟩, ⟨568, true, (64783/500000)⟩, ⟨26, true, (200959/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 74, [18, 79, 11, 10, 86, 38, 58], ⟨127, true, (141901/1000000)⟩⟩, ⟨.polynomial 75, [71, 10, 73, 21, 2, 78, 42], ⟨146, true, (194587/1000000)⟩⟩, ⟨.polynomial 30, [33, 84, 42, 74, 81, 26, 53], ⟨278, true, (28907/100000)⟩⟩, ⟨.polynomial 31, [25, 73, 80, 7, 36, 79, 31], ⟨157, true, (54909/250000)⟩⟩, ⟨.polynomial 76, [95, 72, 89, 19, 4, 73, 64], ⟨367, true, (118103/1000000)⟩⟩, ⟨.polynomial 77, [38, 73, 90, 17, 93, 74, 65], ⟨567, true, (106497/1000000)⟩⟩, ⟨.polynomial 78, [51, 17, 85, 20, 27, 74, 62], ⟨479, true, (131421/500000)⟩⟩, ⟨.polynomial 79, [26, 74, 95, 31, 96, 13, 32], ⟨68, true, (215587/1000000)⟩⟩]
def state19 : List Endpoint := [⟨68, true, (215587/1000000)⟩, ⟨479, true, (131421/500000)⟩, ⟨567, true, (106497/1000000)⟩, ⟨367, true, (118103/1000000)⟩, ⟨157, true, (54909/250000)⟩, ⟨278, true, (28907/100000)⟩, ⟨146, true, (194587/1000000)⟩, ⟨127, true, (141901/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [15, 98, 90], ⟨24, true, (386959/1000000)⟩⟩, ⟨.polynomial 38, [19, 97, 89], ⟨25, true, (82969/250000)⟩⟩, ⟨.polynomial 86, [74, 29, 39], ⟨34, false, (404439/500000)⟩⟩, ⟨.polynomial 41, [100, 15, 12], ⟨14, true, (223257/500000)⟩⟩, ⟨.polynomial 80, [102, 4, 36], ⟨48, true, (443543/1000000)⟩⟩, ⟨.polynomial 42, [102, 18, 6], ⟨49, true, (248783/500000)⟩⟩, ⟨.polynomial 43, [102, 99, 8], ⟨56, true, (292497/1000000)⟩⟩, ⟨.polynomial 87, [14, 12, 83], ⟨128, true, (523971/1000000)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (523971/1000000)⟩, ⟨56, true, (292497/1000000)⟩, ⟨49, true, (248783/500000)⟩, ⟨48, true, (443543/1000000)⟩, ⟨14, true, (223257/500000)⟩, ⟨34, false, (404439/500000)⟩, ⟨25, true, (82969/250000)⟩, ⟨24, true, (386959/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 88, [71, 70, 31], ⟨148, false, (150167/200000)⟩⟩, ⟨.polynomial 81, [94, 12, 11], ⟨357, true, (397/1250)⟩⟩, ⟨.polynomial 47, [94, 13, 88], ⟨136, true, (304103/1000000)⟩⟩, ⟨.polynomial 50, [22, 25, 88], ⟨158, true, (60783/125000)⟩⟩, ⟨.polynomial 52, [87, 22, 86], ⟨789, true, (58649/200000)⟩⟩, ⟨.polynomial 53, [9, 67], ⟨15, true, (123459/500000)⟩⟩, ⟨.polynomial 82, [31], ⟨135, false, (870719/1000000)⟩⟩, ⟨.polynomial 82, [43], ⟨345, false, (147571/500000)⟩⟩]
def state21 : List Endpoint := [⟨345, false, (147571/500000)⟩, ⟨135, false, (870719/1000000)⟩, ⟨15, true, (123459/500000)⟩, ⟨789, true, (58649/200000)⟩, ⟨158, true, (60783/125000)⟩, ⟨136, true, (304103/1000000)⟩, ⟨357, true, (397/1250)⟩, ⟨148, false, (150167/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [88, 101, 9, 115, 88], ⟨36, false, (3923/8000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [71, 52, 113, 114, 16, 15], ⟨27, true, (14619/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [72, 53, 114, 115, 13, 113], ⟨78, true, (14459/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [73, 54, 115, 116, 91, 36], ⟨357, false, (19733/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [89, 34, 20, 13, 114, 99, 39], ⟨169, true, (92473/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [87, 8, 34, 2, 48, 103, 102], ⟨457, true, (91871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 31, 29, 75, 113, 108, 45], ⟨378, true, (37469/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [73, 103, 78, 113, 48, 104, 54], ⟨569, true, (78007/500000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (78007/500000)⟩, ⟨378, true, (37469/200000)⟩, ⟨457, true, (91871/500000)⟩, ⟨169, true, (92473/500000)⟩, ⟨357, false, (19733/40000)⟩, ⟨78, true, (14459/62500)⟩, ⟨27, true, (14619/100000)⟩, ⟨36, false, (3923/8000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨569, true, (78007/500000)⟩, ⟨378, true, (37469/200000)⟩, ⟨457, true, (91871/500000)⟩, ⟨169, true, (92473/500000)⟩, ⟨357, false, (19733/40000)⟩, ⟨78, true, (14459/62500)⟩, ⟨27, true, (14619/100000)⟩, ⟨36, false, (3923/8000)⟩, ⟨345, false, (147571/500000)⟩, ⟨135, false, (870719/1000000)⟩, ⟨15, true, (123459/500000)⟩, ⟨789, true, (58649/200000)⟩, ⟨158, true, (60783/125000)⟩, ⟨136, true, (304103/1000000)⟩, ⟨357, true, (397/1250)⟩, ⟨148, false, (150167/200000)⟩, ⟨128, true, (523971/1000000)⟩, ⟨56, true, (292497/1000000)⟩, ⟨49, true, (248783/500000)⟩, ⟨14, true, (223257/500000)⟩, ⟨34, false, (404439/500000)⟩, ⟨24, true, (386959/1000000)⟩, ⟨479, true, (131421/500000)⟩, ⟨567, true, (106497/1000000)⟩, ⟨367, true, (118103/1000000)⟩, ⟨157, true, (54909/250000)⟩, ⟨278, true, (28907/100000)⟩, ⟨146, true, (194587/1000000)⟩, ⟨679, true, (21449/200000)⟩, ⟨156, true, (131849/500000)⟩, ⟨17, true, (77223/500000)⟩, ⟨345, true, (129281/1000000)⟩, ⟨478, true, (80239/250000)⟩, ⟨359, true, (10587/31250)⟩, ⟨289, true, (713259/1000000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨247, true, (299409/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 34, 35, 36, 41, 45, 48, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [9, 25, 67, 14, 8, 36], ⟨457, false, (135289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [5, 24, 25, 69, 70, 66, 33], ⟨468, true, (135973/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [47, 63, 26, 69, 35, 64, 2], ⟨579, true, (79043/500000)⟩⟩, ⟨.polynomial 56, [79, 27], ⟨35, true, (717953/1000000)⟩⟩, ⟨.polynomial 57, [67, 32], ⟨249, true, (141419/200000)⟩⟩, ⟨.polynomial 59, [28, 66], ⟨135, true, (706347/1000000)⟩⟩, ⟨.polynomial 60, [12, 85, 77], ⟨25, true, (33219/100000)⟩⟩, ⟨.polynomial 2, [87, 86, 9], ⟨45, true, (184871/500000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (184871/500000)⟩, ⟨25, true, (33219/100000)⟩, ⟨135, true, (706347/1000000)⟩, ⟨249, true, (141419/200000)⟩, ⟨35, true, (717953/1000000)⟩, ⟨579, true, (79043/500000)⟩, ⟨468, true, (135973/1000000)⟩, ⟨457, false, (135289/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [38, 13, 67], ⟨18, true, (47879/100000)⟩⟩, ⟨.polynomial 63, [80, 79, 6], ⟨259, true, (172043/500000)⟩⟩, ⟨.polynomial 64, [78, 76, 10], ⟨359, true, (171007/500000)⟩⟩, ⟨.polynomial 65, [78, 12, 70], ⟨138, true, (74669/200000)⟩⟩, ⟨.polynomial 66, [39, 10, 72], ⟨148, true, (10589/25000)⟩⟩, ⟨.polynomial 67, [76, 11, 71], ⟨478, true, (321973/1000000)⟩⟩, ⟨.polynomial 68, [74, 17, 71], ⟨189, true, (185473/500000)⟩⟩, ⟨.polynomial 69, [36, 94, 8, 95, 54], ⟨27, true, (73127/500000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (73127/500000)⟩, ⟨189, true, (185473/500000)⟩, ⟨478, true, (321973/1000000)⟩, ⟨148, true, (10589/25000)⟩, ⟨138, true, (74669/200000)⟩, ⟨359, true, (171007/500000)⟩, ⟨259, true, (172043/500000)⟩, ⟨18, true, (47879/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [47, 4, 85, 10, 63], ⟨358, true, (65007/500000)⟩⟩, ⟨.polynomial 83, [13, 82, 9, 0, 70], ⟨345, true, (131023/1000000)⟩⟩, ⟨.polynomial 15, [99, 90, 35, 91, 62], ⟨26, true, (100869/500000)⟩⟩, ⟨.polynomial 21, [48, 76, 19, 79, 60], ⟨568, true, (26363/200000)⟩⟩, ⟨.polynomial 70, [100, 17, 99, 42, 19], ⟨79, true, (36169/250000)⟩⟩, ⟨.polynomial 23, [100, 82, 97, 46, 61], ⟨17, true, (19479/125000)⟩⟩, ⟨.polynomial 85, [16, 103, 35, 14, 90, 41, 42], ⟨156, true, (67889/250000)⟩⟩, ⟨.polynomial 71, [81, 41, 34, 104, 80, 103, 78], ⟨679, true, (109157/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (109157/1000000)⟩, ⟨156, true, (67889/250000)⟩, ⟨17, true, (19479/125000)⟩, ⟨79, true, (36169/250000)⟩, ⟨568, true, (26363/200000)⟩, ⟨26, true, (100869/500000)⟩, ⟨345, true, (131023/1000000)⟩, ⟨358, true, (65007/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [51, 103, 85, 16, 87, 34, 78], ⟨147, true, (202497/1000000)⟩⟩, ⟨.polynomial 73, [19, 101, 38, 104, 93, 3, 67], ⟨37, true, (66759/250000)⟩⟩, ⟨.polynomial 74, [17, 96, 11, 10, 103, 52, 76], ⟨127, true, (14337/100000)⟩⟩, ⟨.polynomial 75, [88, 9, 90, 21, 2, 95, 31], ⟨146, true, (3063/15625)⟩⟩, ⟨.polynomial 89, [19, 92, 13, 20, 79, 65, 78], ⟨145, true, (127167/1000000)⟩⟩, ⟨.polynomial 30, [40, 102, 63, 92, 99, 27, 72], ⟨278, true, (145133/500000)⟩⟩, ⟨.polynomial 31, [26, 91, 98, 8, 47, 97, 37], ⟨157, true, (110593/500000)⟩⟩, ⟨.polynomial 76, [113, 90, 107, 19, 5, 91, 83], ⟨367, true, (29687/250000)⟩⟩]
def state26 : List Endpoint := [⟨367, true, (29687/250000)⟩, ⟨157, true, (110593/500000)⟩, ⟨278, true, (145133/500000)⟩, ⟨145, true, (127167/1000000)⟩, ⟨146, true, (3063/15625)⟩, ⟨127, true, (14337/100000)⟩, ⟨37, true, (66759/250000)⟩, ⟨147, true, (202497/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨367, true, (29687/250000)⟩, ⟨157, true, (110593/500000)⟩, ⟨278, true, (145133/500000)⟩, ⟨145, true, (127167/1000000)⟩, ⟨146, true, (3063/15625)⟩, ⟨127, true, (14337/100000)⟩, ⟨147, true, (202497/1000000)⟩, ⟨679, true, (109157/1000000)⟩, ⟨156, true, (67889/250000)⟩, ⟨17, true, (19479/125000)⟩, ⟨79, true, (36169/250000)⟩, ⟨568, true, (26363/200000)⟩, ⟨26, true, (100869/500000)⟩, ⟨345, true, (131023/1000000)⟩, ⟨27, true, (73127/500000)⟩, ⟨189, true, (185473/500000)⟩, ⟨478, true, (321973/1000000)⟩, ⟨148, true, (10589/25000)⟩, ⟨138, true, (74669/200000)⟩, ⟨359, true, (171007/500000)⟩, ⟨259, true, (172043/500000)⟩, ⟨45, true, (184871/500000)⟩, ⟨135, true, (706347/1000000)⟩, ⟨249, true, (141419/200000)⟩, ⟨579, true, (79043/500000)⟩, ⟨468, true, (135973/1000000)⟩, ⟨457, false, (135289/500000)⟩, ⟨457, true, (91871/500000)⟩, ⟨345, false, (147571/500000)⟩, ⟨158, true, (60783/125000)⟩, ⟨148, false, (150167/200000)⟩, ⟨128, true, (523971/1000000)⟩, ⟨56, true, (292497/1000000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨247, true, (299409/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 34, 40, 44, 47, 48, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 77, [32, 57, 74, 29, 77, 58, 50], ⟨567, true, (107669/1000000)⟩⟩, ⟨.polynomial 90, [72, 58, 62, 32, 37, 59, 31], ⟨267, true, (3547/31250)⟩⟩, ⟨.polynomial 78, [38, 17, 70, 19, 25, 59, 48], ⟨479, true, (52903/200000)⟩⟩, ⟨.polynomial 79, [24, 59, 80, 28, 81, 14, 29], ⟨68, true, (54781/250000)⟩⟩, ⟨.polynomial 37, [16, 83, 75], ⟨24, true, (193869/500000)⟩⟩, ⟨.polynomial 38, [19, 82, 74], ⟨25, true, (166127/500000)⟩⟩, ⟨.polynomial 86, [60, 27, 34], ⟨34, false, (100159/125000)⟩⟩, ⟨.polynomial 41, [85, 16, 13], ⟨14, true, (451329/1000000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (451329/1000000)⟩, ⟨34, false, (100159/125000)⟩, ⟨25, true, (166127/500000)⟩, ⟨24, true, (193869/500000)⟩, ⟨68, true, (54781/250000)⟩, ⟨479, true, (52903/200000)⟩, ⟨267, true, (3547/31250)⟩, ⟨567, true, (107669/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 80, [87, 4, 33], ⟨48, true, (448097/1000000)⟩⟩, ⟨.polynomial 42, [87, 19, 6], ⟨49, true, (502191/1000000)⟩⟩, ⟨.polynomial 43, [87, 84, 9], ⟨56, true, (293669/1000000)⟩⟩, ⟨.polynomial 44, [85, 21, 18], ⟨69, true, (346833/1000000)⟩⟩, ⟨.polynomial 45, [83, 10, 73], ⟨247, true, (18719/62500)⟩⟩, ⟨.polynomial 87, [18, 15, 70], ⟨128, true, (131659/250000)⟩⟩, ⟨.polynomial 88, [59, 58, 32], ⟨148, false, (746679/1000000)⟩⟩, ⟨.polynomial 81, [81, 15, 14], ⟨357, true, (319417/1000000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (319417/1000000)⟩, ⟨148, false, (746679/1000000)⟩, ⟨128, true, (131659/250000)⟩, ⟨247, true, (18719/62500)⟩, ⟨69, true, (346833/1000000)⟩, ⟨56, true, (293669/1000000)⟩, ⟨49, true, (502191/1000000)⟩, ⟨48, true, (448097/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [81, 16, 75], ⟨136, true, (76187/250000)⟩⟩, ⟨.polynomial 50, [25, 28, 75], ⟨158, true, (496371/1000000)⟩⟩, ⟨.polynomial 52, [74, 25, 73], ⟨789, true, (295157/1000000)⟩⟩, ⟨.polynomial 53, [11, 56], ⟨15, true, (12479/50000)⟩⟩, ⟨.polynomial 55, [23], ⟨134, false, (872833/1000000)⟩⟩, ⟨.polynomial 82, [34], ⟨135, false, (868977/1000000)⟩⟩, ⟨.polynomial 82, [44], ⟨345, false, (293653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [77, 89, 12, 103, 77], ⟨36, false, (489203/1000000)⟩⟩]
def state29 : List Endpoint := [⟨36, false, (489203/1000000)⟩, ⟨345, false, (293653/1000000)⟩, ⟨135, false, (868977/1000000)⟩, ⟨134, false, (872833/1000000)⟩, ⟨15, true, (12479/50000)⟩, ⟨789, true, (295157/1000000)⟩, ⟨158, true, (496371/1000000)⟩, ⟨136, true, (76187/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [61, 51, 101, 102, 19, 18], ⟨27, true, (73213/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [62, 52, 102, 103, 16, 101], ⟨78, true, (23227/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [63, 53, 103, 104, 80, 39], ⟨357, false, (49297/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [78, 38, 23, 16, 102, 87, 42], ⟨169, true, (1489/8000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [76, 83, 16, 24, 49, 91, 90], ⟨456, true, (122363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 10, 39, 3, 50, 92, 91], ⟨457, true, (11637/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 36, 35, 17, 102, 97, 48], ⟨378, true, (37759/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [64, 92, 29, 102, 51, 93, 55], ⟨569, true, (39271/250000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (39271/250000)⟩, ⟨378, true, (37759/200000)⟩, ⟨457, true, (11637/62500)⟩, ⟨456, true, (122363/1000000)⟩, ⟨169, true, (1489/8000)⟩, ⟨357, false, (49297/100000)⟩, ⟨78, true, (23227/100000)⟩, ⟨27, true, (73213/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 33, 97, 16, 9, 66], ⟨457, false, (270109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [6, 32, 33, 99, 100, 96, 49], ⟨468, true, (34049/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [77, 93, 34, 99, 53, 94, 2], ⟨579, true, (158993/1000000)⟩⟩, ⟨.polynomial 56, [109, 35], ⟨35, true, (359299/500000)⟩⟩, ⟨.polynomial 57, [97, 43], ⟨249, true, (709007/1000000)⟩⟩, ⟨.polynomial 58, [35, 93], ⟨289, true, (356677/500000)⟩⟩, ⟨.polynomial 59, [37, 97], ⟨135, true, (707519/1000000)⟩⟩, ⟨.polynomial 60, [14, 116, 108], ⟨25, true, (166213/500000)⟩⟩]
def state31 : List Endpoint := [⟨25, true, (166213/500000)⟩, ⟨135, true, (707519/1000000)⟩, ⟨289, true, (356677/500000)⟩, ⟨249, true, (709007/1000000)⟩, ⟨35, true, (359299/500000)⟩, ⟨579, true, (158993/1000000)⟩, ⟨468, true, (34049/250000)⟩, ⟨457, false, (270109/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨25, true, (166213/500000)⟩, ⟨135, true, (707519/1000000)⟩, ⟨289, true, (356677/500000)⟩, ⟨249, true, (709007/1000000)⟩, ⟨35, true, (359299/500000)⟩, ⟨579, true, (158993/1000000)⟩, ⟨468, true, (34049/250000)⟩, ⟨457, false, (270109/1000000)⟩, ⟨569, true, (39271/250000)⟩, ⟨378, true, (37759/200000)⟩, ⟨457, true, (11637/62500)⟩, ⟨456, true, (122363/1000000)⟩, ⟨169, true, (1489/8000)⟩, ⟨357, false, (49297/100000)⟩, ⟨78, true, (23227/100000)⟩, ⟨36, false, (489203/1000000)⟩, ⟨345, false, (293653/1000000)⟩, ⟨134, false, (872833/1000000)⟩, ⟨15, true, (12479/50000)⟩, ⟨789, true, (295157/1000000)⟩, ⟨158, true, (496371/1000000)⟩, ⟨136, true, (76187/250000)⟩, ⟨148, false, (746679/1000000)⟩, ⟨128, true, (131659/250000)⟩, ⟨247, true, (18719/62500)⟩, ⟨56, true, (293669/1000000)⟩, ⟨49, true, (502191/1000000)⟩, ⟨14, true, (451329/1000000)⟩, ⟨34, false, (100159/125000)⟩, ⟨24, true, (193869/500000)⟩, ⟨479, true, (52903/200000)⟩, ⟨157, true, (110593/500000)⟩, ⟨278, true, (145133/500000)⟩, ⟨146, true, (3063/15625)⟩, ⟨156, true, (67889/250000)⟩, ⟨17, true, (19479/125000)⟩, ⟨345, true, (131023/1000000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 35, 37, 41, 42, 44, 48, 49, 53, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 2, [80, 79, 10], ⟨45, true, (11631/31250)⟩⟩, ⟨.polynomial 62, [36, 15, 60], ⟨18, true, (240551/500000)⟩⟩, ⟨.polynomial 63, [73, 72, 7], ⟨259, true, (344993/1000000)⟩⟩, ⟨.polynomial 64, [71, 69, 11], ⟨359, true, (85771/250000)⟩⟩, ⟨.polynomial 65, [71, 13, 63], ⟨138, true, (74959/200000)⟩⟩, ⟨.polynomial 66, [38, 11, 65], ⟨148, true, (106307/250000)⟩⟩, ⟨.polynomial 67, [69, 12, 64], ⟨478, true, (80549/250000)⟩⟩, ⟨.polynomial 68, [67, 19, 64], ⟨189, true, (2977/8000)⟩⟩]
def state32 : List Endpoint := [⟨189, true, (2977/8000)⟩, ⟨478, true, (80549/250000)⟩, ⟨148, true, (106307/250000)⟩, ⟨138, true, (74959/200000)⟩, ⟨359, true, (85771/250000)⟩, ⟨259, true, (344993/1000000)⟩, ⟨18, true, (240551/500000)⟩, ⟨45, true, (11631/31250)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [37, 87, 8, 88, 48], ⟨27, true, (146461/1000000)⟩⟩, ⟨.polynomial 7, [45, 4, 78, 10, 26], ⟨358, true, (131647/1000000)⟩⟩, ⟨.polynomial 83, [14, 75, 9, 0, 63], ⟨345, true, (33037/250000)⟩⟩, ⟨.polynomial 15, [92, 83, 36, 84, 56], ⟨26, true, (202351/1000000)⟩⟩, ⟨.polynomial 19, [23, 73, 75, 46, 53], ⟨146, true, (49087/250000)⟩⟩, ⟨.polynomial 21, [47, 70, 21, 73, 55], ⟨568, true, (134619/1000000)⟩⟩, ⟨.polynomial 70, [94, 19, 93, 44, 21], ⟨79, true, (18227/125000)⟩⟩, ⟨.polynomial 23, [94, 76, 91, 46, 56], ⟨17, true, (31321/200000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (31321/200000)⟩, ⟨79, true, (18227/125000)⟩, ⟨568, true, (134619/1000000)⟩, ⟨146, true, (49087/250000)⟩, ⟨26, true, (202351/1000000)⟩, ⟨345, true, (33037/250000)⟩, ⟨358, true, (131647/1000000)⟩, ⟨27, true, (146461/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 85, [17, 97, 37, 15, 84, 43, 44], ⟨156, true, (138029/500000)⟩⟩, ⟨.polynomial 71, [75, 43, 36, 98, 74, 97, 72], ⟨679, true, (21993/200000)⟩⟩, ⟨.polynomial 72, [5, 97, 79, 17, 81, 36, 72], ⟨147, true, (51053/250000)⟩⟩, ⟨.polynomial 73, [20, 95, 40, 98, 87, 3, 62], ⟨37, true, (267629/1000000)⟩⟩, ⟨.polynomial 74, [18, 90, 12, 11, 97, 52, 70], ⟨127, true, (144027/1000000)⟩⟩, ⟨.polynomial 75, [82, 10, 84, 22, 2, 89, 34], ⟨146, true, (19693/100000)⟩⟩, ⟨.polynomial 89, [20, 86, 14, 21, 73, 61, 72], ⟨145, true, (2579/20000)⟩⟩, ⟨.polynomial 30, [42, 96, 25, 86, 93, 29, 67], ⟨278, true, (290833/1000000)⟩⟩]
def state34 : List Endpoint := [⟨278, true, (290833/1000000)⟩, ⟨145, true, (2579/20000)⟩, ⟨146, true, (19693/100000)⟩, ⟨127, true, (144027/1000000)⟩, ⟨37, true, (267629/1000000)⟩, ⟨147, true, (51053/250000)⟩, ⟨679, true, (21993/200000)⟩, ⟨156, true, (138029/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 31, [28, 85, 92, 8, 49, 91, 39], ⟨157, true, (3472/15625)⟩⟩, ⟨.polynomial 76, [107, 84, 101, 20, 5, 85, 77], ⟨367, true, (119/1000)⟩⟩, ⟨.polynomial 77, [51, 85, 102, 46, 105, 86, 78], ⟨567, true, (54531/500000)⟩⟩, ⟨.polynomial 90, [100, 86, 90, 50, 51, 87, 49], ⟨267, true, (1431/12500)⟩⟩, ⟨.polynomial 78, [52, 20, 98, 22, 31, 87, 76], ⟨479, true, (265397/1000000)⟩⟩, ⟨.polynomial 79, [28, 87, 108, 35, 109, 15, 36], ⟨68, true, (22139/100000)⟩⟩, ⟨.polynomial 37, [18, 111, 103], ⟨24, true, (388351/1000000)⟩⟩, ⟨.polynomial 38, [22, 110, 102], ⟨25, true, (332461/1000000)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (332461/1000000)⟩, ⟨24, true, (388351/1000000)⟩, ⟨68, true, (22139/100000)⟩, ⟨479, true, (265397/1000000)⟩, ⟨267, true, (1431/12500)⟩, ⟨567, true, (54531/500000)⟩, ⟨367, true, (119/1000)⟩, ⟨157, true, (3472/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨25, true, (332461/1000000)⟩, ⟨24, true, (388351/1000000)⟩, ⟨68, true, (22139/100000)⟩, ⟨479, true, (265397/1000000)⟩, ⟨267, true, (1431/12500)⟩, ⟨567, true, (54531/500000)⟩, ⟨367, true, (119/1000)⟩, ⟨157, true, (3472/15625)⟩, ⟨278, true, (290833/1000000)⟩, ⟨145, true, (2579/20000)⟩, ⟨146, true, (19693/100000)⟩, ⟨127, true, (144027/1000000)⟩, ⟨147, true, (51053/250000)⟩, ⟨679, true, (21993/200000)⟩, ⟨156, true, (138029/500000)⟩, ⟨17, true, (31321/200000)⟩, ⟨79, true, (18227/125000)⟩, ⟨568, true, (134619/1000000)⟩, ⟨345, true, (33037/250000)⟩, ⟨189, true, (2977/8000)⟩, ⟨478, true, (80549/250000)⟩, ⟨138, true, (74959/200000)⟩, ⟨359, true, (85771/250000)⟩, ⟨259, true, (344993/1000000)⟩, ⟨45, true, (11631/31250)⟩, ⟨135, true, (707519/1000000)⟩, ⟨579, true, (158993/1000000)⟩, ⟨468, true, (34049/250000)⟩, ⟨457, true, (11637/62500)⟩, ⟨345, false, (293653/1000000)⟩, ⟨134, false, (872833/1000000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 24, 25, 27, 28, 29, 31, 33, 37, 38, 42, 48, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 86, [49, 24, 29], ⟨34, false, (797333/1000000)⟩⟩, ⟨.polynomial 91, [25, 48, 34], ⟨48, false, (47037/62500)⟩⟩, ⟨.polynomial 41, [75, 17, 14], ⟨14, true, (453817/1000000)⟩⟩, ⟨.polynomial 80, [77, 5, 30], ⟨48, true, (225293/500000)⟩⟩, ⟨.polynomial 42, [77, 20, 7], ⟨49, true, (504213/1000000)⟩⟩, ⟨.polynomial 43, [77, 74, 10], ⟨56, true, (147531/500000)⟩⟩, ⟨.polynomial 44, [75, 22, 19], ⟨69, true, (348781/1000000)⟩⟩, ⟨.polynomial 45, [73, 11, 63], ⟨247, true, (939/3125)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (939/3125)⟩, ⟨69, true, (348781/1000000)⟩, ⟨56, true, (147531/500000)⟩, ⟨49, true, (504213/1000000)⟩, ⟨48, true, (225293/500000)⟩, ⟨14, true, (453817/1000000)⟩, ⟨48, false, (47037/62500)⟩, ⟨34, false, (797333/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 87, [19, 16, 60], ⟨128, true, (26393/50000)⟩⟩, ⟨.polynomial 88, [39, 50, 30], ⟨148, false, (11587/15625)⟩⟩, ⟨.polynomial 81, [71, 16, 15], ⟨357, true, (160531/500000)⟩⟩, ⟨.polynomial 47, [71, 17, 65], ⟨136, true, (61/200)⟩⟩, ⟨.polynomial 50, [26, 29, 65], ⟨158, true, (503677/1000000)⟩⟩, ⟨.polynomial 52, [64, 26, 63], ⟨789, true, (59193/200000)⟩⟩, ⟨.polynomial 53, [11, 48], ⟨15, true, (62739/250000)⟩⟩, ⟨.polynomial 55, [24], ⟨134, false, (17421/20000)⟩⟩]
def state37 : List Endpoint := [⟨134, false, (17421/20000)⟩, ⟨15, true, (62739/250000)⟩, ⟨789, true, (59193/200000)⟩, ⟨158, true, (503677/1000000)⟩, ⟨136, true, (61/200)⟩, ⟨357, true, (160531/500000)⟩, ⟨148, false, (11587/15625)⟩, ⟨128, true, (26393/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 82, [34], ⟨135, false, (216963/250000)⟩⟩, ⟨.polynomial 82, [42], ⟨345, false, (292481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [67, 79, 12, 93, 67], ⟨36, false, (48781/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [53, 47, 91, 92, 20, 19], ⟨27, true, (146593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [54, 48, 92, 93, 16, 91], ⟨78, true, (29097/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [55, 49, 93, 94, 70, 39], ⟨357, false, (492741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 39, 24, 16, 92, 77, 41], ⟨169, true, (46741/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 73, 16, 25, 47, 81, 80], ⟨456, true, (122623/1000000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (122623/1000000)⟩, ⟨169, true, (46741/250000)⟩, ⟨357, false, (492741/1000000)⟩, ⟨78, true, (29097/125000)⟩, ⟨27, true, (146593/1000000)⟩, ⟨36, false, (48781/100000)⟩, ⟨345, false, (292481/1000000)⟩, ⟨135, false, (216963/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 10, 40, 3, 48, 82, 81], ⟨457, true, (93637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 37, 36, 17, 92, 87, 46], ⟨378, true, (37921/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [57, 82, 30, 92, 49, 83, 52], ⟨569, true, (39363/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 34, 87, 16, 9, 59], ⟨457, false, (67437/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [6, 33, 34, 89, 90, 86, 48], ⟨468, true, (68129/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [69, 83, 35, 89, 51, 84, 2], ⟨579, true, (2489/15625)⟩⟩, ⟨.polynomial 56, [99, 36], ⟨35, true, (14377/20000)⟩⟩, ⟨.polynomial 57, [87, 44], ⟨249, true, (141963/200000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (141963/200000)⟩, ⟨35, true, (14377/20000)⟩, ⟨579, true, (2489/15625)⟩, ⟨468, true, (68129/500000)⟩, ⟨457, false, (67437/250000)⟩, ⟨569, true, (39363/250000)⟩, ⟨378, true, (37921/200000)⟩, ⟨457, true, (93637/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [36, 83], ⟨289, true, (71433/100000)⟩⟩, ⟨.polynomial 59, [38, 87], ⟨135, true, (44307/62500)⟩⟩, ⟨.polynomial 60, [14, 106, 98], ⟨25, true, (332593/1000000)⟩⟩, ⟨.polynomial 2, [108, 107, 10], ⟨45, true, (186637/500000)⟩⟩, ⟨.polynomial 62, [51, 15, 88], ⟨18, true, (482381/1000000)⟩⟩, ⟨.polynomial 63, [101, 100, 7], ⟨259, true, (21581/62500)⟩⟩, ⟨.polynomial 64, [99, 97, 11], ⟨359, true, (85863/250000)⟩⟩, ⟨.polynomial 65, [99, 13, 91], ⟨138, true, (75121/200000)⟩⟩]
def state40 : List Endpoint := [⟨138, true, (75121/200000)⟩, ⟨359, true, (85863/250000)⟩, ⟨259, true, (21581/62500)⟩, ⟨18, true, (482381/1000000)⟩, ⟨45, true, (186637/500000)⟩, ⟨25, true, (332593/1000000)⟩, ⟨135, true, (44307/62500)⟩, ⟨289, true, (71433/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨138, true, (75121/200000)⟩, ⟨359, true, (85863/250000)⟩, ⟨259, true, (21581/62500)⟩, ⟨18, true, (482381/1000000)⟩, ⟨45, true, (186637/500000)⟩, ⟨25, true, (332593/1000000)⟩, ⟨135, true, (44307/62500)⟩, ⟨289, true, (71433/100000)⟩, ⟨249, true, (141963/200000)⟩, ⟨35, true, (14377/20000)⟩, ⟨579, true, (2489/15625)⟩, ⟨468, true, (68129/500000)⟩, ⟨457, false, (67437/250000)⟩, ⟨569, true, (39363/250000)⟩, ⟨457, true, (93637/500000)⟩, ⟨456, true, (122623/1000000)⟩, ⟨169, true, (46741/250000)⟩, ⟨36, false, (48781/100000)⟩, ⟨345, false, (292481/1000000)⟩, ⟨134, false, (17421/20000)⟩, ⟨15, true, (62739/250000)⟩, ⟨789, true, (59193/200000)⟩, ⟨158, true, (503677/1000000)⟩, ⟨136, true, (61/200)⟩, ⟨148, false, (11587/15625)⟩, ⟨128, true, (26393/50000)⟩, ⟨247, true, (939/3125)⟩, ⟨56, true, (147531/500000)⟩, ⟨49, true, (504213/1000000)⟩, ⟨14, true, (453817/1000000)⟩, ⟨48, false, (47037/62500)⟩, ⟨34, false, (797333/1000000)⟩, ⟨24, true, (388351/1000000)⟩, ⟨479, true, (265397/1000000)⟩, ⟨157, true, (3472/15625)⟩, ⟨278, true, (290833/1000000)⟩, ⟨146, true, (19693/100000)⟩, ⟨156, true, (138029/500000)⟩, ⟨345, true, (33037/250000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 39, 41, 43, 47, 48, 50, 54, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [36, 11, 61], ⟨148, true, (106547/250000)⟩⟩, ⟨.polynomial 67, [65, 12, 60], ⟨478, true, (161129/500000)⟩⟩, ⟨.polynomial 68, [63, 18, 60], ⟨189, true, (93241/250000)⟩⟩, ⟨.polynomial 69, [35, 83, 8, 84, 45], ⟨27, true, (146619/1000000)⟩⟩, ⟨.polynomial 7, [42, 4, 74, 10, 23], ⟨358, true, (2073/15625)⟩⟩, ⟨.polynomial 83, [14, 71, 9, 0, 60], ⟨345, true, (66387/500000)⟩⟩, ⟨.polynomial 15, [88, 79, 33, 80, 53], ⟨26, true, (5077/25000)⟩⟩, ⟨.polynomial 19, [22, 69, 71, 44, 50], ⟨146, true, (198721/1000000)⟩⟩]
def state41 : List Endpoint := [⟨146, true, (198721/1000000)⟩, ⟨26, true, (5077/25000)⟩, ⟨345, true, (66387/500000)⟩, ⟨358, true, (2073/15625)⟩, ⟨27, true, (146619/1000000)⟩, ⟨189, true, (93241/250000)⟩, ⟨478, true, (161129/500000)⟩, ⟨148, true, (106547/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 21, [45, 66, 21, 69, 52], ⟨568, true, (136149/1000000)⟩⟩, ⟨.polynomial 70, [90, 19, 89, 42, 21], ⟨79, true, (146419/1000000)⟩⟩, ⟨.polynomial 23, [90, 72, 87, 44, 53], ⟨17, true, (78557/500000)⟩⟩, ⟨.polynomial 85, [17, 93, 34, 15, 80, 40, 42], ⟨156, true, (139203/500000)⟩⟩, ⟨.polynomial 71, [71, 40, 33, 94, 70, 93, 42], ⟨679, true, (27593/250000)⟩⟩, ⟨.polynomial 72, [5, 93, 75, 17, 77, 33, 69], ⟨147, true, (102709/500000)⟩⟩, ⟨.polynomial 73, [20, 91, 37, 94, 83, 3, 59], ⟨37, true, (134061/500000)⟩⟩, ⟨.polynomial 74, [18, 86, 12, 11, 93, 50, 67], ⟨127, true, (14443/100000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (14443/100000)⟩, ⟨37, true, (134061/500000)⟩, ⟨147, true, (102709/500000)⟩, ⟨679, true, (27593/250000)⟩, ⟨156, true, (139203/500000)⟩, ⟨17, true, (78557/500000)⟩, ⟨79, true, (146419/1000000)⟩, ⟨568, true, (136149/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 89, [19, 81, 13, 20, 69, 57, 68], ⟨145, true, (64951/500000)⟩⟩, ⟨.polynomial 30, [38, 91, 24, 81, 88, 28, 63], ⟨278, true, (145651/500000)⟩⟩, ⟨.polynomial 31, [27, 80, 87, 7, 45, 86, 35], ⟨157, true, (223253/1000000)⟩⟩, ⟨.polynomial 76, [102, 79, 96, 19, 4, 80, 73], ⟨367, true, (119161/1000000)⟩⟩, ⟨.polynomial 77, [47, 80, 97, 42, 100, 81, 74], ⟨567, true, (13767/125000)⟩⟩, ⟨.polynomial 90, [95, 81, 85, 46, 47, 82, 45], ⟨267, true, (23109/200000)⟩⟩, ⟨.polynomial 78, [48, 19, 93, 21, 30, 82, 72], ⟨479, true, (266351/1000000)⟩⟩, ⟨.polynomial 79, [27, 82, 103, 34, 104, 14, 35], ⟨68, true, (222609/1000000)⟩⟩]
def state43 : List Endpoint := [⟨68, true, (222609/1000000)⟩, ⟨479, true, (266351/1000000)⟩, ⟨267, true, (23109/200000)⟩, ⟨567, true, (13767/125000)⟩, ⟨367, true, (119161/1000000)⟩, ⟨157, true, (223253/1000000)⟩, ⟨278, true, (145651/500000)⟩, ⟨145, true, (64951/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨68, true, (222609/1000000)⟩, ⟨479, true, (266351/1000000)⟩, ⟨267, true, (23109/200000)⟩, ⟨567, true, (13767/125000)⟩, ⟨367, true, (119161/1000000)⟩, ⟨157, true, (223253/1000000)⟩, ⟨278, true, (145651/500000)⟩, ⟨145, true, (64951/500000)⟩, ⟨127, true, (14443/100000)⟩, ⟨147, true, (102709/500000)⟩, ⟨679, true, (27593/250000)⟩, ⟨156, true, (139203/500000)⟩, ⟨17, true, (78557/500000)⟩, ⟨79, true, (146419/1000000)⟩, ⟨568, true, (136149/1000000)⟩, ⟨146, true, (198721/1000000)⟩, ⟨26, true, (5077/25000)⟩, ⟨345, true, (66387/500000)⟩, ⟨27, true, (146619/1000000)⟩, ⟨189, true, (93241/250000)⟩, ⟨478, true, (161129/500000)⟩, ⟨138, true, (75121/200000)⟩, ⟨359, true, (85863/250000)⟩, ⟨259, true, (21581/62500)⟩, ⟨45, true, (186637/500000)⟩, ⟨135, true, (44307/62500)⟩, ⟨579, true, (2489/15625)⟩, ⟨468, true, (68129/500000)⟩, ⟨457, true, (93637/500000)⟩, ⟨345, false, (292481/1000000)⟩, ⟨134, false, (17421/20000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 30, 34, 35, 38, 42, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [16, 74, 66], ⟨24, true, (9727/25000)⟩⟩, ⟨.polynomial 38, [19, 73, 65], ⟨25, true, (332619/1000000)⟩⟩, ⟨.polynomial 86, [51, 26, 31], ⟨34, false, (795079/1000000)⟩⟩, ⟨.polynomial 91, [27, 50, 36], ⟨48, false, (75151/100000)⟩⟩, ⟨.polynomial 41, [77, 16, 13], ⟨14, true, (113883/250000)⟩⟩, ⟨.polynomial 80, [79, 5, 32], ⟨48, true, (451867/1000000)⟩⟩, ⟨.polynomial 42, [79, 19, 7], ⟨49, true, (50577/100000)⟩⟩, ⟨.polynomial 43, [79, 76, 10], ⟨56, true, (37017/125000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (37017/125000)⟩, ⟨49, true, (50577/100000)⟩, ⟨48, true, (451867/1000000)⟩, ⟨14, true, (113883/250000)⟩, ⟨48, false, (75151/100000)⟩, ⟨34, false, (795079/1000000)⟩, ⟨25, true, (332619/1000000)⟩, ⟨24, true, (9727/25000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 44, [77, 21, 18], ⟨69, true, (349791/1000000)⟩⟩, ⟨.polynomial 45, [75, 11, 65], ⟨247, true, (60309/200000)⟩⟩, ⟨.polynomial 87, [18, 16, 62], ⟨128, true, (132183/250000)⟩⟩, ⟨.polynomial 88, [41, 52, 32], ⟨148, false, (29559/40000)⟩⟩, ⟨.polynomial 81, [73, 16, 15], ⟨357, true, (322297/1000000)⟩⟩, ⟨.polynomial 47, [73, 17, 67], ⟨136, true, (305161/1000000)⟩⟩, ⟨.polynomial 50, [25, 28, 67], ⟨158, true, (101511/200000)⟩⟩, ⟨.polynomial 52, [66, 25, 65], ⟨789, true, (74093/250000)⟩⟩]
def state45 : List Endpoint := [⟨789, true, (74093/250000)⟩, ⟨158, true, (101511/200000)⟩, ⟨136, true, (305161/1000000)⟩, ⟨357, true, (322297/1000000)⟩, ⟨148, false, (29559/40000)⟩, ⟨128, true, (132183/250000)⟩, ⟨247, true, (60309/200000)⟩, ⟨69, true, (349791/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [11, 50], ⟨15, true, (50381/200000)⟩⟩, ⟨.polynomial 55, [24], ⟨134, false, (435049/500000)⟩⟩, ⟨.polynomial 82, [35], ⟨135, false, (433613/500000)⟩⟩, ⟨.polynomial 82, [44], ⟨345, false, (18193/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [69, 81, 12, 95, 69], ⟨36, false, (30421/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [55, 49, 93, 94, 20, 19], ⟨27, true, (146773/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [56, 50, 94, 95, 16, 93], ⟨78, true, (233037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [57, 51, 95, 96, 72, 40], ⟨357, false, (246307/500000)⟩⟩]
def state46 : List Endpoint := [⟨357, false, (246307/500000)⟩, ⟨78, true, (233037/1000000)⟩, ⟨27, true, (146773/1000000)⟩, ⟨36, false, (30421/62500)⟩, ⟨345, false, (18193/62500)⟩, ⟨135, false, (433613/500000)⟩, ⟨134, false, (435049/500000)⟩, ⟨15, true, (50381/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [71, 38, 24, 16, 94, 79, 43], ⟨169, true, (187589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [69, 75, 16, 25, 49, 83, 82], ⟨456, true, (61369/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 10, 39, 3, 50, 84, 83], ⟨457, true, (18777/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 36, 35, 17, 94, 89, 48], ⟨378, true, (95113/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [59, 84, 30, 94, 51, 85, 54], ⟨569, true, (6303/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 34, 89, 16, 9, 61], ⟨457, false, (269347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [6, 33, 34, 91, 92, 88, 50], ⟨468, true, (136281/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [71, 85, 35, 91, 53, 86, 2], ⟨579, true, (159399/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (159399/1000000)⟩, ⟨468, true, (136281/1000000)⟩, ⟨457, false, (269347/1000000)⟩, ⟨569, true, (6303/40000)⟩, ⟨378, true, (95113/500000)⟩, ⟨457, true, (18777/100000)⟩, ⟨456, true, (61369/500000)⟩, ⟨169, true, (187589/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [101, 36], ⟨35, true, (719011/1000000)⟩⟩, ⟨.polynomial 57, [89, 43], ⟨249, true, (355111/500000)⟩⟩, ⟨.polynomial 58, [36, 85], ⟨289, true, (143079/200000)⟩⟩, ⟨.polynomial 59, [38, 89], ⟨135, true, (354993/500000)⟩⟩, ⟨.polynomial 60, [14, 108, 100], ⟨25, true, (332773/1000000)⟩⟩, ⟨.polynomial 2, [110, 109, 10], ⟨45, true, (37377/100000)⟩⟩, ⟨.polynomial 62, [50, 15, 90], ⟨18, true, (483151/1000000)⟩⟩, ⟨.polynomial 63, [103, 102, 7], ⟨259, true, (345399/1000000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (345399/1000000)⟩, ⟨18, true, (483151/1000000)⟩, ⟨45, true, (37377/100000)⟩, ⟨25, true, (332773/1000000)⟩, ⟨135, true, (354993/500000)⟩, ⟨289, true, (143079/200000)⟩, ⟨249, true, (355111/500000)⟩, ⟨35, true, (719011/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨259, true, (345399/1000000)⟩, ⟨18, true, (483151/1000000)⟩, ⟨45, true, (37377/100000)⟩, ⟨25, true, (332773/1000000)⟩, ⟨135, true, (354993/500000)⟩, ⟨289, true, (143079/200000)⟩, ⟨249, true, (355111/500000)⟩, ⟨35, true, (719011/1000000)⟩, ⟨579, true, (159399/1000000)⟩, ⟨468, true, (136281/1000000)⟩, ⟨457, false, (269347/1000000)⟩, ⟨569, true, (6303/40000)⟩, ⟨378, true, (95113/500000)⟩, ⟨457, true, (18777/100000)⟩, ⟨456, true, (61369/500000)⟩, ⟨169, true, (187589/1000000)⟩, ⟨36, false, (30421/62500)⟩, ⟨345, false, (18193/62500)⟩, ⟨134, false, (435049/500000)⟩, ⟨15, true, (50381/200000)⟩, ⟨789, true, (74093/250000)⟩, ⟨158, true, (101511/200000)⟩, ⟨136, true, (305161/1000000)⟩, ⟨148, false, (29559/40000)⟩, ⟨128, true, (132183/250000)⟩, ⟨247, true, (60309/200000)⟩, ⟨56, true, (37017/125000)⟩, ⟨49, true, (50577/100000)⟩, ⟨14, true, (113883/250000)⟩, ⟨48, false, (75151/100000)⟩, ⟨34, false, (795079/1000000)⟩, ⟨24, true, (9727/25000)⟩, ⟨479, true, (266351/1000000)⟩, ⟨157, true, (223253/1000000)⟩, ⟨278, true, (145651/500000)⟩, ⟨156, true, (139203/500000)⟩, ⟨146, true, (198721/1000000)⟩, ⟨345, true, (66387/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 39, 41, 45, 46, 51, 55, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [68, 66, 11], ⟨359, true, (13743/40000)⟩⟩, ⟨.polynomial 65, [68, 13, 60], ⟨138, true, (188113/500000)⟩⟩, ⟨.polynomial 66, [38, 11, 62], ⟨148, true, (214001/500000)⟩⟩, ⟨.polynomial 67, [66, 12, 61], ⟨478, true, (322281/1000000)⟩⟩, ⟨.polynomial 68, [64, 19, 61], ⟨189, true, (373589/1000000)⟩⟩, ⟨.polynomial 69, [36, 84, 8, 85, 46], ⟨27, true, (36701/250000)⟩⟩, ⟨.polynomial 7, [43, 4, 75, 10, 24], ⟨358, true, (133297/1000000)⟩⟩, ⟨.polynomial 83, [14, 72, 9, 0, 61], ⟨345, true, (133133/1000000)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (133133/1000000)⟩, ⟨358, true, (133297/1000000)⟩, ⟨27, true, (36701/250000)⟩, ⟨189, true, (373589/1000000)⟩, ⟨478, true, (322281/1000000)⟩, ⟨148, true, (214001/500000)⟩, ⟨138, true, (188113/500000)⟩, ⟨359, true, (13743/40000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 15, [89, 80, 34, 81, 54], ⟨26, true, (101821/500000)⟩⟩, ⟨.polynomial 19, [23, 70, 72, 44, 51], ⟨146, true, (199949/1000000)⟩⟩, ⟨.polynomial 21, [45, 67, 21, 70, 53], ⟨568, true, (5477/40000)⟩⟩, ⟨.polynomial 70, [91, 19, 90, 43, 21], ⟨79, true, (73501/500000)⟩⟩, ⟨.polynomial 23, [91, 73, 88, 45, 54], ⟨17, true, (31527/200000)⟩⟩, ⟨.polynomial 85, [17, 94, 35, 15, 81, 41, 43], ⟨156, true, (279787/1000000)⟩⟩, ⟨.polynomial 71, [72, 41, 34, 95, 71, 94, 43], ⟨679, true, (55387/500000)⟩⟩, ⟨.polynomial 72, [5, 94, 76, 17, 78, 34, 70], ⟨147, true, (41217/200000)⟩⟩]
def state50 : List Endpoint := [⟨147, true, (41217/200000)⟩, ⟨679, true, (55387/500000)⟩, ⟨156, true, (279787/1000000)⟩, ⟨17, true, (31527/200000)⟩, ⟨79, true, (73501/500000)⟩, ⟨568, true, (5477/40000)⟩, ⟨146, true, (199949/1000000)⟩, ⟨26, true, (101821/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 73, [20, 92, 38, 95, 84, 3, 60], ⟨37, true, (67131/250000)⟩⟩, ⟨.polynomial 74, [18, 87, 12, 11, 94, 51, 68], ⟨127, true, (28949/200000)⟩⟩, ⟨.polynomial 89, [19, 82, 13, 20, 70, 58, 69], ⟨145, true, (130461/1000000)⟩⟩, ⟨.polynomial 30, [39, 92, 24, 82, 89, 28, 64], ⟨278, true, (145841/500000)⟩⟩, ⟨.polynomial 31, [27, 81, 88, 7, 46, 87, 36], ⟨157, true, (224081/1000000)⟩⟩, ⟨.polynomial 76, [103, 80, 97, 19, 4, 81, 74], ⟨367, true, (14911/125000)⟩⟩, ⟨.polynomial 77, [48, 81, 98, 43, 101, 82, 75], ⟨567, true, (27687/250000)⟩⟩, ⟨.polynomial 90, [96, 82, 86, 47, 48, 83, 46], ⟨267, true, (58097/500000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (58097/500000)⟩, ⟨567, true, (27687/250000)⟩, ⟨367, true, (14911/125000)⟩, ⟨157, true, (224081/1000000)⟩, ⟨278, true, (145841/500000)⟩, ⟨145, true, (130461/1000000)⟩, ⟨127, true, (28949/200000)⟩, ⟨37, true, (67131/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 78, [49, 19, 94, 21, 30, 83, 73], ⟨479, true, (267321/1000000)⟩⟩, ⟨.polynomial 79, [27, 83, 104, 34, 105, 14, 35], ⟨68, true, (223387/1000000)⟩⟩, ⟨.polynomial 37, [17, 107, 99], ⟨24, true, (194821/500000)⟩⟩, ⟨.polynomial 38, [21, 106, 98], ⟨25, true, (83201/250000)⟩⟩, ⟨.polynomial 86, [84, 30, 45], ⟨34, false, (79319/100000)⟩⟩, ⟨.polynomial 91, [31, 83, 69], ⟨48, false, (375507/500000)⟩⟩, ⟨.polynomial 41, [110, 17, 14], ⟨14, true, (5709/12500)⟩⟩, ⟨.polynomial 80, [112, 5, 40], ⟨48, true, (113167/250000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (113167/250000)⟩, ⟨14, true, (5709/12500)⟩, ⟨48, false, (375507/500000)⟩, ⟨34, false, (79319/100000)⟩, ⟨25, true, (83201/250000)⟩, ⟨24, true, (194821/500000)⟩, ⟨68, true, (223387/1000000)⟩, ⟨479, true, (267321/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨48, true, (113167/250000)⟩, ⟨14, true, (5709/12500)⟩, ⟨48, false, (375507/500000)⟩, ⟨34, false, (79319/100000)⟩, ⟨25, true, (83201/250000)⟩, ⟨24, true, (194821/500000)⟩, ⟨68, true, (223387/1000000)⟩, ⟨479, true, (267321/1000000)⟩, ⟨267, true, (58097/500000)⟩, ⟨567, true, (27687/250000)⟩, ⟨367, true, (14911/125000)⟩, ⟨157, true, (224081/1000000)⟩, ⟨278, true, (145841/500000)⟩, ⟨145, true, (130461/1000000)⟩, ⟨127, true, (28949/200000)⟩, ⟨147, true, (41217/200000)⟩, ⟨679, true, (55387/500000)⟩, ⟨156, true, (279787/1000000)⟩, ⟨17, true, (31527/200000)⟩, ⟨79, true, (73501/500000)⟩, ⟨568, true, (5477/40000)⟩, ⟨146, true, (199949/1000000)⟩, ⟨345, true, (133133/1000000)⟩, ⟨189, true, (373589/1000000)⟩, ⟨478, true, (322281/1000000)⟩, ⟨138, true, (188113/500000)⟩, ⟨359, true, (13743/40000)⟩, ⟨259, true, (345399/1000000)⟩, ⟨45, true, (37377/100000)⟩, ⟨135, true, (354993/500000)⟩, ⟨579, true, (159399/1000000)⟩, ⟨457, true, (18777/100000)⟩, ⟨134, false, (435049/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 30, 31, 32, 34, 36, 40, 45, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 42, [75, 19, 7], ⟨49, true, (507323/1000000)⟩⟩, ⟨.polynomial 43, [75, 72, 10], ⟨56, true, (74187/250000)⟩⟩, ⟨.polynomial 44, [73, 21, 18], ⟨69, true, (43847/125000)⟩⟩, ⟨.polynomial 45, [71, 11, 61], ⟨247, true, (151097/500000)⟩⟩, ⟨.polynomial 87, [18, 16, 58], ⟨128, true, (529427/1000000)⟩⟩, ⟨.polynomial 88, [37, 48, 30], ⟨148, false, (368701/500000)⟩⟩, ⟨.polynomial 81, [69, 16, 15], ⟨357, true, (80759/250000)⟩⟩, ⟨.polynomial 47, [69, 17, 63], ⟨136, true, (38161/125000)⟩⟩]
def state53 : List Endpoint := [⟨136, true, (38161/125000)⟩, ⟨357, true, (80759/250000)⟩, ⟨148, false, (368701/500000)⟩, ⟨128, true, (529427/1000000)⟩, ⟨247, true, (151097/500000)⟩, ⟨69, true, (43847/125000)⟩, ⟨56, true, (74187/250000)⟩, ⟨49, true, (507323/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [25, 28, 63], ⟨158, true, (31857/62500)⟩⟩, ⟨.polynomial 52, [62, 25, 61], ⟨789, true, (148387/500000)⟩⟩, ⟨.polynomial 53, [11, 46], ⟨15, true, (126281/500000)⟩⟩, ⟨.polynomial 55, [24], ⟨134, false, (869539/1000000)⟩⟩, ⟨.polynomial 82, [34], ⟨135, false, (866867/1000000)⟩⟩, ⟨.polynomial 82, [42], ⟨345, false, (145007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 77, 12, 91, 65], ⟨36, false, (121531/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [51, 46, 89, 90, 20, 19], ⟨27, true, (5877/40000)⟩⟩]
def state54 : List Endpoint := [⟨27, true, (5877/40000)⟩, ⟨36, false, (121531/250000)⟩, ⟨345, false, (145007/500000)⟩, ⟨135, false, (866867/1000000)⟩, ⟨134, false, (869539/1000000)⟩, ⟨15, true, (126281/500000)⟩, ⟨789, true, (148387/500000)⟩, ⟨158, true, (31857/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [52, 47, 90, 91, 16, 89], ⟨78, true, (583/2500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [53, 48, 91, 92, 68, 39], ⟨357, false, (492541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 38, 24, 16, 90, 75, 41], ⟨169, true, (46999/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [65, 71, 16, 25, 47, 79, 78], ⟨456, true, (12279/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 10, 39, 3, 48, 80, 79], ⟨457, true, (94033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 36, 35, 17, 90, 85, 46], ⟨378, true, (190649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [55, 80, 30, 90, 49, 81, 52], ⟨569, true, (9851/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 34, 85, 16, 9, 57], ⟨457, false, (3363/12500)⟩⟩]
def state55 : List Endpoint := [⟨457, false, (3363/12500)⟩, ⟨569, true, (9851/62500)⟩, ⟨378, true, (190649/1000000)⟩, ⟨457, true, (94033/500000)⟩, ⟨456, true, (12279/100000)⟩, ⟨169, true, (46999/250000)⟩, ⟨357, false, (492541/1000000)⟩, ⟨78, true, (583/2500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [6, 33, 34, 87, 88, 84, 48], ⟨468, true, (34073/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [67, 81, 35, 87, 51, 82, 2], ⟨579, true, (79717/500000)⟩⟩, ⟨.polynomial 56, [97, 36], ⟨35, true, (359569/500000)⟩⟩, ⟨.polynomial 57, [85, 43], ⟨249, true, (22207/31250)⟩⟩, ⟨.polynomial 58, [36, 81], ⟨289, true, (179011/250000)⟩⟩, ⟨.polynomial 59, [38, 85], ⟨135, true, (355299/500000)⟩⟩, ⟨.polynomial 60, [14, 104, 96], ⟨25, true, (13317/40000)⟩⟩, ⟨.polynomial 2, [106, 105, 10], ⟨45, true, (187033/500000)⟩⟩]
def state56 : List Endpoint := [⟨45, true, (187033/500000)⟩, ⟨25, true, (13317/40000)⟩, ⟨135, true, (355299/500000)⟩, ⟨289, true, (179011/250000)⟩, ⟨249, true, (22207/31250)⟩, ⟨35, true, (359569/500000)⟩, ⟨579, true, (79717/500000)⟩, ⟨468, true, (34073/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 62, [50, 15, 86], ⟨18, true, (96767/200000)⟩⟩, ⟨.polynomial 63, [99, 98, 7], ⟨259, true, (172717/500000)⟩⟩, ⟨.polynomial 64, [97, 95, 11], ⟨359, true, (5369/15625)⟩⟩, ⟨.polynomial 65, [97, 13, 89], ⟨138, true, (376649/1000000)⟩⟩, ⟨.polynomial 66, [57, 11, 91], ⟨148, true, (429241/1000000)⟩⟩, ⟨.polynomial 67, [95, 12, 90], ⟨478, true, (80573/250000)⟩⟩, ⟨.polynomial 68, [93, 19, 90], ⟨189, true, (93499/250000)⟩⟩, ⟨.polynomial 69, [44, 113, 8, 114, 75], ⟨27, true, (146949/1000000)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (146949/1000000)⟩, ⟨189, true, (93499/250000)⟩, ⟨478, true, (80573/250000)⟩, ⟨148, true, (429241/1000000)⟩, ⟨138, true, (376649/1000000)⟩, ⟨359, true, (5369/15625)⟩, ⟨259, true, (172717/500000)⟩, ⟨18, true, (96767/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨27, true, (146949/1000000)⟩, ⟨189, true, (93499/250000)⟩, ⟨478, true, (80573/250000)⟩, ⟨148, true, (429241/1000000)⟩, ⟨138, true, (376649/1000000)⟩, ⟨359, true, (5369/15625)⟩, ⟨259, true, (172717/500000)⟩, ⟨18, true, (96767/200000)⟩, ⟨45, true, (187033/500000)⟩, ⟨135, true, (355299/500000)⟩, ⟨289, true, (179011/250000)⟩, ⟨249, true, (22207/31250)⟩, ⟨35, true, (359569/500000)⟩, ⟨579, true, (79717/500000)⟩, ⟨468, true, (34073/250000)⟩, ⟨457, false, (3363/12500)⟩, ⟨569, true, (9851/62500)⟩, ⟨457, true, (94033/500000)⟩, ⟨456, true, (12279/100000)⟩, ⟨36, false, (121531/250000)⟩, ⟨345, false, (145007/500000)⟩, ⟨134, false, (869539/1000000)⟩, ⟨15, true, (126281/500000)⟩, ⟨789, true, (148387/500000)⟩, ⟨158, true, (31857/62500)⟩, ⟨136, true, (38161/125000)⟩, ⟨148, false, (368701/500000)⟩, ⟨128, true, (529427/1000000)⟩, ⟨247, true, (151097/500000)⟩, ⟨56, true, (74187/250000)⟩, ⟨49, true, (507323/1000000)⟩, ⟨14, true, (5709/12500)⟩, ⟨48, false, (375507/500000)⟩, ⟨34, false, (79319/100000)⟩, ⟨479, true, (267321/1000000)⟩, ⟨157, true, (224081/1000000)⟩, ⟨278, true, (145841/500000)⟩, ⟨156, true, (279787/1000000)⟩, ⟨345, true, (133133/1000000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (248289/1000000)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨469, false, (4612222903/12600200000)⟩, ⟨456, false, (177711237513/1000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨128, false, (25748566839/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (70987077/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 41, 42, 43, 47, 51, 52, 57, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 7, [38, 4, 69, 9, 21], ⟨358, true, (33417/250000)⟩⟩, ⟨.polynomial 83, [13, 67, 9, 0, 56], ⟨345, true, (2667/20000)⟩⟩, ⟨.polynomial 15, [83, 74, 31, 75, 49], ⟨26, true, (203963/1000000)⟩⟩, ⟨.polynomial 19, [21, 65, 67, 40, 46], ⟨146, true, (200663/1000000)⟩⟩, ⟨.polynomial 21, [41, 62, 20, 65, 48], ⟨568, true, (137371/1000000)⟩⟩, ⟨.polynomial 70, [85, 18, 84, 39, 20], ⟨79, true, (147517/1000000)⟩⟩, ⟨.polynomial 23, [85, 68, 82, 41, 49], ⟨17, true, (4939/31250)⟩⟩, ⟨.polynomial 85, [16, 88, 32, 15, 75, 38, 40], ⟨156, true, (140419/500000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (140419/500000)⟩, ⟨17, true, (4939/31250)⟩, ⟨79, true, (147517/1000000)⟩, ⟨568, true, (137371/1000000)⟩, ⟨146, true, (200663/1000000)⟩, ⟨26, true, (203963/1000000)⟩, ⟨345, true, (2667/20000)⟩, ⟨358, true, (33417/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 71, [67, 38, 31, 89, 66, 88, 40], ⟨679, true, (111089/1000000)⟩⟩, ⟨.polynomial 72, [5, 88, 71, 17, 73, 31, 65], ⟨147, true, (206501/1000000)⟩⟩, ⟨.polynomial 73, [19, 86, 35, 89, 78, 3, 55], ⟨37, true, (67197/250000)⟩⟩, ⟨.polynomial 74, [18, 81, 12, 11, 88, 47, 63], ⟨127, true, (36247/250000)⟩⟩, ⟨.polynomial 89, [19, 77, 13, 20, 65, 53, 64], ⟨145, true, (65417/500000)⟩⟩, ⟨.polynomial 30, [36, 86, 23, 77, 83, 27, 59], ⟨278, true, (18247/62500)⟩⟩, ⟨.polynomial 31, [26, 76, 82, 7, 43, 81, 33], ⟨157, true, (28073/125000)⟩⟩, ⟨.polynomial 76, [97, 75, 91, 19, 4, 76, 69], ⟨367, true, (29843/250000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (29843/250000)⟩, ⟨157, true, (28073/125000)⟩, ⟨278, true, (18247/62500)⟩, ⟨145, true, (65417/500000)⟩, ⟨127, true, (36247/250000)⟩, ⟨37, true, (67197/250000)⟩, ⟨147, true, (206501/1000000)⟩, ⟨679, true, (111089/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 77, [45, 76, 92, 40, 95, 77, 70], ⟨567, true, (11109/100000)⟩⟩, ⟨.polynomial 90, [90, 77, 81, 44, 45, 78, 43], ⟨267, true, (116611/1000000)⟩⟩, ⟨.polynomial 78, [46, 19, 88, 21, 29, 78, 68], ⟨479, true, (133977/500000)⟩⟩, ⟨.polynomial 79, [27, 78, 98, 33, 99, 14, 34], ⟨68, true, (111951/500000)⟩⟩, ⟨.polynomial 37, [17, 101, 93], ⟨24, true, (389963/1000000)⟩⟩, ⟨.polynomial 38, [21, 100, 92], ⟨25, true, (332949/1000000)⟩⟩, ⟨.polynomial 86, [79, 30, 42], ⟨34, false, (39591/50000)⟩⟩, ⟨.polynomial 91, [31, 78, 64], ⟨48, false, (375359/500000)⟩⟩]
def state60 : List Endpoint := [⟨48, false, (375359/500000)⟩, ⟨34, false, (39591/50000)⟩, ⟨25, true, (332949/1000000)⟩, ⟨24, true, (389963/1000000)⟩, ⟨68, true, (111951/500000)⟩, ⟨479, true, (133977/500000)⟩, ⟨267, true, (116611/1000000)⟩, ⟨567, true, (11109/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨48, false, (375359/500000)⟩, ⟨34, false, (39591/50000)⟩, ⟨25, true, (332949/1000000)⟩, ⟨24, true, (389963/1000000)⟩, ⟨68, true, (111951/500000)⟩, ⟨479, true, (133977/500000)⟩, ⟨267, true, (116611/1000000)⟩, ⟨567, true, (11109/100000)⟩, ⟨367, true, (29843/250000)⟩, ⟨157, true, (28073/125000)⟩, ⟨278, true, (18247/62500)⟩, ⟨145, true, (65417/500000)⟩, ⟨127, true, (36247/250000)⟩, ⟨147, true, (206501/1000000)⟩, ⟨679, true, (111089/1000000)⟩, ⟨156, true, (140419/500000)⟩, ⟨17, true, (4939/31250)⟩, ⟨79, true, (147517/1000000)⟩, ⟨568, true, (137371/1000000)⟩, ⟨345, true, (2667/20000)⟩, ⟨189, true, (93499/250000)⟩, ⟨478, true, (80573/250000)⟩, ⟨138, true, (376649/1000000)⟩, ⟨359, true, (5369/15625)⟩, ⟨259, true, (172717/500000)⟩, ⟨45, true, (187033/500000)⟩, ⟨135, true, (355299/500000)⟩, ⟨579, true, (79717/500000)⟩, ⟨468, true, (34073/250000)⟩, ⟨457, true, (94033/500000)⟩, ⟨134, false, (869539/1000000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨136, false, (2768716804769/6275000000000)⟩, ⟨348, false, (30563001/125500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 25, 26, 28, 29, 30, 32, 33, 37, 38, 41, 45, 63, 64, 66, 67, 68, 69, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [66, 16, 13], ⟨14, true, (457549/1000000)⟩⟩, ⟨.polynomial 80, [68, 5, 29], ⟨48, true, (226597/500000)⟩⟩, ⟨.polynomial 42, [68, 19, 7], ⟨49, true, (508471/1000000)⟩⟩, ⟨.polynomial 43, [68, 65, 10], ⟨56, true, (29709/100000)⟩⟩, ⟨.polynomial 44, [66, 21, 18], ⟨69, true, (175803/500000)⟩⟩, ⟨.polynomial 45, [64, 11, 56], ⟨247, true, (302611/1000000)⟩⟩, ⟨.polynomial 87, [18, 16, 53], ⟨128, true, (26497/50000)⟩⟩, ⟨.polynomial 88, [37, 45, 29], ⟨148, false, (36821/50000)⟩⟩]
def state61 : List Endpoint := [⟨148, false, (36821/50000)⟩, ⟨128, true, (26497/50000)⟩, ⟨247, true, (302611/1000000)⟩, ⟨69, true, (175803/500000)⟩, ⟨56, true, (29709/100000)⟩, ⟨49, true, (508471/1000000)⟩, ⟨48, true, (226597/500000)⟩, ⟨14, true, (457549/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 81, [63, 16, 15], ⟨357, true, (161731/500000)⟩⟩, ⟨.polynomial 47, [63, 17, 58], ⟨136, true, (76343/250000)⟩⟩, ⟨.polynomial 50, [25, 28, 58], ⟨158, true, (511209/1000000)⟩⟩, ⟨.polynomial 52, [57, 25, 56], ⟨789, true, (297089/1000000)⟩⟩, ⟨.polynomial 53, [11, 45], ⟨15, true, (12651/50000)⟩⟩, ⟨.polynomial 55, [24], ⟨134, false, (434583/500000)⟩⟩, ⟨.polynomial 82, [33], ⟨135, false, (17333/20000)⟩⟩, ⟨.polynomial 82, [41], ⟨345, false, (144701/500000)⟩⟩]
def state62 : List Endpoint := [⟨345, false, (144701/500000)⟩, ⟨135, false, (17333/20000)⟩, ⟨134, false, (434583/500000)⟩, ⟨15, true, (12651/50000)⟩, ⟨789, true, (297089/1000000)⟩, ⟨158, true, (511209/1000000)⟩, ⟨136, true, (76343/250000)⟩, ⟨357, true, (161731/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [60, 71, 12, 84, 60], ⟨36, false, (242891/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [50, 46, 82, 83, 20, 19], ⟨27, true, (7351/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [51, 47, 83, 84, 16, 82], ⟨78, true, (233307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [52, 48, 84, 85, 63, 38], ⟨357, false, (492497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [62, 38, 24, 16, 83, 70, 40], ⟨169, true, (47061/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [61, 66, 16, 25, 46, 74, 73], ⟨456, true, (61411/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [62, 10, 39, 3, 47, 75, 74], ⟨457, true, (188267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 36, 35, 17, 83, 79, 45], ⟨378, true, (19093/100000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (19093/100000)⟩, ⟨457, true, (188267/1000000)⟩, ⟨456, true, (61411/500000)⟩, ⟨169, true, (47061/250000)⟩, ⟨357, false, (492497/1000000)⟩, ⟨78, true, (233307/1000000)⟩, ⟨27, true, (7351/50000)⟩, ⟨36, false, (242891/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [55, 75, 30, 83, 48, 76, 51], ⟨569, true, (157631/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 34, 79, 16, 9, 57], ⟨457, false, (268863/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [6, 33, 34, 81, 82, 79, 47], ⟨468, true, (68149/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [64, 76, 35, 81, 50, 77, 2], ⟨579, true, (79723/500000)⟩⟩, ⟨.polynomial 56, [90, 36], ⟨35, true, (359611/500000)⟩⟩, ⟨.polynomial 59, [36, 78], ⟨135, true, (35547/50000)⟩⟩, ⟨.polynomial 60, [12, 95, 88], ⟨25, true, (16651/50000)⟩⟩, ⟨.polynomial 2, [97, 96, 8], ⟨45, true, (374267/1000000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (374267/1000000)⟩, ⟨25, true, (16651/50000)⟩, ⟨135, true, (35547/50000)⟩, ⟨35, true, (359611/500000)⟩, ⟨579, true, (79723/500000)⟩, ⟨468, true, (68149/500000)⟩, ⟨457, false, (268863/1000000)⟩, ⟨569, true, (157631/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 62, [48, 13, 79], ⟨18, true, (96871/200000)⟩⟩, ⟨.polynomial 63, [91, 90, 5], ⟨259, true, (172723/500000)⟩⟩, ⟨.polynomial 65, [88, 10, 81], ⟨138, true, (37693/100000)⟩⟩, ⟨.polynomial 67, [86, 8, 81], ⟨478, true, (161149/500000)⟩⟩, ⟨.polynomial 68, [84, 15, 81], ⟨189, true, (93561/250000)⟩⟩, ⟨.polynomial 69, [40, 102, 6, 103, 70], ⟨27, true, (73517/500000)⟩⟩, ⟨.polynomial 7, [57, 3, 94, 8, 24], ⟨358, true, (133899/1000000)⟩⟩, ⟨.polynomial 83, [10, 92, 7, 0, 81], ⟨345, true, (8343/62500)⟩⟩]
def state65 : List Endpoint := [⟨345, true, (8343/62500)⟩, ⟨358, true, (133899/1000000)⟩, ⟨27, true, (73517/500000)⟩, ⟨189, true, (93561/250000)⟩, ⟨478, true, (161149/500000)⟩, ⟨138, true, (37693/100000)⟩, ⟨259, true, (172723/500000)⟩, ⟨18, true, (96871/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨345, true, (8343/62500)⟩, ⟨27, true, (73517/500000)⟩, ⟨189, true, (93561/250000)⟩, ⟨478, true, (161149/500000)⟩, ⟨138, true, (37693/100000)⟩, ⟨259, true, (172723/500000)⟩, ⟨18, true, (96871/200000)⟩, ⟨45, true, (374267/1000000)⟩, ⟨135, true, (35547/50000)⟩, ⟨35, true, (359611/500000)⟩, ⟨579, true, (79723/500000)⟩, ⟨468, true, (68149/500000)⟩, ⟨457, false, (268863/1000000)⟩, ⟨569, true, (157631/1000000)⟩, ⟨457, true, (188267/1000000)⟩, ⟨456, true, (61411/500000)⟩, ⟨36, false, (242891/500000)⟩, ⟨15, true, (12651/50000)⟩, ⟨789, true, (297089/1000000)⟩, ⟨158, true, (511209/1000000)⟩, ⟨136, true, (76343/250000)⟩, ⟨148, false, (36821/50000)⟩, ⟨128, true, (26497/50000)⟩, ⟨247, true, (302611/1000000)⟩, ⟨56, true, (29709/100000)⟩, ⟨49, true, (508471/1000000)⟩, ⟨14, true, (457549/1000000)⟩, ⟨48, false, (375359/500000)⟩, ⟨34, false, (39591/50000)⟩, ⟨479, true, (133977/500000)⟩, ⟨157, true, (28073/125000)⟩, ⟨278, true, (18247/62500)⟩, ⟨156, true, (140419/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨156, false, (203901430115061/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (93517080263343/251000000000000)⟩, ⟨35, false, (55180806917/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (80270813369/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 23, 27, 28, 29, 30, 32, 33, 34, 36, 37, 39, 40, 41, 45, 49, 50, 55, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 19, [15, 49, 51, 32, 36], ⟨146, true, (201203/1000000)⟩⟩, ⟨.polynomial 21, [33, 46, 14, 49, 38], ⟨568, true, (68853/500000)⟩⟩, ⟨.polynomial 70, [67, 12, 66, 31, 14], ⟨79, true, (73919/500000)⟩⟩, ⟨.polynomial 23, [67, 52, 64, 33, 39], ⟨17, true, (158299/1000000)⟩⟩, ⟨.polynomial 85, [12, 70, 24, 11, 59, 30, 32], ⟨156, true, (281579/1000000)⟩⟩, ⟨.polynomial 71, [51, 30, 23, 71, 50, 70, 32], ⟨679, true, (55657/500000)⟩⟩, ⟨.polynomial 72, [5, 70, 55, 13, 57, 23, 49], ⟨147, true, (206801/1000000)⟩⟩, ⟨.polynomial 73, [15, 68, 27, 71, 62, 3, 45], ⟨37, true, (268943/1000000)⟩⟩]
def state66 : List Endpoint := [⟨37, true, (268943/1000000)⟩, ⟨147, true, (206801/1000000)⟩, ⟨679, true, (55657/500000)⟩, ⟨156, true, (281579/1000000)⟩, ⟨17, true, (158299/1000000)⟩, ⟨79, true, (73919/500000)⟩, ⟨568, true, (68853/500000)⟩, ⟨146, true, (201203/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [14, 65, 10, 9, 70, 39, 48], ⟨127, true, (2903/20000)⟩⟩, ⟨.polynomial 31, [18, 58, 64, 5, 33, 63, 25], ⟨157, true, (28109/125000)⟩⟩, ⟨.polynomial 76, [77, 57, 71, 14, 2, 58, 51], ⟨367, true, (59713/500000)⟩⟩, ⟨.polynomial 77, [35, 58, 72, 30, 75, 59, 52], ⟨567, true, (111317/1000000)⟩⟩, ⟨.polynomial 90, [70, 59, 63, 34, 35, 60, 33], ⟨267, true, (29221/250000)⟩⟩, ⟨.polynomial 79, [20, 59, 77, 24, 78, 11, 25], ⟨68, true, (224237/1000000)⟩⟩, ⟨.polynomial 80, [80, 0, 25], ⟨48, true, (90707/200000)⟩⟩, ⟨.polynomial 43, [79, 76, 3], ⟨56, true, (297317/1000000)⟩⟩]
def state67 : List Endpoint := [⟨56, true, (297317/1000000)⟩, ⟨48, true, (90707/200000)⟩, ⟨68, true, (224237/1000000)⟩, ⟨267, true, (29221/250000)⟩, ⟨567, true, (111317/1000000)⟩, ⟨367, true, (59713/500000)⟩, ⟨157, true, (28109/125000)⟩, ⟨127, true, (2903/20000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 45, [74, 3, 67], ⟨247, true, (75721/250000)⟩⟩, ⟨.polynomial 81, [72, 6, 5], ⟨357, true, (323743/1000000)⟩⟩, ⟨.polynomial 50, [13, 16, 66], ⟨158, true, (102457/200000)⟩⟩, ⟨.polynomial 52, [65, 13, 64], ⟨789, true, (148657/500000)⟩⟩, ⟨.polynomial 82, [20], ⟨135, false, (54157/62500)⟩⟩, ⟨.polynomial 82, [29], ⟨345, false, (14453/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [57, 36, 86, 87, 7, 85], ⟨78, true, (7293/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [58, 37, 87, 88, 67, 23], ⟨357, false, (492469/1000000)⟩⟩]
def state68 : List Endpoint := [⟨357, false, (492469/1000000)⟩, ⟨78, true, (7293/31250)⟩, ⟨345, false, (14453/50000)⟩, ⟨135, false, (54157/62500)⟩, ⟨789, true, (148657/500000)⟩, ⟨158, true, (102457/200000)⟩, ⟨357, true, (323743/1000000)⟩, ⟨247, true, (75721/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨357, false, (492469/1000000)⟩, ⟨78, true, (7293/31250)⟩, ⟨345, false, (14453/50000)⟩, ⟨135, false, (54157/62500)⟩, ⟨789, true, (148657/500000)⟩, ⟨158, true, (102457/200000)⟩, ⟨357, true, (323743/1000000)⟩, ⟨247, true, (75721/250000)⟩, ⟨56, true, (297317/1000000)⟩, ⟨68, true, (224237/1000000)⟩, ⟨267, true, (29221/250000)⟩, ⟨567, true, (111317/1000000)⟩, ⟨367, true, (59713/500000)⟩, ⟨157, true, (28109/125000)⟩, ⟨127, true, (2903/20000)⟩, ⟨147, true, (206801/1000000)⟩, ⟨679, true, (55657/500000)⟩, ⟨156, true, (281579/1000000)⟩, ⟨79, true, (73919/500000)⟩, ⟨568, true, (68853/500000)⟩, ⟨189, true, (93561/250000)⟩, ⟨478, true, (161149/500000)⟩, ⟨138, true, (37693/100000)⟩, ⟨259, true, (172723/500000)⟩, ⟨45, true, (374267/1000000)⟩, ⟨579, true, (79723/500000)⟩, ⟨247, false, (458831/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨45, false, (45729/100000)⟩, ⟨567, false, (186579/1000000)⟩, ⟨169, false, (592239559979/2000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 26, 27, 28, 29, 31, 34, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [34, 19, 9, 8, 52, 40, 20], ⟨169, true, (188401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [33, 5, 19, 2, 25, 44, 43], ⟨457, true, (23551/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [33, 17, 16, 9, 51, 48, 24], ⟨378, true, (38223/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [29, 44, 13, 51, 26, 45, 28], ⟨569, true, (31527/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [7, 17, 48, 10, 6, 31], ⟨457, false, (134381/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [5, 16, 17, 50, 51, 48, 26], ⟨468, true, (136301/1000000)⟩⟩, ⟨.polynomial 57, [47, 22], ⟨249, true, (177791/250000)⟩⟩, ⟨.polynomial 58, [17, 43], ⟨289, true, (358367/500000)⟩⟩]
def state69 : List Endpoint := [⟨289, true, (358367/500000)⟩, ⟨249, true, (177791/250000)⟩, ⟨468, true, (136301/1000000)⟩, ⟨457, false, (134381/500000)⟩, ⟨569, true, (31527/200000)⟩, ⟨378, true, (38223/200000)⟩, ⟨457, true, (23551/125000)⟩, ⟨169, true, (188401/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 2, [63, 62, 6], ⟨45, true, (46801/125000)⟩⟩, ⟨.polynomial 3, [65, 18, 3], ⟨48, true, (226769/500000)⟩⟩, ⟨.polynomial 65, [54, 7, 47], ⟨138, true, (75423/200000)⟩⟩, ⟨.polynomial 68, [49, 10, 46], ⟨189, true, (374401/1000000)⟩⟩, ⟨.polynomial 92, [67, 65, 2, 66, 40], ⟨78, true, (233377/1000000)⟩⟩, ⟨.polynomial 21, [30, 48, 9, 51, 43], ⟨568, true, (6897/50000)⟩⟩, ⟨.polynomial 23, [68, 53, 65, 27, 43], ⟨17, true, (79221/500000)⟩⟩, ⟨.polynomial 77, [23, 52, 66, 20, 69, 53, 48], ⟨567, true, (55739/500000)⟩⟩]
def state70 : List Endpoint := [⟨567, true, (55739/500000)⟩, ⟨17, true, (79221/500000)⟩, ⟨568, true, (6897/50000)⟩, ⟨78, true, (233377/1000000)⟩, ⟨189, true, (374401/1000000)⟩, ⟨138, true, (75423/200000)⟩, ⟨48, true, (226769/500000)⟩, ⟨45, true, (46801/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨567, true, (55739/500000)⟩, ⟨17, true, (79221/500000)⟩, ⟨568, true, (6897/50000)⟩, ⟨78, true, (233377/1000000)⟩, ⟨189, true, (374401/1000000)⟩, ⟨138, true, (75423/200000)⟩, ⟨45, true, (46801/125000)⟩, ⟨289, true, (358367/500000)⟩, ⟨249, true, (177791/250000)⟩, ⟨468, true, (136301/1000000)⟩, ⟨457, false, (134381/500000)⟩, ⟨58, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 50, 51, 52, 53, 55, 56, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 79, [6, 13, 23, 9, 24, 2, 10], ⟨68, true, (56113/250000)⟩⟩, ⟨.polynomial 43, [24, 21, 1], ⟨56, true, (148739/500000)⟩⟩, ⟨.polynomial 93, [3, 5, 16], ⟨18, true, (484819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [14, 5, 2, 1, 24, 19, 7], ⟨169, true, (94253/500000)⟩⟩]
def state71 : List Endpoint := [⟨169, true, (94253/500000)⟩, ⟨18, true, (484819/1000000)⟩, ⟨56, true, (148739/500000)⟩, ⟨68, true, (56113/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-484819/1000000),[])]
def factor3 : Polynomial := [((78199/125000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-358367/500000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-177791/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-75423/200000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-374401/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-94253/500000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-148739/500000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (1,7,8,9) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(2,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[1, 9]), (-1,[1, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (484819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((484819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (46801/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((46801/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (358367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((358367/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (177791/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((177791/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (75423/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((75423/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (374401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((374401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (94253/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((94253/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (148739/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((148739/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,7,8,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation32.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (2,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((2523/20000),(380507/1000000)), ((15617/125000),(95831/250000)), ((138993/200000),(860667/1000000)), ((138993/200000),(843449/1000000)), ((138993/200000),(26151/31250)), ((138993/200000),(435263/500000)), ((628081/1000000),(358453/500000)), ((1026577/2000000),(566739/1000000)), ((55537/250000),(93979/200000)), ((372569/1000000),(647733/1000000)), ((888107/1000000),1), ((568/3125),(48361/125000)), ((125161/1000000),(362591/1000000)), ((54869/62500),1)]

def box0 : Box := [((31/251),(97919/250000)), ((31/251),(77361/200000)), ((338291/500000),(874679/1000000)), ((338291/500000),(432799/500000)), ((338291/500000),(871457/1000000)), ((338291/500000),(220/251)), ((122763/200000),(362979/500000)), ((1026577/2000000),(29409/50000)), ((43301/200000),(478947/1000000)), ((91727/250000),(666517/1000000)), ((430651/500000),1), ((138403/1000000),(98309/250000)), ((31/251),(367867/1000000)), ((10537/12500),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(98309/250000)⟩, ⟨1,0,false,(207887/500000)⟩, ⟨2,0,false,(97919/250000)⟩, ⟨3,3,false,(432799/500000)⟩, ⟨4,1,false,(77361/200000)⟩, ⟨5,12,false,(367867/1000000)⟩, ⟨6,2,false,(874679/1000000)⟩, ⟨7,11,true,(138403/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(97919/250000)), ((31/251),(77361/200000)), ((338291/500000),(874679/1000000)), ((343651/500000),(432799/500000)), ((338291/500000),(871457/1000000)), ((338291/500000),(875661/1000000)), ((62427/100000),(90207/125000)), ((1026577/2000000),(29409/50000)), ((43301/200000),(478947/1000000)), ((183929/500000),(330909/500000)), ((430651/500000),1), ((138403/1000000),(98309/250000)), ((31/251),(367867/1000000)), ((1707/2000),1)]
def cutGroup1 : List Cut := [⟨8,13,true,(213251/250000)⟩, ⟨9,5,false,(875661/1000000)⟩, ⟨10,13,true,(1707/2000)⟩, ⟨11,9,true,(183929/500000)⟩, ⟨12,9,false,(330909/500000)⟩, ⟨13,6,true,(62427/100000)⟩, ⟨14,3,true,(343651/500000)⟩, ⟨15,6,false,(90207/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61903/500000),(97919/250000)), ((31/251),(77361/200000)), ((338291/500000),(867677/1000000)), ((343651/500000),(432799/500000)), ((338291/500000),(867677/1000000)), ((343651/500000),(875029/1000000)), ((62427/100000),(90207/125000)), ((1026577/2000000),(29409/50000)), ((43301/200000),(478947/1000000)), ((183929/500000),(330909/500000)), ((13728/15625),1), ((162777/1000000),(98309/250000)), ((61899/500000),(367867/1000000)), ((1707/2000),1)]
def cutGroup2 : List Cut := [⟨15,10,true,(13728/15625)⟩, ⟨15,11,true,(162777/1000000)⟩, ⟨16,5,true,(343651/500000)⟩, ⟨17,0,true,(61903/500000)⟩, ⟨18,2,false,(867677/1000000)⟩, ⟨19,4,false,(867677/1000000)⟩, ⟨20,5,false,(875029/1000000)⟩, ⟨21,12,true,(61899/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6251/50000),(97919/250000)), ((61899/500000),(77361/200000)), ((343651/500000),(867677/1000000)), ((343651/500000),(432799/500000)), ((343651/500000),(849221/1000000)), ((343651/500000),(875029/1000000)), ((62427/100000),(90207/125000)), ((1026577/2000000),(144121/250000)), ((43301/200000),(94929/200000)), ((183929/500000),(82351/125000)), ((13728/15625),1), ((162777/1000000),(98309/250000)), ((61899/500000),(367867/1000000)), ((1707/2000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(61899/500000)⟩, ⟨23,8,false,(94929/200000)⟩, ⟨24,4,true,(343651/500000)⟩, ⟨25,4,false,(849221/1000000)⟩, ⟨25,7,false,(144121/250000)⟩, ⟨26,9,false,(82351/125000)⟩, ⟨27,2,true,(343651/500000)⟩, ⟨28,0,true,(6251/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6251/50000),(97337/250000)), ((61999/500000),(76877/200000)), ((343651/500000),(865327/1000000)), ((343651/500000),(170667/200000)), ((343651/500000),(849221/1000000)), ((343651/500000),(875029/1000000)), ((62427/100000),(90207/125000)), ((1026577/2000000),(144121/250000)), ((43301/200000),(94929/200000)), ((183929/500000),(82351/125000)), ((13728/15625),1), ((162777/1000000),(19417/50000)), ((61999/500000),(45479/125000)), ((1707/2000),1)]
def cutGroup4 : List Cut := [⟨29,1,true,(61999/500000)⟩, ⟨0,11,false,(19417/50000)⟩, ⟨1,0,false,(97337/250000)⟩, ⟨3,3,false,(170667/200000)⟩, ⟨30,12,true,(61999/500000)⟩, ⟨4,1,false,(76877/200000)⟩, ⟨5,12,false,(45479/125000)⟩, ⟨6,2,false,(865327/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6251/50000),(97337/250000)), ((61999/500000),(76877/200000)), ((343651/500000),(865327/1000000)), ((344981/500000),(170667/200000)), ((343651/500000),(849221/1000000)), ((343651/500000),(217941/250000)), ((125329/200000),(359/500)), ((1026577/2000000),(144121/250000)), ((108499/500000),(94929/200000)), ((2963/8000),(654307/1000000)), ((13728/15625),1), ((162777/1000000),(19417/50000)), ((61999/500000),(45479/125000)), ((54429/62500),1)]
def cutGroup5 : List Cut := [⟨8,13,true,(54429/62500)⟩, ⟨9,5,false,(217941/250000)⟩, ⟨11,9,true,(2963/8000)⟩, ⟨12,9,false,(654307/1000000)⟩, ⟨13,6,true,(125329/200000)⟩, ⟨14,3,true,(344981/500000)⟩, ⟨31,8,true,(108499/500000)⟩, ⟨15,6,false,(359/500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((2509/20000),(97337/250000)), ((31153/250000),(76877/200000)), ((343651/500000),(431377/500000)), ((344981/500000),(170667/200000)), ((343651/500000),(849221/1000000)), ((344981/500000),(217941/250000)), ((125329/200000),(359/500)), ((1026577/2000000),(144121/250000)), ((108499/500000),(470989/1000000)), ((2963/8000),(654307/1000000)), ((110649/125000),1), ((43931/250000),(19417/50000)), ((31153/250000),(45479/125000)), ((54429/62500),1)]
def cutGroup6 : List Cut := [⟨15,10,true,(110649/125000)⟩, ⟨15,11,true,(43931/250000)⟩, ⟨16,5,true,(344981/500000)⟩, ⟨17,0,true,(2509/20000)⟩, ⟨18,2,false,(431377/500000)⟩, ⟨21,12,true,(31153/250000)⟩, ⟨22,1,true,(31153/250000)⟩, ⟨23,8,false,(470989/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15749/125000),(97337/250000)), ((62351/500000),(76877/200000)), ((344981/500000),(431377/500000)), ((344981/500000),(849221/1000000)), ((344981/500000),(843449/1000000)), ((344981/500000),(217941/250000)), ((125329/200000),(359/500)), ((1026577/2000000),(285647/500000)), ((108499/500000),(470989/1000000)), ((2963/8000),(653203/1000000)), ((110649/125000),1), ((43931/250000),(19417/50000)), ((31153/250000),(45479/125000)), ((54429/62500),1)]
def cutGroup7 : List Cut := [⟨24,3,false,(849221/1000000)⟩, ⟨24,4,true,(344981/500000)⟩, ⟨25,4,false,(843449/1000000)⟩, ⟨25,7,false,(285647/500000)⟩, ⟨26,9,false,(653203/1000000)⟩, ⟨27,2,true,(344981/500000)⟩, ⟨28,0,true,(15749/125000)⟩, ⟨29,1,true,(62351/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15749/125000),(380507/1000000)), ((62351/500000),(95831/250000)), ((344981/500000),(172383/200000)), ((344981/500000),(849221/1000000)), ((344981/500000),(843449/1000000)), ((344981/500000),(217941/250000)), ((125329/200000),(359/500)), ((1026577/2000000),(285647/500000)), ((108499/500000),(470989/1000000)), ((2963/8000),(653203/1000000)), ((110649/125000),1), ((43931/250000),(48361/125000)), ((125161/1000000),(362591/1000000)), ((54869/62500),1)]
def cutGroup8 : List Cut := [⟨0,11,false,(48361/125000)⟩, ⟨1,0,false,(380507/1000000)⟩, ⟨30,12,true,(62351/500000)⟩, ⟨4,1,false,(95831/250000)⟩, ⟨5,12,false,(362591/1000000)⟩, ⟨6,2,false,(172383/200000)⟩, ⟨8,12,true,(125161/1000000)⟩, ⟨8,13,true,(54869/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15749/125000),(380507/1000000)), ((62351/500000),(95831/250000)), ((344981/500000),(172383/200000)), ((138993/200000),(849221/1000000)), ((344981/500000),(843449/1000000)), ((344981/500000),(435263/500000)), ((628081/1000000),(358453/500000)), ((1026577/2000000),(285647/500000)), ((217873/1000000),(470989/1000000)), ((372569/1000000),(162641/250000)), ((888107/1000000),1), ((43931/250000),(48361/125000)), ((125161/1000000),(362591/1000000)), ((54869/62500),1)]
def cutGroup9 : List Cut := [⟨9,5,false,(435263/500000)⟩, ⟨11,9,true,(372569/1000000)⟩, ⟨12,9,false,(162641/250000)⟩, ⟨13,6,true,(628081/1000000)⟩, ⟨14,3,true,(138993/200000)⟩, ⟨31,8,true,(217873/1000000)⟩, ⟨15,6,false,(358453/500000)⟩, ⟨15,10,true,(888107/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((2523/20000),(380507/1000000)), ((15617/125000),(95831/250000)), ((344981/500000),(860667/1000000)), ((138993/200000),(843449/1000000)), ((138993/200000),(843449/1000000)), ((138993/200000),(435263/500000)), ((628081/1000000),(358453/500000)), ((1026577/2000000),(285647/500000)), ((217873/1000000),(93979/200000)), ((372569/1000000),(162641/250000)), ((888107/1000000),1), ((568/3125),(48361/125000)), ((125161/1000000),(362591/1000000)), ((54869/62500),1)]
def cutGroup10 : List Cut := [⟨15,11,true,(568/3125)⟩, ⟨16,5,true,(138993/200000)⟩, ⟨17,0,true,(2523/20000)⟩, ⟨18,2,false,(860667/1000000)⟩, ⟨22,1,true,(15617/125000)⟩, ⟨23,8,false,(93979/200000)⟩, ⟨24,3,false,(843449/1000000)⟩, ⟨24,4,true,(138993/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨32,8,true,(55537/250000)⟩, ⟨25,4,false,(26151/31250)⟩, ⟨25,7,false,(566739/1000000)⟩, ⟨26,9,false,(647733/1000000)⟩, ⟨27,2,true,(138993/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-662535424429/2000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7769689439/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-48975911609/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((22120653961/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1402655833/40000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-366853349479/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-125337039/50000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-260080872159/2000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-451030319597/2000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-150873358707/1000000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-22507/100000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1335213397/10000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-127082980483/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-32863946111/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-103015335377/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((6437646193/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((95782759203/200000000000))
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

def seeds : List Endpoint := [⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨146, false, (340230950763/1000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨368, false, (198751847857/1000000000000)⟩, ⟨136, false, (412963980101/1000000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨134, false, (170341686539/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨268, false, (50560157637/125000000000)⟩, ⟨128, false, (50631387677/62500000000)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨245, false, (95782759203/200000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨14, false, (93047/125000)⟩, ⟨36, false, (469638104763/1000000000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨34, false, (389472951157/500000000000)⟩, ⟨26, false, (34417494651/100000000000)⟩, ⟨24, false, (69745472401/125000000000)⟩, ⟨789, true, (279/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (12736405493/62500000000)⟩, ⟨569, true, (543353691/4000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (11227970797/40000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (114923056143/1000000000000)⟩, ⟨145, true, (29658313461/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (166187/500000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (138993/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (276129686177/2000000000000)⟩, ⟨134, true, (138993/200000)⟩, ⟨345, true, (6235899631/40000000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (109838181269/1000000000000)⟩, ⟨126, true, (366853349479/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (138993/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (43315917513/200000000000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨49, true, (164769198639/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (157229/500000)⟩, ⟨36, true, (662535424429/2000000000000)⟩, ⟨26, true, (63799976893/500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (294918371247/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((294918371247/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,8,9) true (98223702831/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((98223702831/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (569111371043/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((569111371043/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (97942114761/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((97942114761/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (694123146057/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((694123146057/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (340230950763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((340230950763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (109677632579/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((109677632579/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (67546401337/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((67546401337/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (198751847857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((198751847857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (412963980101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((412963980101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (33764100369/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((33764100369/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (40367660823/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((40367660823/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (170341686539/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((170341686539/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (3418059/3906250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((3418059/3906250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (50560157637/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((50560157637/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (50631387677/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((50631387677/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108392888491/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108392888491/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (95782759203/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((95782759203/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (86688979679/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((86688979679/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (33738004777/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((33738004777/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (16704059927/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((16704059927/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (142968240179/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((142968240179/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (661689/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((661689/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (93047/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((93047/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (469638104763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((469638104763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (3430640859/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((3430640859/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (389472951157/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((389472951157/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (34417494651/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((34417494651/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69745472401/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((69745472401/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (12736405493/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-12736405493/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,6,9) false (543353691/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-543353691/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (11227970797/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-11227970797/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (114923056143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-114923056143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (29658313461/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-29658313461/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (166187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-166187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (138993/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138993/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (276129686177/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-276129686177/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (138993/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-138993/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6235899631/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6235899631/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (109838181269/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-109838181269/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (366853349479/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-366853349479/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (138993/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-138993/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (43315917513/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-43315917513/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (164769198639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-164769198639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (157229/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-157229/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (662535424429/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-662535424429/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (63799976893/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-63799976893/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(-1,[456, 167]), (1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(1,[27, 567]), (-1,[57, 267]), (-1,[67, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 6 3 1 7 8
def clause : Clause := [[(-1,[137, 468]), (-1,[178, 346]), (1,[378, 146]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 9 3 1 6 7
def clause : Clause := [[(1,[136, 579]), (-1,[167, 359]), (-1,[367, 159]), (-1,[137, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 4 5 8 9
def clause : Clause := [[(-1,[458, 679]), (-1,[589, 467]), (1,[489, 567]), (-1,[459, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 2 4 7 9
def clause : Clause := [[(-1,[247, 689]), (1,[479, 268]), (-1,[279, 468]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 4 5 7
def clause : Clause := [[(-1,[45, 789]), (1,[457, 89]), (-1,[57, 489]), (-1,[47, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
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
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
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
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (-1,[689]), (-1,[679]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (7,8,9) 6
def clause : Clause := [[(1,[789]), (-1,[678]), (-1,[689]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [[(-1,[24, 57]), (-1,[25, 47]), (1,[27, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (-1,[368, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(1,[567, 48]), (-1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 5 4 1 6 7
def clause : Clause := [[(-1,[146, 57]), (-1,[167, 45]), (-1,[467, 15]), (1,[147, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 2 7 8 9
def clause : Clause := [[(1,[278, 69]), (-1,[789, 26]), (-1,[289, 67]), (-1,[279, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 7 1 6 8 9
def clause : Clause := [[(-1,[168, 479]), (-1,[689, 147]), (-1,[189, 467]), (1,[169, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (1,[368, 189]), (-1,[389, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportQuad (5,0,6,4) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(-1,[168, 49]), (-1,[689, 14]), (-1,[189, 46]), (1,[169, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 5 0 1 8 9
def clause : Clause := [[(-1,[18, 459]), (-1,[189, 45]), (1,[89, 145]), (1,[19, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (-1,[356, 78]), (-1,[56, 378]), (1,[36, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(1,[456]), (-1,[469]), (-1,[459]), (1,[569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (1,[69]), (-1,[49]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 5 1 6 8 9
def clause : Clause := [[(-1,[168, 59]), (-1,[689, 15]), (-1,[189, 56]), (1,[169, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (-1,[467, 138]), (1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,4,7,8,9⟩
def clause : Clause := [[(-1,[467, 689]), (1,[468, 679]), (-1,[469, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    signed_clause hs C87.terms (by
      have h := p.upper_area.2
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (5,0,6,4) [7] true 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    signed_clause hs C105.terms (by simpa [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C106.terms (by
      have h := p.upper_area.1
      norm_num [C106.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 77, 65], ⟨24, true, (313599/1000000)⟩⟩, ⟨.polynomial 1, [80, 78, 55], ⟨34, true, (140583/250000)⟩⟩, ⟨.polynomial 2, [81, 76, 53], ⟨35, true, (703267/1000000)⟩⟩, ⟨.polynomial 3, [79, 76, 46], ⟨45, true, (300923/1000000)⟩⟩, ⟨.polynomial 4, [25, 77, 74], ⟨567, false, (171421/1000000)⟩⟩, ⟨.polynomial 5, [4, 64, 86, 68, 21], ⟨29, true, (114153/1000000)⟩⟩, ⟨.polynomial 6, [62, 53, 59, 58, 18], ⟨358, true, (126953/1000000)⟩⟩, ⟨.polynomial 7, [85, 72, 84, 73, 35], ⟨146, true, (21031/125000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (21031/125000)⟩, ⟨358, true, (126953/1000000)⟩, ⟨29, true, (114153/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨45, true, (300923/1000000)⟩, ⟨35, true, (703267/1000000)⟩, ⟨34, true, (140583/250000)⟩, ⟨24, true, (313599/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 71, 83, 73, 36], ⟨469, true, (853/5000)⟩⟩, ⟨.polynomial 9, [83, 2, 81, 60, 34], ⟨568, true, (116551/1000000)⟩⟩, ⟨.polynomial 10, [78, 45, 70, 58, 19], ⟨127, true, (131389/1000000)⟩⟩, ⟨.polynomial 11, [66, 49, 57, 55, 21], ⟨149, true, (125583/1000000)⟩⟩, ⟨.polynomial 12, [67, 47, 60, 4, 21], ⟨147, true, (48599/250000)⟩⟩, ⟨.polynomial 13, [65, 48, 61, 52, 22], ⟨157, true, (5493/25000)⟩⟩, ⟨.polynomial 14, [91, 76, 88, 79, 21], ⟨26, true, (25609/125000)⟩⟩, ⟨.polynomial 14, [92, 77, 89, 80, 42], ⟨456, true, (50259/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (50259/500000)⟩, ⟨26, true, (25609/125000)⟩, ⟨157, true, (5493/25000)⟩, ⟨147, true, (48599/250000)⟩, ⟨149, true, (125583/1000000)⟩, ⟨127, true, (131389/1000000)⟩, ⟨568, true, (116551/1000000)⟩, ⟨469, true, (853/5000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [90, 47, 86, 6, 11], ⟨68, true, (42919/200000)⟩⟩, ⟨.polynomial 16, [82, 52, 77, 57, 22], ⟨267, true, (62849/500000)⟩⟩, ⟨.polynomial 17, [67, 48, 63, 52, 26], ⟨169, true, (87033/500000)⟩⟩, ⟨.polynomial 18, [3, 54, 59, 58, 14], ⟨146, true, (206819/1000000)⟩⟩, ⟨.polynomial 19, [0, 50, 11, 54, 22], ⟨468, true, (2467/20000)⟩⟩, ⟨.polynomial 20, [60, 51, 58, 55, 23], ⟨568, true, (27227/200000)⟩⟩, ⟨.polynomial 21, [95, 4, 92, 83, 17], ⟨27, true, (14831/125000)⟩⟩, ⟨.polynomial 22, [96, 58, 93, 9, 18], ⟨17, true, (84829/500000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (84829/500000)⟩, ⟨27, true, (14831/125000)⟩, ⟨568, true, (27227/200000)⟩, ⟨468, true, (2467/20000)⟩, ⟨146, true, (206819/1000000)⟩, ⟨169, true, (87033/500000)⟩, ⟨267, true, (62849/500000)⟩, ⟨68, true, (42919/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [18, 56, 95, 81, 42], ⟨129, true, (111191/1000000)⟩⟩, ⟨.polynomial 24, [96, 61, 94, 63, 26], ⟨59, true, (170007/1000000)⟩⟩, ⟨.polynomial 25, [75, 102, 61, 24, 74, 103, 49], ⟨367, true, (29183/250000)⟩⟩, ⟨.polynomial 26, [79, 97, 76, 100, 78, 3, 30], ⟨37, true, (271479/1000000)⟩⟩, ⟨.polynomial 27, [66, 0, 74, 101, 78, 4, 38], ⟨79, true, (63727/500000)⟩⟩, ⟨.polynomial 28, [58, 94, 86, 69, 87, 8, 33], ⟨278, true, (146891/500000)⟩⟩, ⟨.polynomial 29, [78, 9, 63, 84, 77, 70, 35], ⟨378, true, (147719/1000000)⟩⟩, ⟨.polynomial 30, [66, 81, 4, 69, 79, 68, 40], ⟨579, true, (13173/100000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (13173/100000)⟩, ⟨378, true, (147719/1000000)⟩, ⟨278, true, (146891/500000)⟩, ⟨79, true, (63727/500000)⟩, ⟨37, true, (271479/1000000)⟩, ⟨367, true, (29183/250000)⟩, ⟨59, true, (170007/1000000)⟩, ⟨129, true, (111191/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [29, 67, 83, 8, 106, 80, 56], ⟨157, true, (228109/1000000)⟩⟩, ⟨.polynomial 32, [21, 15, 8, 73, 96, 68, 49], ⟨679, true, (104559/1000000)⟩⟩, ⟨.polynomial 33, [90, 69, 78, 7, 86, 74, 46], ⟨567, true, (113231/1000000)⟩⟩, ⟨.polynomial 34, [77, 1, 71, 75, 76, 66, 30], ⟨489, true, (217737/1000000)⟩⟩, ⟨.polynomial 35, [100, 66, 94, 15, 99, 67, 50], ⟨479, true, (252077/1000000)⟩⟩, ⟨.polynomial 36, [33, 66, 110, 1, 113, 73, 55], ⟨457, true, (142069/1000000)⟩⟩, ⟨.polynomial 37, [23, 115, 103], ⟨24, true, (48859/125000)⟩⟩, ⟨.polynomial 38, [16, 112, 100], ⟨25, true, (38081/125000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (38081/125000)⟩, ⟨24, true, (48859/125000)⟩, ⟨457, true, (142069/1000000)⟩, ⟨479, true, (252077/1000000)⟩, ⟨489, true, (217737/1000000)⟩, ⟨567, true, (113231/1000000)⟩, ⟨679, true, (104559/1000000)⟩, ⟨157, true, (228109/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (38081/125000)⟩, ⟨24, true, (48859/125000)⟩, ⟨457, true, (142069/1000000)⟩, ⟨479, true, (252077/1000000)⟩, ⟨567, true, (113231/1000000)⟩, ⟨679, true, (104559/1000000)⟩, ⟨157, true, (228109/1000000)⟩, ⟨579, true, (13173/100000)⟩, ⟨378, true, (147719/1000000)⟩, ⟨278, true, (146891/500000)⟩, ⟨79, true, (63727/500000)⟩, ⟨367, true, (29183/250000)⟩, ⟨59, true, (170007/1000000)⟩, ⟨17, true, (84829/500000)⟩, ⟨568, true, (27227/200000)⟩, ⟨468, true, (2467/20000)⟩, ⟨146, true, (206819/1000000)⟩, ⟨169, true, (87033/500000)⟩, ⟨267, true, (62849/500000)⟩, ⟨68, true, (42919/200000)⟩, ⟨147, true, (48599/250000)⟩, ⟨127, true, (131389/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨34, true, (140583/250000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨136, false, (412963980101/1000000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨128, false, (50631387677/62500000000)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨245, false, (95782759203/200000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨34, false, (389472951157/500000000000)⟩, ⟨24, false, (69745472401/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (12736405493/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (11227970797/40000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (166187/500000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6235899631/40000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (662535424429/2000000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 27, 29, 35, 38, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 68, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 85, 88, 90, 91, 93, 96, 98, 101, 102, 103, 105, 107, 110, 111, 112, 113, 116, 117, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [74, 41, 30], ⟨45, false, (433287/1000000)⟩⟩, ⟨.polynomial 40, [74, 73, 3], ⟨45, true, (328069/1000000)⟩⟩, ⟨.polynomial 40, [1, 75, 74], ⟨457, false, (247287/1000000)⟩⟩, ⟨.polynomial 41, [76, 16, 23], ⟨14, true, (228527/500000)⟩⟩, ⟨.polynomial 42, [78, 23, 19], ⟨48, true, (86189/200000)⟩⟩, ⟨.polynomial 43, [78, 15, 8], ⟨49, true, (472531/1000000)⟩⟩, ⟨.polynomial 44, [78, 75, 10], ⟨56, true, (299231/1000000)⟩⟩, ⟨.polynomial 45, [76, 17, 12], ⟨69, true, (325013/1000000)⟩⟩]
def state5 : List Endpoint := [⟨69, true, (325013/1000000)⟩, ⟨56, true, (299231/1000000)⟩, ⟨49, true, (472531/1000000)⟩, ⟨48, true, (86189/200000)⟩, ⟨14, true, (228527/500000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, true, (328069/1000000)⟩, ⟨45, false, (433287/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [75, 26, 62], ⟨247, true, (155849/500000)⟩⟩, ⟨.polynomial 47, [73, 72, 16], ⟨259, true, (31773/100000)⟩⟩, ⟨.polynomial 48, [68, 21, 60], ⟨136, true, (75683/250000)⟩⟩, ⟨.polynomial 49, [69, 19, 59], ⟨138, true, (333719/1000000)⟩⟩, ⟨.polynomial 50, [28, 27, 61], ⟨148, true, (423169/1000000)⟩⟩, ⟨.polynomial 51, [67, 28, 60], ⟨478, true, (6187/20000)⟩⟩, ⟨.polynomial 52, [18, 28, 61], ⟨578, true, (171183/500000)⟩⟩, ⟨.polynomial 53, [64, 32, 61], ⟨189, true, (180033/500000)⟩⟩]
def state6 : List Endpoint := [⟨189, true, (180033/500000)⟩, ⟨578, true, (171183/500000)⟩, ⟨478, true, (6187/20000)⟩, ⟨148, true, (423169/1000000)⟩, ⟨138, true, (333719/1000000)⟩, ⟨136, true, (75683/250000)⟩, ⟨259, true, (31773/100000)⟩, ⟨247, true, (155849/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [63, 21, 62], ⟨789, true, (290559/1000000)⟩⟩, ⟨.polynomial 55, [13, 16], ⟨15, true, (26347/100000)⟩⟩, ⟨.polynomial 56, [5, 43], ⟨489, true, (44003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [62, 79, 12, 94, 62], ⟨36, false, (46543/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [19, 22, 92, 93, 21, 20], ⟨27, true, (29857/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [20, 23, 93, 94, 16, 92], ⟨78, true, (15091/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,9, true⟩, [21, 24, 94, 95, 16, 34], ⟨79, true, (137913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [22, 25, 95, 96, 68, 60], ⟨247, false, (421237/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (421237/1000000)⟩, ⟨79, true, (137913/1000000)⟩, ⟨78, true, (15091/62500)⟩, ⟨27, true, (29857/200000)⟩, ⟨36, false, (46543/100000)⟩, ⟨489, true, (44003/200000)⟩, ⟨15, true, (26347/100000)⟩, ⟨789, true, (290559/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [23, 26, 96, 97, 67, 86], ⟨357, false, (228013/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [24, 27, 97, 98, 67, 54], ⟨478, false, (106181/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [25, 28, 98, 99, 66, 82], ⟨578, false, (456709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 41, 46, 20, 97, 79, 11], ⟨169, true, (94341/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 74, 20, 47, 26, 84, 83], ⟨456, true, (59109/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 12, 6, 7, 27, 85, 84], ⟨457, true, (171789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 50, 51, 21, 98, 91, 18], ⟨378, true, (179527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [67, 51, 52, 22, 21, 86, 83], ⟨579, true, (143379/1000000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (143379/1000000)⟩, ⟨378, true, (179527/1000000)⟩, ⟨457, true, (171789/1000000)⟩, ⟨456, true, (59109/500000)⟩, ⟨169, true, (94341/500000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨357, false, (228013/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [8, 86, 50, 99, 22, 87, 0], ⟨569, true, (76869/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [67, 16, 96, 42, 67], ⟨278, false, (98293/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [68, 17, 97, 43, 100, 15], ⟨479, true, (31729/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 39, 46, 95, 96, 91, 21], ⟨468, true, (137121/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [67, 86, 47, 94, 95, 88, 3], ⟨579, true, (32117/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [11, 84, 1, 91, 28, 46], ⟨267, true, (132579/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 7,9, true⟩, [12, 85, 2, 92, 3, 21], ⟨679, true, (59601/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 0,9, false⟩, [64, 85, 11, 88, 109, 77], ⟨69, false, (104193/200000)⟩⟩]
def state9 : List Endpoint := [⟨69, false, (104193/200000)⟩, ⟨679, true, (59601/500000)⟩, ⟨267, true, (132579/1000000)⟩, ⟨579, true, (32117/200000)⟩, ⟨468, true, (137121/1000000)⟩, ⟨479, true, (31729/125000)⟩, ⟨278, false, (98293/200000)⟩, ⟨569, true, (76869/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨69, false, (104193/200000)⟩, ⟨679, true, (59601/500000)⟩, ⟨267, true, (132579/1000000)⟩, ⟨579, true, (32117/200000)⟩, ⟨468, true, (137121/1000000)⟩, ⟨479, true, (31729/125000)⟩, ⟨278, false, (98293/200000)⟩, ⟨569, true, (76869/500000)⟩, ⟨378, true, (179527/1000000)⟩, ⟨457, true, (171789/1000000)⟩, ⟨456, true, (59109/500000)⟩, ⟨169, true, (94341/500000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨357, false, (228013/500000)⟩, ⟨247, false, (421237/1000000)⟩, ⟨79, true, (137913/1000000)⟩, ⟨78, true, (15091/62500)⟩, ⟨27, true, (29857/200000)⟩, ⟨36, false, (46543/100000)⟩, ⟨489, true, (44003/200000)⟩, ⟨15, true, (26347/100000)⟩, ⟨578, true, (171183/500000)⟩, ⟨136, true, (75683/250000)⟩, ⟨56, true, (299231/1000000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨24, true, (48859/125000)⟩, ⟨567, true, (113231/1000000)⟩, ⟨157, true, (228109/1000000)⟩, ⟨278, true, (146891/500000)⟩, ⟨17, true, (84829/500000)⟩, ⟨568, true, (27227/200000)⟩, ⟨146, true, (206819/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨34, true, (140583/250000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨136, false, (412963980101/1000000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨128, false, (50631387677/62500000000)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨34, false, (389472951157/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (12736405493/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (11227970797/40000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6235899631/40000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (662535424429/2000000000000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 33, 37, 39, 41, 44, 46, 49, 53, 54, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 57, [64, 1], ⟨249, true, (179763/250000)⟩⟩, ⟨.polynomial 58, [3, 58], ⟨289, true, (732429/1000000)⟩⟩, ⟨.polynomial 59, [30, 62], ⟨135, true, (713081/1000000)⟩⟩, ⟨.polynomial 60, [21, 83, 76], ⟨25, true, (67057/200000)⟩⟩, ⟨.polynomial 2, [87, 28, 73], ⟨35, true, (361749/500000)⟩⟩, ⟨.polynomial 3, [86, 85, 14], ⟨45, true, (357789/1000000)⟩⟩, ⟨.polynomial 61, [87, 22, 11], ⟨49, true, (96949/200000)⟩⟩, ⟨.polynomial 62, [38, 24, 65], ⟨18, true, (252057/500000)⟩⟩]
def state10 : List Endpoint := [⟨18, true, (252057/500000)⟩, ⟨49, true, (96949/200000)⟩, ⟨45, true, (357789/1000000)⟩, ⟨35, true, (361749/500000)⟩, ⟨25, true, (67057/200000)⟩, ⟨135, true, (713081/1000000)⟩, ⟨289, true, (732429/1000000)⟩, ⟨249, true, (179763/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [83, 10, 72], ⟨247, true, (318579/1000000)⟩⟩, ⟨.polynomial 64, [82, 81, 12], ⟨259, true, (69317/200000)⟩⟩, ⟨.polynomial 65, [79, 77, 17], ⟨359, true, (169869/500000)⟩⟩, ⟨.polynomial 66, [79, 19, 69], ⟨138, true, (365527/1000000)⟩⟩, ⟨.polynomial 67, [45, 16, 71], ⟨148, true, (21847/50000)⟩⟩, ⟨.polynomial 68, [72, 24, 69], ⟨189, true, (187341/500000)⟩⟩, ⟨.polynomial 69, [71, 15, 70], ⟨789, true, (152601/500000)⟩⟩, ⟨.polynomial 70, [42, 95, 11, 96, 41], ⟨27, true, (155861/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (155861/1000000)⟩, ⟨789, true, (152601/500000)⟩, ⟨189, true, (187341/500000)⟩, ⟨148, true, (21847/50000)⟩, ⟨138, true, (365527/1000000)⟩, ⟨359, true, (169869/500000)⟩, ⟨259, true, (69317/200000)⟩, ⟨247, true, (318579/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 71, [91, 21, 15, 80, 31], ⟨469, true, (214791/1000000)⟩⟩, ⟨.polynomial 14, [99, 91, 41, 92, 59], ⟨26, true, (108007/500000)⟩⟩, ⟨.polynomial 15, [42, 75, 95, 50, 52], ⟨68, true, (59049/250000)⟩⟩, ⟨.polynomial 17, [42, 75, 86, 78, 57], ⟨368, true, (25867/200000)⟩⟩, ⟨.polynomial 18, [30, 80, 84, 83, 54], ⟨146, true, (108211/500000)⟩⟩, ⟨.polynomial 19, [0, 77, 4, 80, 59], ⟨468, true, (140931/1000000)⟩⟩, ⟨.polynomial 20, [85, 78, 29, 81, 60], ⟨568, true, (28397/200000)⟩⟩, ⟨.polynomial 72, [104, 26, 103, 28, 48], ⟨79, true, (77927/500000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (77927/500000)⟩, ⟨568, true, (28397/200000)⟩, ⟨468, true, (140931/1000000)⟩, ⟨146, true, (108211/500000)⟩, ⟨368, true, (25867/200000)⟩, ⟨68, true, (59049/250000)⟩, ⟨26, true, (108007/500000)⟩, ⟨469, true, (214791/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [104, 84, 101, 53, 58], ⟨17, true, (174209/1000000)⟩⟩, ⟨.polynomial 73, [16, 82, 55, 89, 38], ⟨267, true, (67043/500000)⟩⟩, ⟨.polynomial 74, [25, 11, 98, 46, 72], ⟨479, true, (34273/125000)⟩⟩, ⟨.polynomial 75, [84, 62, 35, 109, 7, 108, 80], ⟨367, true, (24489/200000)⟩⟩, ⟨.polynomial 76, [85, 22, 50, 110, 5, 109, 81], ⟨567, true, (59181/500000)⟩⟩, ⟨.polynomial 77, [86, 22, 14, 111, 85, 110, 82], ⟨679, true, (124097/1000000)⟩⟩, ⟨.polynomial 78, [9, 110, 90, 24, 94, 51, 82], ⟨147, true, (108981/500000)⟩⟩, ⟨.polynomial 79, [16, 13, 29, 108, 103, 12, 31], ⟨278, true, (299463/1000000)⟩⟩]
def state13 : List Endpoint := [⟨278, true, (299463/1000000)⟩, ⟨147, true, (108981/500000)⟩, ⟨679, true, (124097/1000000)⟩, ⟨567, true, (59181/500000)⟩, ⟨367, true, (24489/200000)⟩, ⟨479, true, (34273/125000)⟩, ⟨267, true, (67043/500000)⟩, ⟨17, true, (174209/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 80, [24, 104, 18, 16, 110, 0, 81], ⟨127, true, (153573/1000000)⟩⟩, ⟨.polynomial 81, [93, 104, 97, 30, 2, 102, 47], ⟨146, true, (110833/500000)⟩⟩, ⟨.polynomial 28, [19, 109, 32, 98, 106, 12, 74], ⟨278, true, (78953/250000)⟩⟩, ⟨.polynomial 28, [20, 110, 33, 99, 107, 13, 41], ⟨469, true, (223019/1000000)⟩⟩, ⟨.polynomial 82, [95, 9, 92, 5, 22, 100, 49], ⟨169, true, (37961/200000)⟩⟩, ⟨.polynomial 31, [32, 97, 106, 12, 61, 105, 56], ⟨157, true, (119583/500000)⟩⟩, ⟨.polynomial 83, [29, 24, 110, 25, 37, 96, 85], ⟨479, true, (140027/500000)⟩⟩, ⟨.polynomial 34, [105, 9, 100, 103, 104, 96, 73], ⟨489, true, (228337/1000000)⟩⟩]
def state14 : List Endpoint := [⟨489, true, (228337/1000000)⟩, ⟨479, true, (140027/500000)⟩, ⟨157, true, (119583/500000)⟩, ⟨169, true, (37961/200000)⟩, ⟨469, true, (223019/1000000)⟩, ⟨278, true, (78953/250000)⟩, ⟨146, true, (110833/500000)⟩, ⟨127, true, (153573/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨489, true, (228337/1000000)⟩, ⟨479, true, (140027/500000)⟩, ⟨157, true, (119583/500000)⟩, ⟨169, true, (37961/200000)⟩, ⟨469, true, (223019/1000000)⟩, ⟨278, true, (78953/250000)⟩, ⟨146, true, (110833/500000)⟩, ⟨127, true, (153573/1000000)⟩, ⟨147, true, (108981/500000)⟩, ⟨679, true, (124097/1000000)⟩, ⟨567, true, (59181/500000)⟩, ⟨367, true, (24489/200000)⟩, ⟨267, true, (67043/500000)⟩, ⟨17, true, (174209/1000000)⟩, ⟨79, true, (77927/500000)⟩, ⟨568, true, (28397/200000)⟩, ⟨468, true, (140931/1000000)⟩, ⟨368, true, (25867/200000)⟩, ⟨26, true, (108007/500000)⟩, ⟨27, true, (155861/1000000)⟩, ⟨789, true, (152601/500000)⟩, ⟨138, true, (365527/1000000)⟩, ⟨359, true, (169869/500000)⟩, ⟨259, true, (69317/200000)⟩, ⟨45, true, (357789/1000000)⟩, ⟨135, true, (713081/1000000)⟩, ⟨579, true, (32117/200000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨357, false, (228013/500000)⟩, ⟨247, false, (421237/1000000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨136, false, (412963980101/1000000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨34, false, (389472951157/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (12736405493/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6235899631/40000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (662535424429/2000000000000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 25, 28, 29, 30, 34, 37, 43, 52, 53, 54, 55, 65, 66, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [24, 54, 76, 16, 77, 15, 31], ⟨68, true, (240957/1000000)⟩⟩, ⟨.polynomial 36, [25, 21, 77, 1, 78, 59, 47], ⟨457, true, (86161/500000)⟩⟩, ⟨.polynomial 37, [20, 80, 73], ⟨24, true, (201007/500000)⟩⟩, ⟨.polynomial 38, [22, 79, 72], ⟨25, true, (341861/1000000)⟩⟩, ⟨.polynomial 40, [81, 80, 2], ⟨45, true, (179161/500000)⟩⟩, ⟨.polynomial 41, [82, 18, 13], ⟨14, true, (485171/1000000)⟩⟩, ⟨.polynomial 42, [84, 5, 22], ⟨48, true, (59361/125000)⟩⟩, ⟨.polynomial 43, [84, 21, 8], ⟨49, true, (132227/250000)⟩⟩]
def state15 : List Endpoint := [⟨49, true, (132227/250000)⟩, ⟨48, true, (59361/125000)⟩, ⟨14, true, (485171/1000000)⟩, ⟨45, true, (179161/500000)⟩, ⟨25, true, (341861/1000000)⟩, ⟨24, true, (201007/500000)⟩, ⟨457, true, (86161/500000)⟩, ⟨68, true, (240957/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [84, 81, 18], ⟨56, true, (152181/500000)⟩⟩, ⟨.polynomial 85, [22, 82, 66], ⟨16, true, (360209/1000000)⟩⟩, ⟨.polynomial 46, [81, 22, 70], ⟨247, true, (160043/500000)⟩⟩, ⟨.polynomial 48, [75, 22, 68], ⟨136, true, (61689/200000)⟩⟩, ⟨.polynomial 86, [29, 75, 65], ⟨389, true, (63067/200000)⟩⟩, ⟨.polynomial 50, [19, 29, 69], ⟨148, true, (455597/1000000)⟩⟩, ⟨.polynomial 52, [24, 29, 68], ⟨578, true, (353347/1000000)⟩⟩, ⟨.polynomial 53, [71, 18, 68], ⟨189, true, (75161/200000)⟩⟩]
def state16 : List Endpoint := [⟨189, true, (75161/200000)⟩, ⟨578, true, (353347/1000000)⟩, ⟨148, true, (455597/1000000)⟩, ⟨389, true, (63067/200000)⟩, ⟨136, true, (61689/200000)⟩, ⟨247, true, (160043/500000)⟩, ⟨16, true, (360209/1000000)⟩, ⟨56, true, (152181/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [70, 25, 69], ⟨789, true, (310097/1000000)⟩⟩, ⟨.polynomial 55, [11, 49], ⟨15, true, (279679/1000000)⟩⟩, ⟨.polynomial 56, [4, 53], ⟨489, true, (379/1600)⟩⟩, ⟨.polynomial 87, [44], ⟨345, false, (286919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [71, 85, 11, 99, 71], ⟨36, false, (460299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [53, 19, 97, 98, 18, 17], ⟨27, true, (9979/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [54, 20, 98, 99, 15, 97], ⟨78, true, (31361/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [71, 38, 22, 14, 97, 82, 7], ⟨169, true, (98029/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (98029/500000)⟩, ⟨78, true, (31361/125000)⟩, ⟨27, true, (9979/62500)⟩, ⟨36, false, (460299/1000000)⟩, ⟨345, false, (286919/1000000)⟩, ⟨489, true, (379/1600)⟩, ⟨15, true, (279679/1000000)⟩, ⟨789, true, (310097/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 7, 38, 1, 19, 86, 85], ⟨457, true, (46977/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 33, 32, 14, 97, 91, 46], ⟨378, true, (193597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [56, 86, 38, 97, 49, 87, 52], ⟨569, true, (163907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [71, 10, 95, 32, 71], ⟨278, false, (471927/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [69, 85, 39, 92, 50, 87, 1], ⟨579, true, (82267/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [57, 83, 45, 89, 18, 34], ⟨267, true, (139239/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,7, false⟩, [58, 84, 46, 90, 5, 15], ⟨567, true, (29629/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 7,9, true⟩, [59, 85, 47, 91, 32, 14], ⟨679, true, (64611/500000)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (64611/500000)⟩, ⟨567, true, (29629/250000)⟩, ⟨267, true, (139239/1000000)⟩, ⟨579, true, (82267/500000)⟩, ⟨278, false, (471927/1000000)⟩, ⟨569, true, (163907/1000000)⟩, ⟨378, true, (193597/1000000)⟩, ⟨457, true, (46977/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨679, true, (64611/500000)⟩, ⟨567, true, (29629/250000)⟩, ⟨267, true, (139239/1000000)⟩, ⟨579, true, (82267/500000)⟩, ⟨278, false, (471927/1000000)⟩, ⟨569, true, (163907/1000000)⟩, ⟨378, true, (193597/1000000)⟩, ⟨457, true, (46977/250000)⟩, ⟨169, true, (98029/500000)⟩, ⟨78, true, (31361/125000)⟩, ⟨27, true, (9979/62500)⟩, ⟨36, false, (460299/1000000)⟩, ⟨345, false, (286919/1000000)⟩, ⟨489, true, (379/1600)⟩, ⟨15, true, (279679/1000000)⟩, ⟨389, true, (63067/200000)⟩, ⟨136, true, (61689/200000)⟩, ⟨16, true, (360209/1000000)⟩, ⟨56, true, (152181/500000)⟩, ⟨49, true, (132227/250000)⟩, ⟨14, true, (485171/1000000)⟩, ⟨24, true, (201007/500000)⟩, ⟨479, true, (140027/500000)⟩, ⟨157, true, (119583/500000)⟩, ⟨469, true, (223019/1000000)⟩, ⟨278, true, (78953/250000)⟩, ⟨146, true, (110833/500000)⟩, ⟨17, true, (174209/1000000)⟩, ⟨568, true, (28397/200000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨357, false, (228013/500000)⟩, ⟨247, false, (421237/1000000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨136, false, (412963980101/1000000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨34, false, (389472951157/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6235899631/40000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (662535424429/2000000000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 22, 23, 24, 26, 29, 33, 34, 36, 37, 38, 45, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [61, 0], ⟨249, true, (45567/62500)⟩⟩, ⟨.polynomial 58, [3, 57], ⟨289, true, (739089/1000000)⟩⟩, ⟨.polynomial 59, [3, 61], ⟨135, true, (359183/500000)⟩⟩, ⟨.polynomial 60, [13, 79, 73], ⟨25, true, (5401/15625)⟩⟩, ⟨.polynomial 2, [83, 22, 70], ⟨35, true, (728629/1000000)⟩⟩, ⟨.polynomial 3, [82, 81, 12], ⟨45, true, (93477/250000)⟩⟩, ⟨.polynomial 4, [82, 80, 7], ⟨56, true, (76129/250000)⟩⟩, ⟨.polynomial 62, [34, 16, 64], ⟨18, true, (518097/1000000)⟩⟩]
def state19 : List Endpoint := [⟨18, true, (518097/1000000)⟩, ⟨56, true, (76129/250000)⟩, ⟨45, true, (93477/250000)⟩, ⟨35, true, (728629/1000000)⟩, ⟨25, true, (5401/15625)⟩, ⟨135, true, (359183/500000)⟩, ⟨289, true, (739089/1000000)⟩, ⟨249, true, (45567/62500)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [80, 10, 69], ⟨247, true, (325239/1000000)⟩⟩, ⟨.polynomial 64, [79, 78, 12], ⟨259, true, (175267/500000)⟩⟩, ⟨.polynomial 65, [76, 74, 15], ⟨359, true, (349907/1000000)⟩⟩, ⟨.polynomial 66, [76, 17, 68], ⟨138, true, (379597/1000000)⟩⟩, ⟨.polynomial 88, [13, 40, 68], ⟨578, true, (353501/1000000)⟩⟩, ⟨.polynomial 68, [71, 21, 68], ⟨189, true, (191029/500000)⟩⟩, ⟨.polynomial 69, [70, 14, 69], ⟨789, true, (157611/500000)⟩⟩, ⟨.polynomial 70, [36, 91, 11, 92, 49], ⟨27, true, (1003/6250)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (1003/6250)⟩, ⟨789, true, (157611/500000)⟩, ⟨189, true, (191029/500000)⟩, ⟨578, true, (353501/1000000)⟩, ⟨138, true, (379597/1000000)⟩, ⟨359, true, (349907/1000000)⟩, ⟨259, true, (175267/500000)⟩, ⟨247, true, (325239/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 89, [30, 82, 9, 13, 69], ⟨156, true, (57077/200000)⟩⟩, ⟨.polynomial 14, [95, 88, 10, 89, 59], ⟨26, true, (54731/250000)⟩⟩, ⟨.polynomial 19, [44, 73, 42, 76, 56], ⟨468, true, (72667/500000)⟩⟩, ⟨.polynomial 20, [2, 74, 24, 77, 57], ⟨568, true, (146839/1000000)⟩⟩, ⟨.polynomial 72, [97, 23, 96, 42, 53], ⟨79, true, (167201/1000000)⟩⟩, ⟨.polynomial 22, [97, 80, 95, 44, 56], ⟨17, true, (11263/62500)⟩⟩, ⟨.polynomial 73, [13, 78, 47, 83, 52], ⟨267, true, (8773/62500)⟩⟩, ⟨.polynomial 90, [30, 82, 84, 46, 58], ⟨147, true, (231697/1000000)⟩⟩]
def state21 : List Endpoint := [⟨147, true, (231697/1000000)⟩, ⟨267, true, (8773/62500)⟩, ⟨17, true, (11263/62500)⟩, ⟨79, true, (167201/1000000)⟩, ⟨568, true, (146839/1000000)⟩, ⟨468, true, (72667/500000)⟩, ⟨26, true, (54731/250000)⟩, ⟨156, true, (57077/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 91, [12, 79, 39, 82, 61], ⟨368, true, (65797/500000)⟩⟩, ⟨.polynomial 74, [24, 10, 94, 38, 71], ⟨479, true, (287819/1000000)⟩⟩, ⟨.polynomial 92, [23, 104, 42, 20, 92, 46, 80], ⟨156, true, (291751/1000000)⟩⟩, ⟨.polynomial 92, [24, 105, 43, 21, 93, 47, 66], ⟨34, true, (145021/250000)⟩⟩, ⟨.polynomial 75, [84, 0, 34, 106, 3, 105, 80], ⟨367, true, (25447/200000)⟩⟩, ⟨.polynomial 76, [85, 23, 16, 107, 9, 106, 81], ⟨567, true, (983/8000)⟩⟩, ⟨.polynomial 77, [86, 49, 15, 108, 85, 107, 82], ⟨679, true, (131713/1000000)⟩⟩, ⟨.polynomial 80, [23, 100, 17, 15, 106, 56, 79], ⟨127, true, (40047/250000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (40047/250000)⟩, ⟨679, true, (131713/1000000)⟩, ⟨567, true, (983/8000)⟩, ⟨367, true, (25447/200000)⟩, ⟨34, true, (145021/250000)⟩, ⟨156, true, (291751/1000000)⟩, ⟨479, true, (287819/1000000)⟩, ⟨368, true, (65797/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 81, [91, 100, 93, 29, 8, 98, 63], ⟨146, true, (28193/125000)⟩⟩, ⟨.polynomial 28, [18, 105, 31, 94, 102, 14, 73], ⟨278, true, (321461/1000000)⟩⟩, ⟨.polynomial 28, [19, 106, 32, 95, 103, 15, 38], ⟨469, true, (236407/1000000)⟩⟩, ⟨.polynomial 82, [93, 9, 90, 11, 21, 96, 65], ⟨169, true, (197413/1000000)⟩⟩, ⟨.polynomial 31, [31, 95, 102, 14, 29, 101, 47], ⟨157, true, (61287/250000)⟩⟩, ⟨.polynomial 84, [31, 93, 113, 18, 114, 17, 70], ⟨68, true, (501/2000)⟩⟩, ⟨.polynomial 37, [20, 116, 110], ⟨24, true, (101231/250000)⟩⟩, ⟨.polynomial 38, [23, 115, 109], ⟨25, true, (4331/12500)⟩⟩]
def state23 : List Endpoint := [⟨25, true, (4331/12500)⟩, ⟨24, true, (101231/250000)⟩, ⟨68, true, (501/2000)⟩, ⟨157, true, (61287/250000)⟩, ⟨169, true, (197413/1000000)⟩, ⟨469, true, (236407/1000000)⟩, ⟨278, true, (321461/1000000)⟩, ⟨146, true, (28193/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨25, true, (4331/12500)⟩, ⟨24, true, (101231/250000)⟩, ⟨68, true, (501/2000)⟩, ⟨157, true, (61287/250000)⟩, ⟨169, true, (197413/1000000)⟩, ⟨469, true, (236407/1000000)⟩, ⟨278, true, (321461/1000000)⟩, ⟨146, true, (28193/125000)⟩, ⟨127, true, (40047/250000)⟩, ⟨679, true, (131713/1000000)⟩, ⟨567, true, (983/8000)⟩, ⟨367, true, (25447/200000)⟩, ⟨156, true, (291751/1000000)⟩, ⟨368, true, (65797/500000)⟩, ⟨147, true, (231697/1000000)⟩, ⟨267, true, (8773/62500)⟩, ⟨17, true, (11263/62500)⟩, ⟨79, true, (167201/1000000)⟩, ⟨568, true, (146839/1000000)⟩, ⟨468, true, (72667/500000)⟩, ⟨138, true, (379597/1000000)⟩, ⟨359, true, (349907/1000000)⟩, ⟨259, true, (175267/500000)⟩, ⟨45, true, (93477/250000)⟩, ⟨135, true, (359183/500000)⟩, ⟨249, true, (45567/62500)⟩, ⟨579, true, (82267/500000)⟩, ⟨457, true, (46977/250000)⟩, ⟨345, false, (286919/1000000)⟩, ⟨16, true, (360209/1000000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨247, false, (421237/1000000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨136, false, (412963980101/1000000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (662535424429/2000000000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 28, 29, 30, 34, 37, 39, 43, 47, 52, 57, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 93, [53, 23, 28], ⟨34, false, (48167/62500)⟩⟩, ⟨.polynomial 41, [76, 17, 15], ⟨14, true, (100981/200000)⟩⟩, ⟨.polynomial 42, [78, 4, 21], ⟨48, true, (244417/500000)⟩⟩, ⟨.polynomial 94, [54, 32, 15], ⟨15, true, (294539/1000000)⟩⟩, ⟨.polynomial 44, [78, 76, 14], ⟨56, true, (2471/8000)⟩⟩, ⟨.polynomial 95, [0, 7, 23], ⟨58, true, (353107/500000)⟩⟩, ⟨.polynomial 85, [22, 78, 64], ⟨16, true, (5722/15625)⟩⟩, ⟨.polynomial 46, [77, 22, 67], ⟨247, true, (10199/31250)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (10199/31250)⟩, ⟨16, true, (5722/15625)⟩, ⟨58, true, (353107/500000)⟩, ⟨56, true, (2471/8000)⟩, ⟨15, true, (294539/1000000)⟩, ⟨48, true, (244417/500000)⟩, ⟨14, true, (100981/200000)⟩, ⟨34, false, (48167/62500)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [72, 19, 66], ⟨136, true, (62647/200000)⟩⟩, ⟨.polynomial 86, [22, 72, 63], ⟨389, true, (158797/500000)⟩⟩, ⟨.polynomial 50, [17, 29, 67], ⟨148, true, (231939/500000)⟩⟩, ⟨.polynomial 51, [71, 30, 66], ⟨478, true, (165667/500000)⟩⟩, ⟨.polynomial 52, [22, 30, 67], ⟨578, true, (181357/500000)⟩⟩, ⟨.polynomial 53, [70, 17, 67], ⟨189, true, (383413/1000000)⟩⟩, ⟨.polynomial 54, [69, 23, 68], ⟨789, true, (317713/1000000)⟩⟩, ⟨.polynomial 96, [38, 66], ⟨456, true, (63073/500000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (63073/500000)⟩, ⟨789, true, (317713/1000000)⟩, ⟨189, true, (383413/1000000)⟩, ⟨578, true, (181357/500000)⟩, ⟨478, true, (165667/500000)⟩, ⟨148, true, (231939/500000)⟩, ⟨389, true, (158797/500000)⟩, ⟨136, true, (62647/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [5, 53], ⟨489, true, (12059/50000)⟩⟩, ⟨.polynomial 87, [41], ⟨345, false, (140817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [71, 83, 13, 95, 71], ⟨36, false, (227893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [53, 46, 93, 94, 20, 19], ⟨27, true, (504/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [54, 47, 94, 95, 17, 14], ⟨78, true, (256503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [71, 39, 23, 16, 94, 80, 7], ⟨169, true, (501/2500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 7, 39, 1, 45, 84, 83], ⟨457, true, (12247/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 37, 31, 15, 94, 89, 43], ⟨378, true, (100433/500000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (100433/500000)⟩, ⟨457, true, (12247/62500)⟩, ⟨169, true, (501/2500)⟩, ⟨78, true, (256503/1000000)⟩, ⟨27, true, (504/3125)⟩, ⟨36, false, (227893/500000)⟩, ⟨345, false, (140817/500000)⟩, ⟨489, true, (12059/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [56, 84, 39, 94, 46, 85, 50], ⟨569, true, (165651/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [71, 10, 92, 31, 71], ⟨278, false, (464311/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [72, 11, 93, 32, 51, 9], ⟨479, true, (18147/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [70, 85, 38, 91, 48, 86, 2], ⟨579, true, (10451/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [59, 83, 47, 88, 20, 34], ⟨267, true, (35463/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 7,9, true⟩, [60, 84, 48, 89, 2, 14], ⟨679, true, (26629/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 3,8, false⟩, [67, 84, 8, 87, 50, 20], ⟨368, true, (66011/500000)⟩⟩, ⟨.polynomial 57, [91, 1], ⟨249, true, (146599/200000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (146599/200000)⟩, ⟨368, true, (66011/500000)⟩, ⟨679, true, (26629/200000)⟩, ⟨267, true, (35463/250000)⟩, ⟨579, true, (10451/62500)⟩, ⟨479, true, (18147/62500)⟩, ⟨278, false, (464311/1000000)⟩, ⟨569, true, (165651/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨249, true, (146599/200000)⟩, ⟨368, true, (66011/500000)⟩, ⟨679, true, (26629/200000)⟩, ⟨267, true, (35463/250000)⟩, ⟨579, true, (10451/62500)⟩, ⟨479, true, (18147/62500)⟩, ⟨278, false, (464311/1000000)⟩, ⟨569, true, (165651/1000000)⟩, ⟨378, true, (100433/500000)⟩, ⟨457, true, (12247/62500)⟩, ⟨169, true, (501/2500)⟩, ⟨78, true, (256503/1000000)⟩, ⟨27, true, (504/3125)⟩, ⟨36, false, (227893/500000)⟩, ⟨345, false, (140817/500000)⟩, ⟨456, true, (63073/500000)⟩, ⟨578, true, (181357/500000)⟩, ⟨478, true, (165667/500000)⟩, ⟨136, true, (62647/200000)⟩, ⟨16, true, (5722/15625)⟩, ⟨56, true, (2471/8000)⟩, ⟨15, true, (294539/1000000)⟩, ⟨14, true, (100981/200000)⟩, ⟨34, false, (48167/62500)⟩, ⟨24, true, (101231/250000)⟩, ⟨157, true, (61287/250000)⟩, ⟨469, true, (236407/1000000)⟩, ⟨278, true, (321461/1000000)⟩, ⟨567, true, (983/8000)⟩, ⟨17, true, (11263/62500)⟩, ⟨79, true, (167201/1000000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (662535424429/2000000000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 23, 25, 27, 28, 30, 31, 33, 35, 37, 38, 42, 48, 49, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 58, [3, 54], ⟨289, true, (370851/500000)⟩⟩, ⟨.polynomial 59, [29, 58], ⟨135, true, (28909/40000)⟩⟩, ⟨.polynomial 60, [14, 75, 69], ⟨25, true, (4341/12500)⟩⟩, ⟨.polynomial 2, [79, 23, 67], ⟨35, true, (366571/500000)⟩⟩, ⟨.polynomial 3, [78, 77, 13], ⟨45, true, (5968/15625)⟩⟩, ⟨.polynomial 61, [79, 35, 10], ⟨49, true, (550553/1000000)⟩⟩, ⟨.polynomial 62, [35, 17, 61], ⟨18, true, (529711/1000000)⟩⟩, ⟨.polynomial 63, [76, 10, 66], ⟨247, true, (81963/250000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (81963/250000)⟩, ⟨18, true, (529711/1000000)⟩, ⟨49, true, (550553/1000000)⟩, ⟨45, true, (5968/15625)⟩, ⟨35, true, (366571/500000)⟩, ⟨25, true, (4341/12500)⟩, ⟨135, true, (28909/40000)⟩, ⟨289, true, (370851/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [72, 70, 15], ⟨359, true, (351651/1000000)⟩⟩, ⟨.polynomial 66, [72, 17, 64], ⟨138, true, (193433/500000)⟩⟩, ⟨.polynomial 97, [11, 72, 63], ⟨389, true, (159011/500000)⟩⟩, ⟨.polynomial 68, [67, 21, 64], ⟨189, true, (483/1250)⟩⟩, ⟨.polynomial 69, [66, 14, 65], ⟨789, true, (63829/200000)⟩⟩, ⟨.polynomial 70, [37, 86, 10, 87, 47], ⟨27, true, (161451/1000000)⟩⟩, ⟨.polynomial 89, [35, 78, 34, 12, 66], ⟨156, true, (146109/500000)⟩⟩, ⟨.polynomial 14, [90, 83, 35, 84, 57], ⟨26, true, (8853/40000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (8853/40000)⟩, ⟨156, true, (146109/500000)⟩, ⟨27, true, (161451/1000000)⟩, ⟨789, true, (63829/200000)⟩, ⟨189, true, (483/1250)⟩, ⟨389, true, (159011/500000)⟩, ⟨138, true, (193433/500000)⟩, ⟨359, true, (351651/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [31, 73, 75, 1, 51], ⟨146, true, (56743/250000)⟩⟩, ⟨.polynomial 19, [0, 70, 43, 73, 55], ⟨468, true, (151443/1000000)⟩⟩, ⟨.polynomial 20, [3, 71, 25, 74, 56], ⟨568, true, (149643/1000000)⟩⟩, ⟨.polynomial 98, [93, 35, 92, 36, 52], ⟨78, true, (130509/500000)⟩⟩, ⟨.polynomial 72, [94, 24, 93, 25, 53], ⟨79, true, (86041/500000)⟩⟩, ⟨.polynomial 22, [94, 78, 92, 46, 56], ⟨17, true, (183453/1000000)⟩⟩, ⟨.polynomial 73, [14, 76, 49, 81, 54], ⟨267, true, (142177/1000000)⟩⟩, ⟨.polynomial 90, [32, 80, 82, 48, 58], ⟨147, true, (239307/1000000)⟩⟩]
def state30 : List Endpoint := [⟨147, true, (239307/1000000)⟩, ⟨267, true, (142177/1000000)⟩, ⟨17, true, (183453/1000000)⟩, ⟨79, true, (86041/500000)⟩, ⟨78, true, (130509/500000)⟩, ⟨568, true, (149643/1000000)⟩, ⟨468, true, (151443/1000000)⟩, ⟨146, true, (56743/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 91, [14, 77, 13, 80, 61], ⟨368, true, (3337/25000)⟩⟩, ⟨.polynomial 92, [23, 100, 43, 20, 89, 47, 48], ⟨156, true, (60677/200000)⟩⟩, ⟨.polynomial 92, [24, 101, 44, 21, 90, 48, 65], ⟨34, true, (596807/1000000)⟩⟩, ⟨.polynomial 75, [81, 0, 35, 102, 2, 101, 78], ⟨367, true, (130873/1000000)⟩⟩, ⟨.polynomial 76, [82, 23, 44, 103, 9, 102, 79], ⟨567, true, (62847/500000)⟩⟩, ⟨.polynomial 99, [85, 23, 82, 51, 17, 104, 80], ⟨169, true, (50663/250000)⟩⟩, ⟨.polynomial 77, [84, 24, 17, 105, 83, 104, 81], ⟨679, true, (67653/500000)⟩⟩, ⟨.polynomial 80, [24, 97, 19, 17, 103, 58, 78], ⟨127, true, (163277/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (163277/1000000)⟩, ⟨679, true, (67653/500000)⟩, ⟨169, true, (50663/250000)⟩, ⟨567, true, (62847/500000)⟩, ⟨367, true, (130873/1000000)⟩, ⟨34, true, (596807/1000000)⟩, ⟨156, true, (60677/200000)⟩, ⟨368, true, (3337/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 100, [25, 92, 20, 27, 80, 73, 79], ⟨145, true, (158779/1000000)⟩⟩, ⟨.polynomial 28, [20, 102, 32, 92, 99, 15, 73], ⟨278, true, (6497/20000)⟩⟩, ⟨.polynomial 28, [21, 103, 33, 93, 100, 16, 40], ⟨469, true, (242817/1000000)⟩⟩, ⟨.polynomial 31, [31, 92, 99, 13, 55, 98, 48], ⟨157, true, (3907/15625)⟩⟩, ⟨.polynomial 84, [31, 90, 109, 18, 110, 17, 69], ⟨68, true, (256877/1000000)⟩⟩, ⟨.polynomial 101, [33, 91, 101, 17, 57, 45, 68], ⟨36, true, (21143/62500)⟩⟩, ⟨.polynomial 37, [22, 113, 107], ⟨24, true, (16293/40000)⟩⟩, ⟨.polynomial 38, [25, 112, 106], ⟨25, true, (347451/1000000)⟩⟩]
def state32 : List Endpoint := [⟨25, true, (347451/1000000)⟩, ⟨24, true, (16293/40000)⟩, ⟨36, true, (21143/62500)⟩, ⟨68, true, (256877/1000000)⟩, ⟨157, true, (3907/15625)⟩, ⟨469, true, (242817/1000000)⟩, ⟨278, true, (6497/20000)⟩, ⟨145, true, (158779/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨25, true, (347451/1000000)⟩, ⟨24, true, (16293/40000)⟩, ⟨36, true, (21143/62500)⟩, ⟨68, true, (256877/1000000)⟩, ⟨157, true, (3907/15625)⟩, ⟨469, true, (242817/1000000)⟩, ⟨278, true, (6497/20000)⟩, ⟨145, true, (158779/1000000)⟩, ⟨127, true, (163277/1000000)⟩, ⟨679, true, (67653/500000)⟩, ⟨169, true, (50663/250000)⟩, ⟨567, true, (62847/500000)⟩, ⟨367, true, (130873/1000000)⟩, ⟨156, true, (60677/200000)⟩, ⟨368, true, (3337/25000)⟩, ⟨147, true, (239307/1000000)⟩, ⟨267, true, (142177/1000000)⟩, ⟨17, true, (183453/1000000)⟩, ⟨79, true, (86041/500000)⟩, ⟨568, true, (149643/1000000)⟩, ⟨468, true, (151443/1000000)⟩, ⟨138, true, (193433/500000)⟩, ⟨359, true, (351651/1000000)⟩, ⟨45, true, (5968/15625)⟩, ⟨135, true, (28909/40000)⟩, ⟨249, true, (146599/200000)⟩, ⟨457, true, (12247/62500)⟩, ⟨345, false, (140817/500000)⟩, ⟨16, true, (5722/15625)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 30, 31, 35, 38, 40, 49, 54, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 93, [50, 23, 27], ⟨34, false, (757343/1000000)⟩⟩, ⟨.polynomial 41, [73, 18, 16], ⟨14, true, (6447/12500)⟩⟩, ⟨.polynomial 42, [75, 5, 22], ⟨48, true, (12533/25000)⟩⟩, ⟨.polynomial 94, [51, 31, 16], ⟨15, true, (78043/250000)⟩⟩, ⟨.polynomial 44, [75, 73, 15], ⟨56, true, (155847/500000)⟩⟩, ⟨.polynomial 95, [0, 8, 24], ⟨58, true, (359107/500000)⟩⟩, ⟨.polynomial 85, [23, 75, 61], ⟨16, true, (369453/1000000)⟩⟩, ⟨.polynomial 45, [76, 25, 16], ⟨69, true, (100097/250000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (100097/250000)⟩, ⟨16, true, (369453/1000000)⟩, ⟨58, true, (359107/500000)⟩, ⟨56, true, (155847/500000)⟩, ⟨15, true, (78043/250000)⟩, ⟨48, true, (12533/25000)⟩, ⟨14, true, (6447/12500)⟩, ⟨34, false, (757343/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 102, [11, 53, 59], ⟨69, false, (517013/1000000)⟩⟩, ⟨.polynomial 46, [76, 25, 66], ⟨247, true, (328177/1000000)⟩⟩, ⟨.polynomial 48, [71, 22, 65], ⟨136, true, (316873/1000000)⟩⟩, ⟨.polynomial 86, [25, 71, 62], ⟨389, true, (7987/25000)⟩⟩, ⟨.polynomial 103, [52, 70, 17], ⟨569, true, (3339/20000)⟩⟩, ⟨.polynomial 51, [70, 33, 65], ⟨478, true, (337443/1000000)⟩⟩, ⟨.polynomial 104, [34, 19, 48], ⟨489, true, (617/2500)⟩⟩, ⟨.polynomial 52, [26, 34, 67], ⟨578, true, (368337/1000000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (368337/1000000)⟩, ⟨489, true, (617/2500)⟩, ⟨478, true, (337443/1000000)⟩, ⟨569, true, (3339/20000)⟩, ⟨389, true, (7987/25000)⟩, ⟨136, true, (316873/1000000)⟩, ⟨247, true, (328177/1000000)⟩, ⟨69, false, (517013/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 53, [70, 26, 67], ⟨189, true, (97163/250000)⟩⟩, ⟨.polynomial 54, [69, 26, 68], ⟨789, true, (160653/500000)⟩⟩, ⟨.polynomial 96, [41, 66], ⟨456, true, (6443/50000)⟩⟩, ⟨.polynomial 105, [15], ⟨13, true, (78043/250000)⟩⟩, ⟨.polynomial 106, [27], ⟨134, false, (841221/1000000)⟩⟩, ⟨.polynomial 87, [45], ⟨345, false, (11091/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [72, 84, 17, 24, 72], ⟨36, false, (452967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [73, 85, 18, 25, 3, 64], ⟨136, false, (102989/250000)⟩⟩]
def state35 : List Endpoint := [⟨136, false, (102989/250000)⟩, ⟨36, false, (452967/1000000)⟩, ⟨345, false, (11091/40000)⟩, ⟨134, false, (841221/1000000)⟩, ⟨13, true, (78043/250000)⟩, ⟨456, true, (6443/50000)⟩, ⟨789, true, (160653/500000)⟩, ⟨189, true, (97163/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [56, 50, 95, 96, 25, 24], ⟨27, true, (162003/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [57, 51, 96, 97, 22, 19], ⟨78, true, (130879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 45, 29, 21, 96, 82, 9], ⟨169, true, (40667/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 9, 45, 1, 50, 86, 85], ⟨457, true, (200097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 43, 36, 18, 96, 91, 49], ⟨378, true, (40843/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [72, 11, 93, 35, 72], ⟨278, false, (230359/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [73, 12, 94, 36, 55, 15], ⟨479, true, (36923/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [7, 86, 43, 92, 53, 87, 18], ⟨579, true, (33617/200000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (33617/200000)⟩, ⟨479, true, (36923/125000)⟩, ⟨278, false, (230359/500000)⟩, ⟨378, true, (40843/200000)⟩, ⟨457, true, (200097/1000000)⟩, ⟨169, true, (40667/200000)⟩, ⟨78, true, (130879/500000)⟩, ⟨27, true, (162003/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [62, 84, 52, 89, 22, 38], ⟨267, true, (14299/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 3,8, false⟩, [68, 84, 6, 87, 54, 21], ⟨368, true, (33439/250000)⟩⟩, ⟨.polynomial 57, [91, 43], ⟨249, true, (183789/250000)⟩⟩, ⟨.polynomial 58, [2, 87], ⟨289, true, (18571/25000)⟩⟩, ⟨.polynomial 59, [47, 91], ⟨135, true, (90693/125000)⟩⟩, ⟨.polynomial 60, [12, 108, 102], ⟨25, true, (348003/1000000)⟩⟩, ⟨.polynomial 2, [40, 33, 100], ⟨35, true, (371491/500000)⟩⟩, ⟨.polynomial 3, [111, 110, 11], ⟨45, true, (386097/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (386097/1000000)⟩, ⟨35, true, (371491/500000)⟩, ⟨25, true, (348003/1000000)⟩, ⟨135, true, (90693/125000)⟩, ⟨289, true, (18571/25000)⟩, ⟨249, true, (183789/250000)⟩, ⟨368, true, (33439/250000)⟩, ⟨267, true, (14299/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 61, [112, 58, 9], ⟨49, true, (280233/500000)⟩⟩, ⟨.polynomial 62, [58, 15, 94], ⟨18, true, (538211/1000000)⟩⟩, ⟨.polynomial 63, [109, 9, 99], ⟨247, true, (32899/100000)⟩⟩, ⟨.polynomial 65, [105, 103, 30], ⟨359, true, (7059/20000)⟩⟩, ⟨.polynomial 66, [105, 15, 97], ⟨138, true, (78043/200000)⟩⟩, ⟨.polynomial 97, [11, 105, 96], ⟨389, true, (79939/250000)⟩⟩, ⟨.polynomial 68, [100, 19, 97], ⟨189, true, (77867/200000)⟩⟩, ⟨.polynomial 70, [48, 118, 9, 119, 79], ⟨27, true, (81061/500000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (81061/500000)⟩, ⟨189, true, (77867/200000)⟩, ⟨389, true, (79939/250000)⟩, ⟨138, true, (78043/200000)⟩, ⟨359, true, (7059/20000)⟩, ⟨247, true, (32899/100000)⟩, ⟨18, true, (538211/1000000)⟩, ⟨49, true, (280233/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨27, true, (81061/500000)⟩, ⟨189, true, (77867/200000)⟩, ⟨389, true, (79939/250000)⟩, ⟨138, true, (78043/200000)⟩, ⟨359, true, (7059/20000)⟩, ⟨247, true, (32899/100000)⟩, ⟨18, true, (538211/1000000)⟩, ⟨49, true, (280233/500000)⟩, ⟨45, true, (386097/1000000)⟩, ⟨35, true, (371491/500000)⟩, ⟨135, true, (90693/125000)⟩, ⟨289, true, (18571/25000)⟩, ⟨249, true, (183789/250000)⟩, ⟨579, true, (33617/200000)⟩, ⟨479, true, (36923/125000)⟩, ⟨278, false, (230359/500000)⟩, ⟨378, true, (40843/200000)⟩, ⟨457, true, (200097/1000000)⟩, ⟨36, false, (452967/1000000)⟩, ⟨345, false, (11091/40000)⟩, ⟨134, false, (841221/1000000)⟩, ⟨456, true, (6443/50000)⟩, ⟨789, true, (160653/500000)⟩, ⟨578, true, (368337/1000000)⟩, ⟨478, true, (337443/1000000)⟩, ⟨569, true, (3339/20000)⟩, ⟨136, true, (316873/1000000)⟩, ⟨69, false, (517013/1000000)⟩, ⟨69, true, (100097/250000)⟩, ⟨16, true, (369453/1000000)⟩, ⟨56, true, (155847/500000)⟩, ⟨14, true, (6447/12500)⟩, ⟨34, false, (757343/1000000)⟩, ⟨68, true, (256877/1000000)⟩, ⟨157, true, (3907/15625)⟩, ⟨469, true, (242817/1000000)⟩, ⟨278, true, (6497/20000)⟩, ⟨156, true, (60677/200000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨478, false, (106181/250000)⟩, ⟨457, false, (247287/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨189, false, (98223702831/200000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨458, false, (109677632579/500000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 25, 26, 27, 29, 30, 32, 34, 35, 37, 39, 40, 41, 43, 46, 47, 51, 52, 53, 54, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 14, [82, 75, 30, 76, 49], ⟨26, true, (111439/500000)⟩⟩, ⟨.polynomial 18, [22, 65, 67, 38, 43], ⟨146, true, (234503/1000000)⟩⟩, ⟨.polynomial 19, [0, 62, 37, 65, 47], ⟨468, true, (39/250)⟩⟩, ⟨.polynomial 20, [40, 63, 28, 66, 48], ⟨568, true, (153717/1000000)⟩⟩, ⟨.polynomial 98, [85, 27, 84, 28, 44], ⟨78, true, (26543/100000)⟩⟩, ⟨.polynomial 72, [86, 18, 85, 19, 45], ⟨79, true, (174301/1000000)⟩⟩, ⟨.polynomial 22, [86, 70, 84, 40, 48], ⟨17, true, (186111/1000000)⟩⟩, ⟨.polynomial 73, [12, 68, 43, 73, 46], ⟨267, true, (2237/15625)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (2237/15625)⟩, ⟨17, true, (186111/1000000)⟩, ⟨79, true, (174301/1000000)⟩, ⟨78, true, (26543/100000)⟩, ⟨568, true, (153717/1000000)⟩, ⟨468, true, (39/250)⟩, ⟨146, true, (234503/1000000)⟩, ⟨26, true, (111439/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [25, 72, 74, 42, 50], ⟨147, true, (122107/500000)⟩⟩, ⟨.polynomial 91, [12, 69, 11, 72, 53], ⟨368, true, (67221/500000)⟩⟩, ⟨.polynomial 92, [20, 92, 36, 18, 81, 41, 42], ⟨156, true, (78493/250000)⟩⟩, ⟨.polynomial 92, [21, 93, 37, 19, 82, 42, 57], ⟨34, true, (75869/125000)⟩⟩, ⟨.polynomial 75, [73, 0, 28, 94, 2, 93, 70], ⟨367, true, (16613/125000)⟩⟩, ⟨.polynomial 76, [74, 21, 36, 95, 9, 94, 71], ⟨567, true, (3191/25000)⟩⟩, ⟨.polynomial 99, [77, 21, 74, 45, 15, 96, 72], ⟨169, true, (205983/1000000)⟩⟩, ⟨.polynomial 77, [76, 22, 37, 97, 75, 96, 73], ⟨679, true, (137003/1000000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (137003/1000000)⟩, ⟨169, true, (205983/1000000)⟩, ⟨567, true, (3191/25000)⟩, ⟨367, true, (16613/125000)⟩, ⟨34, true, (75869/125000)⟩, ⟨156, true, (78493/250000)⟩, ⟨368, true, (67221/500000)⟩, ⟨147, true, (122107/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 80, [22, 89, 17, 16, 95, 52, 70], ⟨127, true, (165401/1000000)⟩⟩, ⟨.polynomial 100, [23, 84, 18, 25, 72, 65, 71], ⟨145, true, (81423/500000)⟩⟩, ⟨.polynomial 107, [72, 67, 51, 85, 78, 26, 46], ⟨458, false, (21627/100000)⟩⟩, ⟨.polynomial 28, [41, 95, 30, 85, 92, 16, 66], ⟨278, true, (65391/200000)⟩⟩, ⟨.polynomial 28, [42, 96, 31, 86, 93, 17, 35], ⟨469, true, (246297/1000000)⟩⟩, ⟨.polynomial 108, [31, 87, 47, 38, 92, 12, 67], ⟨347, true, (7841/20000)⟩⟩, ⟨.polynomial 31, [31, 86, 93, 15, 52, 92, 40], ⟨157, true, (254749/1000000)⟩⟩, ⟨.polynomial 84, [31, 84, 103, 20, 104, 19, 63], ⟨68, true, (130841/500000)⟩⟩]
def state41 : List Endpoint := [⟨68, true, (130841/500000)⟩, ⟨157, true, (254749/1000000)⟩, ⟨347, true, (7841/20000)⟩, ⟨469, true, (246297/1000000)⟩, ⟨278, true, (65391/200000)⟩, ⟨458, false, (21627/100000)⟩, ⟨145, true, (81423/500000)⟩, ⟨127, true, (165401/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 101, [33, 85, 95, 19, 54, 40, 62], ⟨36, true, (86179/250000)⟩⟩, ⟨.polynomial 37, [24, 107, 101], ⟨24, true, (204439/500000)⟩⟩, ⟨.polynomial 38, [26, 106, 100], ⟨25, true, (174061/500000)⟩⟩, ⟨.polynomial 93, [86, 35, 46], ⟨34, false, (748839/1000000)⟩⟩, ⟨.polynomial 41, [109, 21, 19], ⟨14, true, (20933/40000)⟩⟩, ⟨.polynomial 42, [111, 5, 26], ⟨48, true, (255341/500000)⟩⟩, ⟨.polynomial 109, [112, 57, 77], ⟨49, false, (30843/40000)⟩⟩, ⟨.polynomial 94, [88, 60, 20], ⟨15, true, (81501/250000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (81501/250000)⟩, ⟨49, false, (30843/40000)⟩, ⟨48, true, (255341/500000)⟩, ⟨14, true, (20933/40000)⟩, ⟨34, false, (748839/1000000)⟩, ⟨25, true, (174061/500000)⟩, ⟨24, true, (204439/500000)⟩, ⟨36, true, (86179/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨15, true, (81501/250000)⟩, ⟨49, false, (30843/40000)⟩, ⟨48, true, (255341/500000)⟩, ⟨14, true, (20933/40000)⟩, ⟨34, false, (748839/1000000)⟩, ⟨25, true, (174061/500000)⟩, ⟨24, true, (204439/500000)⟩, ⟨36, true, (86179/250000)⟩, ⟨68, true, (130841/500000)⟩, ⟨157, true, (254749/1000000)⟩, ⟨347, true, (7841/20000)⟩, ⟨469, true, (246297/1000000)⟩, ⟨278, true, (65391/200000)⟩, ⟨458, false, (21627/100000)⟩, ⟨145, true, (81423/500000)⟩, ⟨127, true, (165401/1000000)⟩, ⟨679, true, (137003/1000000)⟩, ⟨169, true, (205983/1000000)⟩, ⟨567, true, (3191/25000)⟩, ⟨367, true, (16613/125000)⟩, ⟨156, true, (78493/250000)⟩, ⟨147, true, (122107/500000)⟩, ⟨267, true, (2237/15625)⟩, ⟨17, true, (186111/1000000)⟩, ⟨79, true, (174301/1000000)⟩, ⟨568, true, (153717/1000000)⟩, ⟨468, true, (39/250)⟩, ⟨146, true, (234503/1000000)⟩, ⟨138, true, (78043/200000)⟩, ⟨359, true, (7059/20000)⟩, ⟨45, true, (386097/1000000)⟩, ⟨135, true, (90693/125000)⟩, ⟨249, true, (183789/250000)⟩, ⟨457, true, (200097/1000000)⟩, ⟨134, false, (841221/1000000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨689, false, (294918371247/2000000000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 28, 29, 30, 35, 36, 40, 42, 44, 49, 52, 70, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [73, 71, 18], ⟨56, true, (7841/25000)⟩⟩, ⟨.polynomial 95, [0, 9, 26], ⟨58, true, (729039/1000000)⟩⟩, ⟨.polynomial 85, [25, 73, 59], ⟨16, true, (372111/1000000)⟩⟩, ⟨.polynomial 45, [74, 27, 19], ⟨69, true, (25269/62500)⟩⟩, ⟨.polynomial 102, [12, 51, 57], ⟨69, false, (32013/62500)⟩⟩, ⟨.polynomial 46, [74, 27, 64], ⟨247, true, (20573/62500)⟩⟩, ⟨.polynomial 110, [16, 69, 27], ⟨134, true, (45579/62500)⟩⟩, ⟨.polynomial 111, [41, 51, 35], ⟨148, false, (130569/200000)⟩⟩]
def state43 : List Endpoint := [⟨148, false, (130569/200000)⟩, ⟨134, true, (45579/62500)⟩, ⟨247, true, (20573/62500)⟩, ⟨69, false, (32013/62500)⟩, ⟨69, true, (25269/62500)⟩, ⟨16, true, (372111/1000000)⟩, ⟨58, true, (729039/1000000)⟩, ⟨56, true, (7841/25000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [71, 27, 65], ⟨136, true, (39863/125000)⟩⟩, ⟨.polynomial 103, [51, 69, 20], ⟨569, true, (17043/100000)⟩⟩, ⟨.polynomial 51, [69, 36, 64], ⟨478, true, (171/500)⟩⟩, ⟨.polynomial 104, [37, 22, 49], ⟨489, true, (254837/1000000)⟩⟩, ⟨.polynomial 52, [30, 37, 66], ⟨578, true, (374357/1000000)⟩⟩, ⟨.polynomial 53, [69, 30, 66], ⟨189, true, (391983/1000000)⟩⟩, ⟨.polynomial 54, [68, 30, 67], ⟨789, true, (323003/1000000)⟩⟩, ⟨.polynomial 96, [45, 65], ⟨456, true, (65129/500000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (65129/500000)⟩, ⟨789, true, (323003/1000000)⟩, ⟨189, true, (391983/1000000)⟩, ⟨578, true, (374357/1000000)⟩, ⟨489, true, (254837/1000000)⟩, ⟨478, true, (171/500)⟩, ⟨569, true, (17043/100000)⟩, ⟨136, true, (39863/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 105, [16], ⟨13, true, (81501/250000)⟩⟩, ⟨.polynomial 106, [31], ⟨134, false, (418577/500000)⟩⟩, ⟨.polynomial 106, [11], ⟨145, false, (16921/62500)⟩⟩, ⟨.polynomial 87, [50], ⟨345, false, (34307/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [72, 84, 19, 27, 3, 63], ⟨136, false, (408541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, false⟩, [57, 54, 94, 95, 27, 26], ⟨27, true, (162481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [58, 55, 95, 96, 24, 20], ⟨78, true, (266091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [59, 56, 96, 97, 74, 36], ⟨478, false, (212031/500000)⟩⟩]
def state45 : List Endpoint := [⟨478, false, (212031/500000)⟩, ⟨78, true, (266091/1000000)⟩, ⟨27, true, (162481/1000000)⟩, ⟨136, false, (408541/1000000)⟩, ⟨345, false, (34307/125000)⟩, ⟨145, false, (16921/62500)⟩, ⟨134, false, (418577/500000)⟩, ⟨13, true, (81501/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 4,9, true⟩, [60, 57, 97, 98, 25, 84], ⟨479, false, (42011/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 10, 49, 2, 55, 86, 85], ⟨457, true, (202207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 47, 41, 20, 96, 91, 54], ⟨378, true, (102911/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [72, 12, 93, 39, 72], ⟨278, false, (459021/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [73, 13, 94, 40, 60, 16], ⟨479, true, (298457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 50, 92, 39, 9, 10], ⟨457, false, (9689/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 87, 49, 93, 59, 88, 20], ⟨579, true, (849/5000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [7, 85, 57, 90, 25, 43], ⟨267, true, (35973/250000)⟩⟩]
def state46 : List Endpoint := [⟨267, true, (35973/250000)⟩, ⟨579, true, (849/5000)⟩, ⟨457, false, (9689/40000)⟩, ⟨479, true, (298457/1000000)⟩, ⟨278, false, (459021/1000000)⟩, ⟨378, true, (102911/500000)⟩, ⟨457, true, (202207/1000000)⟩, ⟨479, false, (42011/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [0, 86], ⟨289, true, (371871/500000)⟩⟩, ⟨.polynomial 59, [51, 90], ⟨135, true, (72749/100000)⟩⟩, ⟨.polynomial 60, [12, 107, 101], ⟨25, true, (348481/1000000)⟩⟩, ⟨.polynomial 2, [42, 34, 99], ⟨35, true, (187839/250000)⟩⟩, ⟨.polynomial 3, [110, 109, 10], ⟨45, true, (388207/1000000)⟩⟩, ⟨.polynomial 61, [111, 61, 8], ⟨49, true, (282879/500000)⟩⟩, ⟨.polynomial 62, [61, 15, 93], ⟨18, true, (272601/500000)⟩⟩, ⟨.polynomial 63, [108, 7, 98], ⟨247, true, (82473/250000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (82473/250000)⟩, ⟨18, true, (272601/500000)⟩, ⟨49, true, (282879/500000)⟩, ⟨45, true, (388207/1000000)⟩, ⟨35, true, (187839/250000)⟩, ⟨25, true, (348481/1000000)⟩, ⟨135, true, (72749/100000)⟩, ⟨289, true, (371871/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨247, true, (82473/250000)⟩, ⟨18, true, (272601/500000)⟩, ⟨49, true, (282879/500000)⟩, ⟨45, true, (388207/1000000)⟩, ⟨35, true, (187839/250000)⟩, ⟨25, true, (348481/1000000)⟩, ⟨135, true, (72749/100000)⟩, ⟨289, true, (371871/500000)⟩, ⟨579, true, (849/5000)⟩, ⟨457, false, (9689/40000)⟩, ⟨479, true, (298457/1000000)⟩, ⟨278, false, (459021/1000000)⟩, ⟨378, true, (102911/500000)⟩, ⟨457, true, (202207/1000000)⟩, ⟨479, false, (42011/100000)⟩, ⟨478, false, (212031/500000)⟩, ⟨345, false, (34307/125000)⟩, ⟨145, false, (16921/62500)⟩, ⟨134, false, (418577/500000)⟩, ⟨456, true, (65129/500000)⟩, ⟨789, true, (323003/1000000)⟩, ⟨189, true, (391983/1000000)⟩, ⟨578, true, (374357/1000000)⟩, ⟨478, true, (171/500)⟩, ⟨569, true, (17043/100000)⟩, ⟨136, true, (39863/125000)⟩, ⟨148, false, (130569/200000)⟩, ⟨69, false, (32013/62500)⟩, ⟨69, true, (25269/62500)⟩, ⟨16, true, (372111/1000000)⟩, ⟨56, true, (7841/25000)⟩, ⟨15, true, (81501/250000)⟩, ⟨14, true, (20933/40000)⟩, ⟨34, false, (748839/1000000)⟩, ⟨24, true, (204439/500000)⟩, ⟨68, true, (130841/500000)⟩, ⟨157, true, (254749/1000000)⟩, ⟨469, true, (246297/1000000)⟩, ⟨278, true, (65391/200000)⟩, ⟨458, false, (21627/100000)⟩, ⟨156, true, (78493/250000)⟩, ⟨147, true, (122107/500000)⟩, ⟨146, true, (234503/1000000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨48, false, (661689/1000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 35, 36, 37, 39, 40, 43, 44, 46, 48, 49, 51, 52, 53, 60, 61, 67, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [71, 69, 24], ⟨359, true, (35643/100000)⟩⟩, ⟨.polynomial 66, [71, 13, 63], ⟨138, true, (195911/500000)⟩⟩, ⟨.polynomial 70, [36, 81, 7, 82, 46], ⟨27, true, (81279/500000)⟩⟩, ⟨.polynomial 112, [6, 68, 34, 70, 20], ⟨59, true, (245337/1000000)⟩⟩, ⟨.polynomial 113, [75, 46, 29, 23, 51], ⟨346, true, (161699/1000000)⟩⟩, ⟨.polynomial 18, [24, 69, 71, 45, 50], ⟨146, true, (48201/200000)⟩⟩, ⟨.polynomial 19, [0, 66, 43, 69, 52], ⟨468, true, (79631/500000)⟩⟩, ⟨.polynomial 20, [47, 67, 31, 70, 53], ⟨568, true, (79157/500000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (79157/500000)⟩, ⟨468, true, (79631/500000)⟩, ⟨146, true, (48201/200000)⟩, ⟨346, true, (161699/1000000)⟩, ⟨59, true, (245337/1000000)⟩, ⟨27, true, (81279/500000)⟩, ⟨138, true, (195911/500000)⟩, ⟨359, true, (35643/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 114, [88, 44, 87, 49, 17], ⟨17, true, (47893/250000)⟩⟩, ⟨.polynomial 98, [89, 31, 88, 32, 18], ⟨78, true, (137519/500000)⟩⟩, ⟨.polynomial 72, [90, 18, 89, 20, 19], ⟨79, true, (89891/500000)⟩⟩, ⟨.polynomial 73, [11, 72, 49, 77, 26], ⟨267, true, (144051/1000000)⟩⟩, ⟨.polynomial 115, [12, 32, 85, 35, 26], ⟨278, true, (329347/1000000)⟩⟩, ⟨.polynomial 115, [13, 33, 86, 36, 24], ⟨479, true, (75357/250000)⟩⟩, ⟨.polynomial 92, [20, 95, 39, 17, 85, 46, 47], ⟨156, true, (64133/200000)⟩⟩, ⟨.polynomial 76, [76, 18, 37, 96, 7, 95, 73], ⟨567, true, (32357/250000)⟩⟩]
def state49 : List Endpoint := [⟨567, true, (32357/250000)⟩, ⟨156, true, (64133/200000)⟩, ⟨479, true, (75357/250000)⟩, ⟨278, true, (329347/1000000)⟩, ⟨267, true, (144051/1000000)⟩, ⟨79, true, (89891/500000)⟩, ⟨78, true, (137519/500000)⟩, ⟨17, true, (47893/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 77, [77, 18, 36, 97, 76, 96, 74], ⟨679, true, (27597/200000)⟩⟩, ⟨.polynomial 78, [11, 96, 81, 20, 83, 48, 74], ⟨147, true, (7767/31250)⟩⟩, ⟨.polynomial 116, [81, 14, 78, 49, 39, 48, 74], ⟨169, true, (105409/500000)⟩⟩, ⟨.polynomial 80, [20, 92, 40, 16, 97, 6, 73], ⟨127, true, (6693/40000)⟩⟩, ⟨.polynomial 100, [21, 87, 41, 23, 75, 59, 74], ⟨145, true, (16669/100000)⟩⟩, ⟨.polynomial 107, [75, 70, 56, 88, 81, 24, 49], ⟨458, false, (26573/125000)⟩⟩, ⟨.polynomial 28, [42, 97, 29, 88, 95, 15, 33], ⟨469, true, (49679/200000)⟩⟩, ⟨.polynomial 108, [29, 89, 48, 36, 94, 5, 70], ⟨347, true, (198147/500000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (198147/500000)⟩, ⟨469, true, (49679/200000)⟩, ⟨458, false, (26573/125000)⟩, ⟨145, true, (16669/100000)⟩, ⟨127, true, (6693/40000)⟩, ⟨169, true, (105409/500000)⟩, ⟨147, true, (7767/31250)⟩, ⟨679, true, (27597/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨347, true, (198147/500000)⟩, ⟨469, true, (49679/200000)⟩, ⟨458, false, (26573/125000)⟩, ⟨145, true, (16669/100000)⟩, ⟨127, true, (6693/40000)⟩, ⟨169, true, (105409/500000)⟩, ⟨147, true, (7767/31250)⟩, ⟨679, true, (27597/200000)⟩, ⟨567, true, (32357/250000)⟩, ⟨156, true, (64133/200000)⟩, ⟨479, true, (75357/250000)⟩, ⟨278, true, (329347/1000000)⟩, ⟨267, true, (144051/1000000)⟩, ⟨79, true, (89891/500000)⟩, ⟨78, true, (137519/500000)⟩, ⟨17, true, (47893/250000)⟩, ⟨568, true, (79157/500000)⟩, ⟨468, true, (79631/500000)⟩, ⟨146, true, (48201/200000)⟩, ⟨346, true, (161699/1000000)⟩, ⟨138, true, (195911/500000)⟩, ⟨359, true, (35643/100000)⟩, ⟨45, true, (388207/1000000)⟩, ⟨35, true, (187839/250000)⟩, ⟨457, false, (9689/40000)⟩, ⟨378, true, (102911/500000)⟩, ⟨457, true, (202207/1000000)⟩, ⟨345, false, (34307/125000)⟩, ⟨134, false, (418577/500000)⟩, ⟨136, true, (39863/125000)⟩, ⟨148, false, (130569/200000)⟩, ⟨69, false, (32013/62500)⟩, ⟨16, true, (372111/1000000)⟩, ⟨56, true, (7841/25000)⟩, ⟨578, false, (456709/1000000)⟩, ⟨45, false, (433287/1000000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨469, false, (694123146057/2000000000000)⟩, ⟨456, false, (67546401337/400000000000)⟩, ⟨135, false, (33764100369/40000000000)⟩, ⟨348, false, (40367660823/200000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨124, false, (108392888491/125000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨35, false, (3430640859/4000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 27, 28, 33, 36, 37, 40, 42, 49, 50, 51, 53, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 117, [19, 52, 56, 20, 0, 53, 30], ⟨367, true, (16913/125000)⟩⟩, ⟨.polynomial 84, [23, 52, 68, 18, 69, 17, 25], ⟨68, true, (135489/500000)⟩⟩, ⟨.polynomial 101, [25, 53, 62, 16, 35, 27, 36], ⟨36, true, (350351/1000000)⟩⟩, ⟨.polynomial 93, [52, 25, 30], ⟨34, false, (74391/100000)⟩⟩, ⟨.polynomial 118, [26, 51, 6], ⟨48, false, (32979/50000)⟩⟩, ⟨.polynomial 41, [73, 20, 11], ⟨14, true, (133279/250000)⟩⟩, ⟨.polynomial 109, [75, 37, 45], ⟨49, false, (76627/100000)⟩⟩, ⟨.polynomial 43, [75, 20, 17], ⟨49, true, (57421/100000)⟩⟩]
def state51 : List Endpoint := [⟨49, true, (57421/100000)⟩, ⟨49, false, (76627/100000)⟩, ⟨14, true, (133279/250000)⟩, ⟨48, false, (32979/50000)⟩, ⟨34, false, (74391/100000)⟩, ⟨36, true, (350351/1000000)⟩, ⟨68, true, (135489/500000)⟩, ⟨367, true, (16913/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 94, [56, 40, 17], ⟨15, true, (67071/200000)⟩⟩, ⟨.polynomial 44, [76, 75, 17], ⟨56, true, (78857/250000)⟩⟩, ⟨.polynomial 119, [25, 24, 62], ⟨18, true, (55961/100000)⟩⟩, ⟨.polynomial 45, [77, 24, 18], ⟨69, true, (410767/1000000)⟩⟩, ⟨.polynomial 102, [10, 57, 62], ⟨69, false, (7858/15625)⟩⟩, ⟨.polynomial 120, [57, 77, 31], ⟨126, false, (533139/1000000)⟩⟩, ⟨.polynomial 46, [78, 26, 70], ⟨247, true, (330051/1000000)⟩⟩, ⟨.polynomial 110, [15, 74, 21], ⟨134, true, (368919/500000)⟩⟩]
def state52 : List Endpoint := [⟨134, true, (368919/500000)⟩, ⟨247, true, (330051/1000000)⟩, ⟨126, false, (533139/1000000)⟩, ⟨69, false, (7858/15625)⟩, ⟨69, true, (410767/1000000)⟩, ⟨18, true, (55961/100000)⟩, ⟨56, true, (78857/250000)⟩, ⟨15, true, (67071/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 111, [44, 58, 36], ⟨148, false, (647171/1000000)⟩⟩, ⟨.polynomial 121, [77, 46, 26], ⟨135, true, (732569/1000000)⟩⟩, ⟨.polynomial 48, [77, 17, 72], ⟨136, true, (40163/125000)⟩⟩, ⟨.polynomial 103, [59, 76, 20], ⟨569, true, (10783/62500)⟩⟩, ⟨.polynomial 51, [76, 37, 71], ⟨478, true, (172631/500000)⟩⟩, ⟨.polynomial 52, [29, 37, 72], ⟨578, true, (190371/500000)⟩⟩, ⟨.polynomial 53, [75, 27, 72], ⟨189, true, (198409/500000)⟩⟩, ⟨.polynomial 54, [74, 30, 73], ⟨789, true, (64797/200000)⟩⟩]
def state53 : List Endpoint := [⟨789, true, (64797/200000)⟩, ⟨189, true, (198409/500000)⟩, ⟨578, true, (190371/500000)⟩, ⟨478, true, (172631/500000)⟩, ⟨569, true, (10783/62500)⟩, ⟨136, true, (40163/125000)⟩, ⟨135, true, (732569/1000000)⟩, ⟨148, false, (647171/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 96, [46, 72], ⟨456, true, (13097/100000)⟩⟩, ⟨.polynomial 105, [16], ⟨13, true, (67071/200000)⟩⟩, ⟨.polynomial 106, [29], ⟨134, false, (83331/100000)⟩⟩, ⟨.polynomial 106, [11], ⟨145, false, (131081/500000)⟩⟩, ⟨.polynomial 87, [10], ⟨345, false, (267431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [78, 89, 19, 26, 3, 70], ⟨136, false, (405767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [65, 56, 97, 98, 25, 32], ⟨478, false, (422067/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,9, true⟩, [66, 57, 98, 99, 24, 88], ⟨479, false, (417367/1000000)⟩⟩]
def state54 : List Endpoint := [⟨479, false, (417367/1000000)⟩, ⟨478, false, (422067/1000000)⟩, ⟨136, false, (405767/1000000)⟩, ⟨345, false, (267431/1000000)⟩, ⟨145, false, (131081/500000)⟩, ⟨134, false, (83331/100000)⟩, ⟨13, true, (67071/200000)⟩, ⟨456, true, (13097/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 6,9, true⟩, [80, 40, 98, 99, 19, 12], ⟨679, false, (49077/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [78, 9, 46, 47, 55, 91, 90], ⟨457, true, (3177/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 40, 38, 19, 99, 95, 54], ⟨378, true, (206737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [78, 11, 97, 46, 78], ⟨278, false, (458039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 54, 17, 55, 7, 8], ⟨456, false, (81647/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 43, 96, 37, 8, 9], ⟨457, false, (5877/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [8, 92, 37, 97, 59, 93, 18], ⟨579, true, (42901/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,7, true⟩, [8, 90, 56, 95, 24, 50], ⟨267, true, (72647/500000)⟩⟩]
def state55 : List Endpoint := [⟨267, true, (72647/500000)⟩, ⟨579, true, (42901/250000)⟩, ⟨457, false, (5877/25000)⟩, ⟨456, false, (81647/500000)⟩, ⟨278, false, (458039/1000000)⟩, ⟨378, true, (206737/1000000)⟩, ⟨457, true, (3177/15625)⟩, ⟨679, false, (49077/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨267, true, (72647/500000)⟩, ⟨579, true, (42901/250000)⟩, ⟨457, false, (5877/25000)⟩, ⟨456, false, (81647/500000)⟩, ⟨278, false, (458039/1000000)⟩, ⟨378, true, (206737/1000000)⟩, ⟨457, true, (3177/15625)⟩, ⟨679, false, (49077/250000)⟩, ⟨479, false, (417367/1000000)⟩, ⟨145, false, (131081/500000)⟩, ⟨456, true, (13097/100000)⟩, ⟨789, true, (64797/200000)⟩, ⟨189, true, (198409/500000)⟩, ⟨578, true, (190371/500000)⟩, ⟨478, true, (172631/500000)⟩, ⟨569, true, (10783/62500)⟩, ⟨136, true, (40163/125000)⟩, ⟨148, false, (647171/1000000)⟩, ⟨126, false, (533139/1000000)⟩, ⟨69, false, (7858/15625)⟩, ⟨69, true, (410767/1000000)⟩, ⟨18, true, (55961/100000)⟩, ⟨56, true, (78857/250000)⟩, ⟨15, true, (67071/200000)⟩, ⟨49, true, (57421/100000)⟩, ⟨14, true, (133279/250000)⟩, ⟨48, false, (32979/50000)⟩, ⟨34, false, (74391/100000)⟩, ⟨68, true, (135489/500000)⟩, ⟨469, true, (49679/200000)⟩, ⟨458, false, (26573/125000)⟩, ⟨679, true, (27597/200000)⟩, ⟨156, true, (64133/200000)⟩, ⟨479, true, (75357/250000)⟩, ⟨278, true, (329347/1000000)⟩, ⟨146, true, (48201/200000)⟩, ⟨567, false, (171421/1000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨156, false, (97942114761/250000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨19, false, (33738004777/125000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 41, 42, 47, 49, 50, 51, 58, 76, 77, 78, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 106, 107, 108, 109] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 57, [50, 31], ⟨249, true, (147567/200000)⟩⟩, ⟨.polynomial 3, [60, 59, 7], ⟨45, true, (24333/62500)⟩⟩, ⟨.polynomial 63, [58, 2, 52], ⟨247, true, (165647/500000)⟩⟩, ⟨.polynomial 122, [37, 57, 14], ⟨289, true, (186583/250000)⟩⟩, ⟨.polynomial 123, [57, 20, 36], ⟨135, true, (734969/1000000)⟩⟩, ⟨.polynomial 66, [57, 10, 51], ⟨138, true, (392737/1000000)⟩⟩, ⟨.polynomial 112, [4, 55, 29, 57, 15], ⟨59, true, (10283/40000)⟩⟩, ⟨.polynomial 14, [67, 62, 29, 63, 10], ⟨26, true, (232609/1000000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (232609/1000000)⟩, ⟨59, true, (10283/40000)⟩, ⟨138, true, (392737/1000000)⟩, ⟨135, true, (734969/1000000)⟩, ⟨289, true, (186583/250000)⟩, ⟨247, true, (165647/500000)⟩, ⟨45, true, (24333/62500)⟩, ⟨249, true, (147567/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 113, [61, 43, 24, 18, 46], ⟨346, true, (10289/62500)⟩⟩, ⟨.polynomial 18, [19, 57, 59, 41, 45], ⟨146, true, (122511/500000)⟩⟩, ⟨.polynomial 124, [60, 54, 39, 55, 17], ⟨468, true, (80867/500000)⟩⟩, ⟨.polynomial 20, [43, 55, 26, 58, 48], ⟨568, true, (161187/1000000)⟩⟩, ⟨.polynomial 98, [71, 25, 70, 26, 14], ⟨78, true, (143607/500000)⟩⟩, ⟨.polynomial 72, [72, 14, 71, 46, 15], ⟨79, true, (2924/15625)⟩⟩, ⟨.polynomial 92, [9, 74, 30, 12, 67, 39, 41], ⟨156, true, (65337/200000)⟩⟩, ⟨.polynomial 77, [60, 39, 26, 75, 59, 74, 41], ⟨679, true, (139757/1000000)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (139757/1000000)⟩, ⟨156, true, (65337/200000)⟩, ⟨79, true, (2924/15625)⟩, ⟨78, true, (143607/500000)⟩, ⟨568, true, (161187/1000000)⟩, ⟨468, true, (80867/500000)⟩, ⟨146, true, (122511/500000)⟩, ⟨346, true, (10289/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [6, 74, 64, 14, 66, 39, 59], ⟨147, true, (126157/500000)⟩⟩, ⟨.polynomial 116, [64, 10, 61, 40, 29, 39, 59], ⟨169, true, (215831/1000000)⟩⟩, ⟨.polynomial 79, [29, 10, 14, 75, 72, 46, 37], ⟨278, true, (168987/500000)⟩⟩, ⟨.polynomial 100, [40, 70, 31, 17, 60, 49, 59], ⟨145, true, (86031/500000)⟩⟩, ⟨.polynomial 107, [60, 23, 48, 71, 64, 18, 40], ⟨458, false, (97561/500000)⟩⟩, ⟨.polynomial 28, [32, 77, 17, 71, 75, 10, 25], ⟨469, true, (125077/500000)⟩⟩, ⟨.polynomial 108, [17, 72, 38, 28, 75, 5, 60], ⟨347, true, (401123/1000000)⟩⟩, ⟨.polynomial 125, [20, 5, 77, 13, 22, 71, 41], ⟨479, true, (152783/500000)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (152783/500000)⟩, ⟨347, true, (401123/1000000)⟩, ⟨469, true, (125077/500000)⟩, ⟨458, false, (97561/500000)⟩, ⟨145, true, (86031/500000)⟩, ⟨278, true, (168987/500000)⟩, ⟨169, true, (215831/1000000)⟩, ⟨147, true, (126157/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨479, true, (152783/500000)⟩, ⟨347, true, (401123/1000000)⟩, ⟨469, true, (125077/500000)⟩, ⟨458, false, (97561/500000)⟩, ⟨145, true, (86031/500000)⟩, ⟨278, true, (168987/500000)⟩, ⟨147, true, (126157/500000)⟩, ⟨679, true, (139757/1000000)⟩, ⟨156, true, (65337/200000)⟩, ⟨79, true, (2924/15625)⟩, ⟨78, true, (143607/500000)⟩, ⟨568, true, (161187/1000000)⟩, ⟨468, true, (80867/500000)⟩, ⟨146, true, (122511/500000)⟩, ⟨346, true, (10289/62500)⟩, ⟨138, true, (392737/1000000)⟩, ⟨247, true, (165647/500000)⟩, ⟨45, true, (24333/62500)⟩, ⟨249, true, (147567/200000)⟩, ⟨457, false, (5877/25000)⟩, ⟨456, false, (81647/500000)⟩, ⟨457, true, (3177/15625)⟩, ⟨479, false, (417367/1000000)⟩, ⟨789, true, (64797/200000)⟩, ⟨478, true, (172631/500000)⟩, ⟨136, true, (40163/125000)⟩, ⟨148, false, (647171/1000000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨289, false, (3418059/3906250)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 23, 26, 27, 30, 32, 35, 38, 40, 41, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 117, [14, 34, 37, 15, 1, 35, 26], ⟨367, true, (17217/125000)⟩⟩, ⟨.polynomial 84, [18, 34, 45, 13, 46, 12, 20], ⟨68, true, (70443/250000)⟩⟩, ⟨.polynomial 35, [18, 34, 43, 14, 20, 35, 24], ⟨268, true, (274267/1000000)⟩⟩, ⟨.polynomial 39, [49, 34, 23], ⟨45, false, (85543/200000)⟩⟩, ⟨.polynomial 118, [21, 34, 7], ⟨48, false, (640997/1000000)⟩⟩, ⟨.polynomial 126, [49, 35, 15], ⟨578, false, (454989/1000000)⟩⟩, ⟨.polynomial 102, [4, 35, 38], ⟨69, false, (246059/500000)⟩⟩, ⟨.polynomial 127, [12, 48, 30], ⟨289, true, (754959/1000000)⟩⟩]
def state59 : List Endpoint := [⟨289, true, (754959/1000000)⟩, ⟨69, false, (246059/500000)⟩, ⟨578, false, (454989/1000000)⟩, ⟨48, false, (640997/1000000)⟩, ⟨45, false, (85543/200000)⟩, ⟨268, true, (274267/1000000)⟩, ⟨68, true, (70443/250000)⟩, ⟨367, true, (17217/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 110, [9, 47, 14], ⟨134, true, (746437/1000000)⟩⟩, ⟨.polynomial 121, [49, 34, 17], ⟨135, true, (740989/1000000)⟩⟩, ⟨.polynomial 48, [49, 9, 46], ⟨136, true, (40467/125000)⟩⟩, ⟨.polynomial 103, [31, 49, 13], ⟨569, true, (8993/50000)⟩⟩, ⟨.polynomial 128, [33, 36, 6], ⟨458, true, (93601/1000000)⟩⟩, ⟨.polynomial 54, [46, 20, 45], ⟨789, true, (325757/1000000)⟩⟩, ⟨.polynomial 106, [18], ⟨134, false, (413969/500000)⟩⟩, ⟨.polynomial 106, [6], ⟨145, false, (253563/1000000)⟩⟩]
def state60 : List Endpoint := [⟨145, false, (253563/1000000)⟩, ⟨134, false, (413969/500000)⟩, ⟨789, true, (325757/1000000)⟩, ⟨458, true, (93601/1000000)⟩, ⟨569, true, (8993/50000)⟩, ⟨136, true, (40467/125000)⟩, ⟨135, true, (740989/1000000)⟩, ⟨134, true, (746437/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 87, [6], ⟨345, false, (259011/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [13, 38, 61, 62, 12, 20], ⟨478, false, (202337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,9, true⟩, [14, 39, 62, 63, 11, 20, 6], ⟨679, false, (46153/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [48, 5, 28, 29, 36, 6, 57], ⟨457, true, (102241/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [48, 6, 61, 25, 48], ⟨278, false, (456267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 34, 10, 35, 4, 5], ⟨456, false, (156651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [7, 28, 61, 23, 5, 6], ⟨457, false, (113639/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,9, true⟩, [5, 56, 35, 60, 41, 64, 15], ⟨269, true, (9833/25000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (9833/25000)⟩, ⟨457, false, (113639/500000)⟩, ⟨456, false, (156651/1000000)⟩, ⟨278, false, (456267/1000000)⟩, ⟨457, true, (102241/500000)⟩, ⟨679, false, (46153/250000)⟩, ⟨478, false, (202337/500000)⟩, ⟨345, false, (259011/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨269, true, (9833/25000)⟩, ⟨457, false, (113639/500000)⟩, ⟨456, false, (156651/1000000)⟩, ⟨278, false, (456267/1000000)⟩, ⟨457, true, (102241/500000)⟩, ⟨679, false, (46153/250000)⟩, ⟨478, false, (202337/500000)⟩, ⟨789, true, (325757/1000000)⟩, ⟨569, true, (8993/50000)⟩, ⟨268, true, (274267/1000000)⟩, ⟨68, true, (70443/250000)⟩, ⟨479, true, (152783/500000)⟩, ⟨469, true, (125077/500000)⟩, ⟨156, true, (65337/200000)⟩, ⟨79, true, (2924/15625)⟩, ⟨468, true, (80867/500000)⟩, ⟨169, false, (569111371043/2000000000000)⟩, ⟨89, false, (86688979679/100000000000)⟩, ⟨58, false, (16704059927/20000000000)⟩, ⟨56, false, (142968240179/400000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 10, 12, 21, 22, 24, 26, 32, 33, 36, 51, 53, 54, 55, 56, 57, 59, 61, 62, 65, 66, 67, 68, 69, 70] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 7,9, true⟩, [6, 21, 15, 23, 11, 7], ⟨679, true, (145087/1000000)⟩⟩, ⟨.polynomial 3, [30, 29, 5], ⟨45, true, (195241/500000)⟩⟩, ⟨.polynomial 129, [29, 16, 1], ⟨69, true, (425223/1000000)⟩⟩, ⟨.polynomial 130, [12, 3, 23], ⟨289, true, (760587/1000000)⟩⟩, ⟨.polynomial 69, [25, 3, 24], ⟨789, true, (331087/1000000)⟩⟩, ⟨.polynomial 124, [28, 25, 17, 26, 10], ⟨468, true, (86433/500000)⟩⟩, ⟨.polynomial 20, [19, 26, 14, 28, 22], ⟨568, true, (165551/1000000)⟩⟩, ⟨.polynomial 107, [24, 9, 17, 31, 27, 5, 4], ⟨458, false, (172333/1000000)⟩⟩]
def state62 : List Endpoint := [⟨458, false, (172333/1000000)⟩, ⟨568, true, (165551/1000000)⟩, ⟨468, true, (86433/500000)⟩, ⟨789, true, (331087/1000000)⟩, ⟨289, true, (760587/1000000)⟩, ⟨69, true, (425223/1000000)⟩, ⟨45, true, (195241/500000)⟩, ⟨679, true, (145087/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 28, [3, 34, 4, 31, 33, 2, 11], ⟨469, true, (64437/250000)⟩⟩, ⟨.polynomial 84, [7, 30, 37, 3, 38, 2, 10], ⟨68, true, (149129/500000)⟩⟩, ⟨.polynomial 39, [40, 29, 12], ⟨45, false, (26317/62500)⟩⟩, ⟨.polynomial 118, [9, 29, 3], ⟨48, false, (308527/500000)⟩⟩, ⟨.polynomial 102, [2, 29, 32], ⟨69, false, (29727/62500)⟩⟩, ⟨.polynomial 103, [15, 37, 4], ⟨569, true, (194097/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [3, 18, 42, 43, 2, 6], ⟨478, false, (191273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,9, true⟩, [4, 19, 43, 44, 2, 6, 1], ⟨679, false, (33147/200000)⟩⟩]
def state63 : List Endpoint := [⟨679, false, (33147/200000)⟩, ⟨478, false, (191273/500000)⟩, ⟨569, true, (194097/1000000)⟩, ⟨69, false, (29727/62500)⟩, ⟨48, false, (308527/500000)⟩, ⟨45, false, (26317/62500)⟩, ⟨68, true, (149129/500000)⟩, ⟨469, true, (64437/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨478, false, (191273/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨468, true, (86433/500000)⟩, ⟨467, true, (93/1000)⟩, ⟨469, true, (64437/250000)⟩, ⟨679, false, (33147/200000)⟩, ⟨689, true, (93/1000)⟩]
def zeroTest : BaryTest := ⟨(4,7,8),6,6,9,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-4501269/38254600000) := by decide +kernel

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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate63 (⟨478, false, (191273/500000)⟩) (by decide +kernel), hstate63 (⟨678, true, (93/1000)⟩) (by decide +kernel), hstate63 (⟨468, true, (86433/500000)⟩) (by decide +kernel), hstate63 (⟨467, true, (93/1000)⟩) (by decide +kernel), hstate63 (⟨469, true, (64437/250000)⟩) (by decide +kernel), hstate63 (⟨679, false, (33147/200000)⟩) (by decide +kernel), hstate63 (⟨689, true, (93/1000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨7,(1026577/2000000),false⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpppmmpph
