module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9950558372041/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28464175791/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4240098610623/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1190668151/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-75852887/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((105631167527/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-163614333623/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6241643108733/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9231946217051/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((2876094432633/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((34447881817167/50200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨145, false, (112683/200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (5337138917483/7843750000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (30331743007053/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (16756961286813/50200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (35551131624233/125500000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (112683/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((112683/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (34447881817167/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((34447881817167/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1635618763/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1635618763/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (5337138917483/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((5337138917483/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (30331743007053/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-30331743007053/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (87317/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-87317/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (16756961286813/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-16756961286813/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (35551131624233/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35551131624233/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.1
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.2
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 62, 71, 67, 19], ⟨13, true, (110527/1000000)⟩⟩, ⟨.polynomial 1, [75, 43, 0, 57, 18], ⟨123, true, (54409/500000)⟩⟩, ⟨.polynomial 2, [44, 37, 42, 41, 3], ⟨356, true, (131867/1000000)⟩⟩, ⟨.polynomial 3, [70, 31, 64, 45, 16], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 4, [75, 46, 66, 2, 8], ⟨13, true, (114233/1000000)⟩⟩, ⟨.polynomial 5, [52, 64, 38, 70, 51, 65, 8], ⟨49, true, (48177/200000)⟩⟩, ⟨.polynomial 6, [45, 55, 41, 57, 43, 56, 16], ⟨169, true, (1721/15625)⟩⟩, ⟨.polynomial 7, [49, 77, 69, 62, 2, 57, 24], ⟨126, true, (721/6250)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (721/6250)⟩, ⟨169, true, (1721/15625)⟩, ⟨49, true, (48177/200000)⟩, ⟨13, true, (114233/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨356, true, (131867/1000000)⟩, ⟨123, true, (54409/500000)⟩, ⟨13, true, (110527/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 42, 36, 73, 69, 45, 10], ⟨17, true, (6461/62500)⟩⟩, ⟨.polynomial 9, [62, 44, 59, 52, 61, 49, 16], ⟨456, true, (98767/1000000)⟩⟩, ⟨.polynomial 10, [52, 74, 72, 55, 5, 0, 27], ⟨146, true, (116111/1000000)⟩⟩, ⟨.polynomial 11, [84, 36, 5, 61, 80, 1, 16], ⟨56, true, (7803/62500)⟩⟩, ⟨.polynomial 12, [79, 34, 74, 46, 7, 35, 15], ⟨79, true, (24481/250000)⟩⟩, ⟨.polynomial 13, [74, 4, 41], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 14, [2, 71, 40], ⟨58, true, (4857/15625)⟩⟩, ⟨.polynomial 15, [76, 2, 38], ⟨59, true, (70981/250000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (70981/250000)⟩, ⟨58, true, (4857/15625)⟩, ⟨15, true, (9043/31250)⟩, ⟨79, true, (24481/250000)⟩, ⟨56, true, (7803/62500)⟩, ⟨146, true, (116111/1000000)⟩, ⟨456, true, (98767/1000000)⟩, ⟨17, true, (6461/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 66, 13], ⟨235, true, (317867/1000000)⟩⟩, ⟨.polynomial 17, [13, 51, 40], ⟨359, true, (358429/1000000)⟩⟩, ⟨.polynomial 18, [57, 53, 11], ⟨139, true, (18509/62500)⟩⟩, ⟨.polynomial 19, [5], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 20, [53], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 21, [63], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [40, 67, 86, 88, 83, 18, 54], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 68, 87, 89, 14, 61, 52], ⟨167, true, (115101/1000000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (115101/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨139, true, (18509/62500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨235, true, (317867/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 21, 12, 90, 87, 68, 55], ⟨468, true, (120983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [40, 61, 83, 91, 10, 66, 49], ⟨568, true, (60191/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [39, 54, 17, 87, 43, 42], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [40, 55, 18, 88, 39, 38], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 56, 19, 89, 98, 78, 20], ⟨267, true, (1923/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 57, 20, 90, 97, 76, 75], ⟨347, true, (38027/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [43, 58, 21, 91, 10, 33], ⟨137, false, (294351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 5, 88, 19, 105, 14, 85], ⟨236, true, (116859/1000000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (116859/1000000)⟩, ⟨137, false, (294351/500000)⟩, ⟨347, true, (38027/200000)⟩, ⟨267, true, (1923/20000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (60191/500000)⟩, ⟨468, true, (120983/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨236, true, (116859/1000000)⟩, ⟨137, false, (294351/500000)⟩, ⟨347, true, (38027/200000)⟩, ⟨267, true, (1923/20000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (120983/1000000)⟩, ⟨167, true, (115101/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨139, true, (18509/62500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨59, true, (70981/250000)⟩, ⟨15, true, (9043/31250)⟩, ⟨146, true, (116111/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (112683/200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (35551131624233/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 28, 32, 33, 34, 35, 38, 40, 41, 42, 44, 45, 46, 49, 50, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 77, 78, 79, 80, 82, 84, 86, 89, 91, 93, 96, 99, 100, 103, 104, 105, 106] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [23, 45, 3, 0, 54, 12, 33], ⟨169, true, (61297/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 17, 48, 52, 68, 67, 65], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [23, 39, 48, 19, 27, 26], ⟨237, false, (327399/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [23, 37, 46, 20, 14, 18, 62], ⟨17, true, (141507/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 11, 49, 51, 56, 6], ⟨346, true, (19801/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 12, 50, 52, 58, 47, 46], ⟨456, true, (128347/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [7, 13, 51, 53, 54, 42, 41], ⟨568, true, (122383/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [26, 6, 51, 54, 56, 20], ⟨356, true, (142631/1000000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (142631/1000000)⟩, ⟨568, true, (122383/1000000)⟩, ⟨456, true, (128347/1000000)⟩, ⟨346, true, (19801/200000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨169, true, (61297/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [26, 45, 46, 49, 74, 73, 72], ⟨27, true, (137017/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 46, 47, 50, 72, 71, 20], ⟨37, true, (162477/500000)⟩⟩, ⟨.polynomial 22, [76, 32], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 23, [9, 72, 67], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 24, [73, 70, 18], ⟨48, true, (306983/1000000)⟩⟩, ⟨.polynomial 25, [73, 9, 50], ⟨15, true, (327507/1000000)⟩⟩, ⟨.polynomial 26, [14, 69, 6], ⟨235, true, (35249/100000)⟩⟩, ⟨.polynomial 27, [71, 70, 9], ⟨245, true, (314347/1000000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (314347/1000000)⟩, ⟨235, true, (35249/100000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨48, true, (306983/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨37, true, (162477/500000)⟩, ⟨27, true, (137017/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [63, 61, 23], ⟨137, true, (301101/1000000)⟩⟩, ⟨.polynomial 29, [64, 61, 16], ⟨139, true, (154297/500000)⟩⟩, ⟨.polynomial 30, [26, 52, 49], ⟨569, true, (287939/1000000)⟩⟩, ⟨.polynomial 1, [86, 68, 30, 4, 48], ⟨123, true, (190011/1000000)⟩⟩, ⟨.polynomial 31, [82, 67, 31, 12, 41], ⟨36, true, (10329/100000)⟩⟩, ⟨.polynomial 32, [1, 69, 78, 70, 46], ⟨138, true, (54591/500000)⟩⟩, ⟨.polynomial 33, [75, 0, 72, 71, 32], ⟨358, true, (5411/50000)⟩⟩, ⟨.polynomial 34, [75, 63, 73, 65, 32], ⟨148, true, (217481/1000000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (217481/1000000)⟩, ⟨358, true, (5411/50000)⟩, ⟨138, true, (54591/500000)⟩, ⟨36, true, (10329/100000)⟩, ⟨123, true, (190011/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨139, true, (154297/500000)⟩, ⟨137, true, (301101/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [86, 66, 10, 77, 45], ⟨45, true, (859/4000)⟩⟩, ⟨.polynomial 36, [2, 64, 38, 65, 34], ⟨589, true, (2216/15625)⟩⟩, ⟨.polynomial 37, [37, 63, 12, 9, 47], ⟨17, true, (35803/250000)⟩⟩, ⟨.polynomial 7, [76, 25, 13, 27, 38, 82, 56], ⟨126, true, (167001/1000000)⟩⟩, ⟨.polynomial 38, [3, 75, 22, 39, 89, 77, 38], ⟨56, true, (168729/1000000)⟩⟩, ⟨.polynomial 39, [0, 11, 10, 40, 43, 76, 50], ⟨69, true, (92297/500000)⟩⟩, ⟨.polynomial 10, [79, 91, 16, 25, 41, 24, 59], ⟨146, true, (38251/250000)⟩⟩, ⟨.polynomial 40, [10, 92, 26], ⟨34, true, (59059/200000)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (59059/200000)⟩, ⟨146, true, (38251/250000)⟩, ⟨69, true, (92297/500000)⟩, ⟨56, true, (168729/1000000)⟩, ⟨126, true, (167001/1000000)⟩, ⟨17, true, (35803/250000)⟩, ⟨589, true, (2216/15625)⟩, ⟨45, true, (859/4000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨34, true, (59059/200000)⟩, ⟨146, true, (38251/250000)⟩, ⟨69, true, (92297/500000)⟩, ⟨56, true, (168729/1000000)⟩, ⟨126, true, (167001/1000000)⟩, ⟨17, true, (35803/250000)⟩, ⟨589, true, (2216/15625)⟩, ⟨148, true, (217481/1000000)⟩, ⟨358, true, (5411/50000)⟩, ⟨36, true, (10329/100000)⟩, ⟨137, true, (301101/1000000)⟩, ⟨245, true, (314347/1000000)⟩, ⟨235, true, (35249/100000)⟩, ⟨48, true, (306983/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨37, true, (162477/500000)⟩, ⟨27, true, (137017/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨568, true, (122383/1000000)⟩, ⟨346, true, (19801/200000)⟩, ⟨237, false, (327399/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (112683/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 36, 37, 42, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64, 66, 69, 70, 72, 73, 74, 75, 76, 77, 79, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [57, 5, 39], ⟨15, true, (82303/250000)⟩⟩, ⟨.polynomial 14, [4, 56, 20], ⟨58, true, (24007/62500)⟩⟩, ⟨.polynomial 19, [1], ⟨13, true, (82303/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 23, 61, 12, 2, 51, 46], ⟨156, true, (165861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [40, 24, 62, 13, 9, 14, 44], ⟨167, true, (30609/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 23, 8, 14, 18, 54, 46], ⟨468, true, (127821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [40, 51, 8, 15, 4, 14, 12], ⟨568, true, (35817/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 46, 12, 64, 29, 59, 11], ⟨267, true, (13351/125000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (13351/125000)⟩, ⟨568, true, (35817/250000)⟩, ⟨468, true, (127821/1000000)⟩, ⟨167, true, (30609/250000)⟩, ⟨156, true, (165861/500000)⟩, ⟨13, true, (82303/250000)⟩, ⟨58, true, (24007/62500)⟩, ⟨15, true, (82303/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 47, 13, 65, 8, 59, 58], ⟨347, true, (191829/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 48, 14, 66, 6, 38], ⟨137, false, (583089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 3, 65, 13, 71, 22, 64], ⟨236, true, (120533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [42, 29, 63, 0, 28, 27, 68], ⟨67, true, (25997/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [33, 58, 4, 1, 23, 63, 54], ⟨456, true, (129413/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 14, 60, 33, 74, 27, 73], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 10, 61, 32, 73, 11], ⟨36, true, (27443/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 53, 59, 41, 12, 14, 71], ⟨17, true, (37837/250000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (37837/250000)⟩, ⟨36, true, (27443/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨456, true, (129413/1000000)⟩, ⟨67, true, (25997/200000)⟩, ⟨236, true, (120533/1000000)⟩, ⟨137, false, (583089/1000000)⟩, ⟨347, true, (191829/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 11, 62, 63, 66, 7], ⟨346, true, (100229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 56, 57, 59, 31, 32, 77], ⟨27, true, (141183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 57, 58, 60, 18, 77, 15], ⟨37, true, (16979/50000)⟩⟩, ⟨.polynomial 22, [33, 49], ⟨25, true, (189959/1000000)⟩⟩, ⟨.polynomial 23, [6, 78, 73], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 41, [6, 79, 4], ⟨34, true, (303001/1000000)⟩⟩, ⟨.polynomial 24, [80, 77, 16], ⟨48, true, (313821/1000000)⟩⟩, ⟨.polynomial 25, [80, 7, 62], ⟨15, true, (84337/250000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (84337/250000)⟩, ⟨48, true, (313821/1000000)⟩, ⟨34, true, (303001/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨37, true, (16979/50000)⟩, ⟨27, true, (141183/1000000)⟩, ⟨346, true, (100229/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨15, true, (84337/250000)⟩, ⟨48, true, (313821/1000000)⟩, ⟨34, true, (303001/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨37, true, (16979/50000)⟩, ⟨27, true, (141183/1000000)⟩, ⟨346, true, (100229/1000000)⟩, ⟨36, true, (27443/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨456, true, (129413/1000000)⟩, ⟨67, true, (25997/200000)⟩, ⟨236, true, (120533/1000000)⟩, ⟨267, true, (13351/125000)⟩, ⟨167, true, (30609/250000)⟩, ⟨13, true, (82303/250000)⟩, ⟨148, true, (217481/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (112683/200000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 19, 21, 31, 42, 45, 47, 48, 49, 50, 51, 53, 54, 55, 57, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 42, [12, 13, 37], ⟨237, true, (320341/1000000)⟩⟩, ⟨.polynomial 27, [45, 44, 11], ⟨245, true, (315413/1000000)⟩⟩, ⟨.polynomial 28, [40, 39, 16], ⟨137, true, (77109/250000)⟩⟩, ⟨.polynomial 35, [52, 38, 3, 45, 27], ⟨45, true, (27017/125000)⟩⟩, ⟨.polynomial 37, [19, 35, 4, 1, 28], ⟨17, true, (76821/500000)⟩⟩, ⟨.polynomial 7, [44, 14, 5, 17, 20, 48, 33], ⟨126, true, (35281/200000)⟩⟩, ⟨.polynomial 38, [2, 44, 16, 21, 54, 45, 27], ⟨56, true, (88243/500000)⟩⟩, ⟨.polynomial 10, [46, 55, 7, 14, 22, 17, 35], ⟨146, true, (8041/50000)⟩⟩]
def state11 : List Endpoint := [⟨146, true, (8041/50000)⟩, ⟨56, true, (88243/500000)⟩, ⟨126, true, (35281/200000)⟩, ⟨17, true, (76821/500000)⟩, ⟨45, true, (27017/125000)⟩, ⟨137, true, (77109/250000)⟩, ⟨245, true, (315413/1000000)⟩, ⟨237, true, (320341/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [55, 3, 39], ⟨15, true, (169821/500000)⟩⟩, ⟨.polynomial 19, [0], ⟨13, true, (169821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 17, 58, 18, 1, 49, 45], ⟨156, true, (166531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [40, 18, 59, 19, 6, 8, 43], ⟨167, true, (124601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 29, 5, 20, 13, 52, 45], ⟨468, true, (128933/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 44, 8, 60, 22, 56, 7], ⟨267, true, (108569/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 45, 9, 61, 16, 56, 55], ⟨347, true, (38583/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 46, 10, 62, 5, 39], ⟨137, false, (581619/1000000)⟩⟩]
def state12 : List Endpoint := [⟨137, false, (581619/1000000)⟩, ⟨347, true, (38583/200000)⟩, ⟨267, true, (108569/1000000)⟩, ⟨468, true, (128933/1000000)⟩, ⟨167, true, (124601/1000000)⟩, ⟨156, true, (166531/500000)⟩, ⟨13, true, (169821/500000)⟩, ⟨15, true, (169821/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [35, 46, 62, 27, 67, 15, 61], ⟨236, true, (60871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [43, 34, 60, 0, 23, 22, 64], ⟨67, true, (132581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [36, 55, 4, 1, 16, 60, 52], ⟨456, true, (129647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 11, 57, 26, 70, 22, 69], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 9, 58, 37, 69, 10], ⟨36, true, (11147/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [45, 52, 18, 43, 11, 12], ⟨17, true, (38889/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 59, 60, 63, 7], ⟨346, true, (6291/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 54, 55, 57, 26, 27, 73], ⟨27, true, (144177/1000000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (144177/1000000)⟩, ⟨346, true, (6291/62500)⟩, ⟨17, true, (38889/250000)⟩, ⟨36, true, (11147/100000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (129647/1000000)⟩, ⟨67, true, (132581/1000000)⟩, ⟨236, true, (60871/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 55, 56, 58, 26, 73, 14], ⟨37, true, (10827/31250)⟩⟩, ⟨.polynomial 22, [28, 50], ⟨25, true, (191899/1000000)⟩⟩, ⟨.polynomial 23, [6, 74, 70], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 41, [6, 75, 4], ⟨34, true, (152563/500000)⟩⟩, ⟨.polynomial 24, [76, 74, 15], ⟨48, true, (314933/1000000)⟩⟩, ⟨.polynomial 25, [76, 7, 60], ⟨15, true, (85389/250000)⟩⟩, ⟨.polynomial 42, [13, 16, 67], ⟨237, true, (323311/1000000)⟩⟩, ⟨.polynomial 27, [75, 74, 12], ⟨245, true, (315647/1000000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (315647/1000000)⟩, ⟨237, true, (323311/1000000)⟩, ⟨15, true, (85389/250000)⟩, ⟨48, true, (314933/1000000)⟩, ⟨34, true, (152563/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨37, true, (10827/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [70, 69, 20], ⟨137, true, (310601/1000000)⟩⟩, ⟨.polynomial 35, [82, 68, 3, 75, 57], ⟨45, true, (216729/1000000)⟩⟩, ⟨.polynomial 37, [24, 65, 4, 1, 58], ⟨17, true, (157073/1000000)⟩⟩, ⟨.polynomial 7, [74, 15, 5, 18, 25, 78, 63], ⟨126, true, (178877/1000000)⟩⟩, ⟨.polynomial 38, [2, 74, 17, 26, 84, 75, 57], ⟨56, true, (35709/200000)⟩⟩, ⟨.polynomial 10, [76, 85, 7, 14, 27, 18, 65], ⟨146, true, (81549/500000)⟩⟩, ⟨.polynomial 13, [85, 3, 69], ⟨15, true, (343073/1000000)⟩⟩, ⟨.polynomial 19, [0], ⟨13, true, (343073/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (343073/1000000)⟩, ⟨15, true, (343073/1000000)⟩, ⟨146, true, (81549/500000)⟩, ⟨56, true, (35709/200000)⟩, ⟨126, true, (178877/1000000)⟩, ⟨17, true, (157073/1000000)⟩, ⟨45, true, (216729/1000000)⟩, ⟨137, true, (310601/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨13, true, (343073/1000000)⟩, ⟨15, true, (343073/1000000)⟩, ⟨146, true, (81549/500000)⟩, ⟨56, true, (35709/200000)⟩, ⟨126, true, (178877/1000000)⟩, ⟨17, true, (157073/1000000)⟩, ⟨137, true, (310601/1000000)⟩, ⟨245, true, (315647/1000000)⟩, ⟨237, true, (323311/1000000)⟩, ⟨48, true, (314933/1000000)⟩, ⟨34, true, (152563/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨37, true, (10827/31250)⟩, ⟨27, true, (144177/1000000)⟩, ⟨346, true, (6291/62500)⟩, ⟨36, true, (11147/100000)⟩, ⟨26, true, (24097/200000)⟩, ⟨67, true, (132581/1000000)⟩, ⟨148, true, (217481/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (112683/200000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [32, 15, 51, 16, 1, 42, 38], ⟨156, true, (333511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [33, 16, 52, 17, 6, 7, 36], ⟨167, true, (62647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [33, 22, 5, 18, 11, 45, 38], ⟨468, true, (64557/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 37, 8, 53, 20, 49, 7], ⟨267, true, (108973/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [34, 38, 9, 54, 14, 49, 48], ⟨347, true, (96607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [35, 39, 10, 55, 5, 32], ⟨137, false, (36321/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [36, 40, 11, 56, 15, 42, 25], ⟨478, true, (141813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [29, 40, 56, 25, 61, 15, 55], ⟨236, true, (61059/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (61059/500000)⟩, ⟨478, true, (141813/1000000)⟩, ⟨137, false, (36321/62500)⟩, ⟨347, true, (96607/500000)⟩, ⟨267, true, (108973/1000000)⟩, ⟨468, true, (64557/500000)⟩, ⟨167, true, (62647/500000)⟩, ⟨156, true, (333511/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [37, 28, 54, 0, 22, 21, 58], ⟨67, true, (66999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [30, 49, 5, 1, 16, 54, 46], ⟨456, true, (129699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [34, 12, 51, 25, 64, 21, 63], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [38, 10, 52, 31, 63, 11], ⟨36, true, (28007/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [39, 46, 18, 37, 12, 13], ⟨17, true, (6319/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 11, 53, 54, 57, 8], ⟨346, true, (100787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [40, 48, 49, 51, 25, 26, 67], ⟨27, true, (144563/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 49, 50, 52, 25, 67, 15], ⟨37, true, (174227/500000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (174227/500000)⟩, ⟨27, true, (144563/1000000)⟩, ⟨346, true, (100787/1000000)⟩, ⟨17, true, (6319/40000)⟩, ⟨36, true, (28007/250000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (129699/1000000)⟩, ⟨67, true, (66999/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [27, 44], ⟨25, true, (192149/1000000)⟩⟩, ⟨.polynomial 23, [6, 68, 64], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 41, [6, 69, 4], ⟨34, true, (61163/200000)⟩⟩, ⟨.polynomial 24, [70, 68, 16], ⟨48, true, (157557/500000)⟩⟩, ⟨.polynomial 25, [70, 7, 54], ⟨15, true, (13759/40000)⟩⟩, ⟨.polynomial 42, [13, 17, 61], ⟨237, true, (324091/1000000)⟩⟩, ⟨.polynomial 27, [69, 68, 12], ⟨245, true, (315699/1000000)⟩⟩, ⟨.polynomial 28, [64, 63, 21], ⟨137, true, (155647/500000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (155647/500000)⟩, ⟨245, true, (315699/1000000)⟩, ⟨237, true, (324091/1000000)⟩, ⟨15, true, (13759/40000)⟩, ⟨48, true, (157557/500000)⟩, ⟨34, true, (61163/200000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [24, 58, 3, 0, 51], ⟨17, true, (158567/1000000)⟩⟩, ⟨.polynomial 7, [67, 14, 4, 17, 25, 71, 56], ⟨126, true, (35953/200000)⟩⟩, ⟨.polynomial 10, [68, 77, 5, 12, 26, 16, 57], ⟨146, true, (32791/200000)⟩⟩, ⟨.polynomial 13, [77, 2, 61], ⟨15, true, (344567/1000000)⟩⟩, ⟨.polynomial 19, [0], ⟨13, true, (344567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 15, 80, 17, 1, 71, 67], ⟨156, true, (333703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [62, 16, 81, 18, 5, 6, 65], ⟨167, true, (25113/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [54, 71, 22, 19, 11, 74, 24], ⟨468, true, (3229/25000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (3229/25000)⟩, ⟨167, true, (25113/200000)⟩, ⟨156, true, (333703/1000000)⟩, ⟨13, true, (344567/1000000)⟩, ⟨15, true, (344567/1000000)⟩, ⟨146, true, (32791/200000)⟩, ⟨126, true, (35953/200000)⟩, ⟨17, true, (158567/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 66, 7, 82, 21, 78, 6], ⟨267, true, (54553/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 67, 8, 83, 14, 78, 77], ⟨347, true, (193311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [64, 68, 9, 84, 5, 61], ⟨137, false, (23237/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 69, 10, 85, 15, 71, 54], ⟨478, true, (141839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 69, 85, 27, 90, 14, 84], ⟨236, true, (15277/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [66, 57, 83, 0, 22, 21, 87], ⟨67, true, (134317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [59, 78, 5, 1, 15, 83, 75], ⟨456, true, (8107/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [63, 12, 80, 25, 93, 21, 92], ⟨26, true, (120543/1000000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (120543/1000000)⟩, ⟨456, true, (8107/62500)⟩, ⟨67, true, (134317/1000000)⟩, ⟨236, true, (15277/125000)⟩, ⟨478, true, (141839/1000000)⟩, ⟨137, false, (23237/40000)⟩, ⟨347, true, (193311/1000000)⟩, ⟨267, true, (54553/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨26, true, (120543/1000000)⟩, ⟨456, true, (8107/62500)⟩, ⟨67, true, (134317/1000000)⟩, ⟨236, true, (15277/125000)⟩, ⟨478, true, (141839/1000000)⟩, ⟨137, false, (23237/40000)⟩, ⟨347, true, (193311/1000000)⟩, ⟨267, true, (54553/500000)⟩, ⟨468, true, (3229/25000)⟩, ⟨167, true, (25113/200000)⟩, ⟨156, true, (333703/1000000)⟩, ⟨13, true, (344567/1000000)⟩, ⟨15, true, (344567/1000000)⟩, ⟨137, true, (155647/500000)⟩, ⟨34, true, (61163/200000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨148, true, (217481/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (112683/200000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 21, 22, 23, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [24, 10, 38, 18, 49, 11], ⟨36, true, (112271/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [25, 32, 14, 23, 12, 13], ⟨17, true, (31787/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 11, 39, 40, 43, 8], ⟨346, true, (100839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [26, 34, 35, 37, 18, 19, 53], ⟨27, true, (144613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 35, 36, 38, 18, 53, 15], ⟨37, true, (174581/500000)⟩⟩, ⟨.polynomial 22, [20, 30], ⟨25, true, (192181/1000000)⟩⟩, ⟨.polynomial 23, [6, 54, 50], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 41, [6, 55, 4], ⟨34, true, (30611/100000)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (30611/100000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (174581/500000)⟩, ⟨27, true, (144613/1000000)⟩, ⟨346, true, (100839/1000000)⟩, ⟨17, true, (31787/200000)⟩, ⟨36, true, (112271/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [56, 54, 16], ⟨48, true, (7879/25000)⟩⟩, ⟨.polynomial 25, [56, 7, 40], ⟨15, true, (68987/200000)⟩⟩, ⟨.polynomial 42, [13, 17, 47], ⟨237, true, (162161/500000)⟩⟩, ⟨.polynomial 28, [49, 48, 20], ⟨137, true, (62313/200000)⟩⟩, ⟨.polynomial 37, [23, 43, 2, 0, 36], ⟨17, true, (159173/1000000)⟩⟩, ⟨.polynomial 7, [52, 13, 3, 16, 24, 56, 41], ⟨126, true, (180101/1000000)⟩⟩, ⟨.polynomial 10, [53, 62, 4, 11, 25, 15, 42], ⟨146, true, (164313/1000000)⟩⟩, ⟨.polynomial 13, [62, 2, 46], ⟨15, true, (345173/1000000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (345173/1000000)⟩, ⟨146, true, (164313/1000000)⟩, ⟨126, true, (180101/1000000)⟩, ⟨17, true, (159173/1000000)⟩, ⟨137, true, (62313/200000)⟩, ⟨237, true, (162161/500000)⟩, ⟨15, true, (68987/200000)⟩, ⟨48, true, (7879/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [0], ⟨13, true, (345173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 14, 65, 16, 1, 56, 52], ⟨156, true, (333781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [47, 15, 66, 17, 5, 6, 50], ⟨167, true, (125673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [39, 56, 21, 18, 10, 59, 23], ⟨468, true, (64593/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 51, 7, 67, 20, 63, 6], ⟨267, true, (54577/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 52, 8, 68, 13, 63, 62], ⟨347, true, (193353/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [49, 53, 9, 69, 5, 46], ⟨137, false, (14521/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 54, 10, 70, 14, 56, 40], ⟨478, true, (28369/200000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (28369/200000)⟩, ⟨137, false, (14521/25000)⟩, ⟨347, true, (193353/1000000)⟩, ⟨267, true, (54577/500000)⟩, ⟨468, true, (64593/500000)⟩, ⟨167, true, (125673/1000000)⟩, ⟨156, true, (333781/1000000)⟩, ⟨13, true, (345173/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [43, 54, 70, 26, 75, 13, 69], ⟨236, true, (61123/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 43, 68, 0, 21, 20, 72], ⟨67, true, (67207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 11, 64, 23, 77, 19, 76], ⟨26, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 9, 65, 45, 76, 10], ⟨36, true, (11237/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [52, 59, 16, 50, 11, 12], ⟨17, true, (79661/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 66, 67, 70, 7], ⟨346, true, (100861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 61, 62, 64, 23, 24, 80], ⟨27, true, (144619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 62, 63, 65, 23, 80, 14], ⟨37, true, (349459/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (349459/1000000)⟩, ⟨27, true, (144619/1000000)⟩, ⟨346, true, (100861/1000000)⟩, ⟨17, true, (79661/500000)⟩, ⟨36, true, (11237/100000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (67207/500000)⟩, ⟨236, true, (61123/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨37, true, (349459/1000000)⟩, ⟨27, true, (144619/1000000)⟩, ⟨346, true, (100861/1000000)⟩, ⟨17, true, (79661/500000)⟩, ⟨36, true, (11237/100000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (67207/500000)⟩, ⟨236, true, (61123/500000)⟩, ⟨478, true, (28369/200000)⟩, ⟨267, true, (54577/500000)⟩, ⟨468, true, (64593/500000)⟩, ⟨167, true, (125673/1000000)⟩, ⟨13, true, (345173/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨148, true, (217481/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (112683/200000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 25, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [13, 21], ⟨25, true, (96093/500000)⟩⟩, ⟨.polynomial 23, [6, 45, 41], ⟨24, true, (19159/62500)⟩⟩, ⟨.polynomial 41, [6, 46, 4], ⟨34, true, (306231/1000000)⟩⟩, ⟨.polynomial 24, [47, 45, 13], ⟨48, true, (157593/500000)⟩⟩, ⟨.polynomial 25, [47, 7, 31], ⟨15, true, (172661/500000)⟩⟩, ⟨.polynomial 42, [12, 14, 38], ⟨237, true, (811/2500)⟩⟩, ⟨.polynomial 28, [40, 39, 17], ⟨137, true, (311673/1000000)⟩⟩, ⟨.polynomial 37, [19, 34, 2, 0, 27], ⟨17, true, (159417/1000000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (159417/1000000)⟩, ⟨137, true, (311673/1000000)⟩, ⟨237, true, (811/2500)⟩, ⟨15, true, (172661/500000)⟩, ⟨48, true, (157593/500000)⟩, ⟨34, true, (306231/1000000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 7, [43, 13, 3, 15, 20, 47, 32], ⟨126, true, (22529/125000)⟩⟩, ⟨.polynomial 13, [52, 1, 36], ⟨15, true, (345417/1000000)⟩⟩, ⟨.polynomial 19, [0], ⟨13, true, (345417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 13, 55, 15, 1, 46, 42], ⟨156, true, (333813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [37, 14, 56, 16, 4, 5, 40], ⟨167, true, (125717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 46, 19, 17, 9, 49, 21], ⟨468, true, (129197/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [37, 41, 6, 57, 19, 53, 5], ⟨267, true, (109173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [38, 42, 7, 58, 12, 53, 52], ⟨347, true, (19337/100000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (19337/100000)⟩, ⟨267, true, (109173/1000000)⟩, ⟨468, true, (129197/1000000)⟩, ⟨167, true, (125717/1000000)⟩, ⟨156, true, (333813/1000000)⟩, ⟨13, true, (345417/1000000)⟩, ⟨15, true, (345417/1000000)⟩, ⟨126, true, (22529/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [39, 43, 8, 59, 5, 36], ⟨137, false, (116161/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [40, 44, 9, 60, 13, 46, 31], ⟨478, true, (141849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [34, 44, 60, 24, 65, 12, 59], ⟨236, true, (24451/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [41, 34, 58, 0, 20, 19, 62], ⟨67, true, (33613/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [40, 8, 54, 35, 65, 9], ⟨36, true, (112409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [41, 48, 14, 39, 10, 11], ⟨17, true, (159477/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 9, 55, 56, 59, 6], ⟨346, true, (10087/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [42, 50, 51, 53, 21, 22, 69], ⟨27, true, (7231/50000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (7231/50000)⟩, ⟨346, true, (10087/100000)⟩, ⟨17, true, (159477/1000000)⟩, ⟨36, true, (112409/1000000)⟩, ⟨67, true, (33613/250000)⟩, ⟨236, true, (24451/200000)⟩, ⟨478, true, (141849/1000000)⟩, ⟨137, false, (116161/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 51, 52, 54, 21, 69, 13], ⟨37, true, (349581/1000000)⟩⟩, ⟨.polynomial 41, [4, 69, 2], ⟨34, true, (306279/1000000)⟩⟩, ⟨.polynomial 24, [70, 68, 12], ⟨48, true, (315197/1000000)⟩⟩, ⟨.polynomial 25, [70, 5, 54], ⟨15, true, (345477/1000000)⟩⟩, ⟨.polynomial 42, [9, 13, 61], ⟨237, true, (81107/250000)⟩⟩, ⟨.polynomial 28, [63, 62, 16], ⟨137, true, (311717/1000000)⟩⟩, ⟨.polynomial 37, [19, 57, 2, 0, 50], ⟨17, true, (39879/250000)⟩⟩, ⟨.polynomial 13, [74, 0, 58], ⟨15, true, (86379/250000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (86379/250000)⟩, ⟨17, true, (39879/250000)⟩, ⟨137, true, (311717/1000000)⟩, ⟨237, true, (81107/250000)⟩, ⟨15, true, (345477/1000000)⟩, ⟨48, true, (315197/1000000)⟩, ⟨34, true, (306279/1000000)⟩, ⟨37, true, (349581/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨15, true, (86379/250000)⟩, ⟨17, true, (39879/250000)⟩, ⟨137, true, (311717/1000000)⟩, ⟨237, true, (81107/250000)⟩, ⟨48, true, (315197/1000000)⟩, ⟨34, true, (306279/1000000)⟩, ⟨37, true, (349581/1000000)⟩, ⟨27, true, (7231/50000)⟩, ⟨346, true, (10087/100000)⟩, ⟨36, true, (112409/1000000)⟩, ⟨67, true, (33613/250000)⟩, ⟨478, true, (141849/1000000)⟩, ⟨148, true, (217481/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14, 46, 47, 48, 49, 50, 52, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [0], ⟨13, true, (86379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [21, 9, 38, 10, 1, 30, 26], ⟨156, true, (166913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [22, 10, 39, 11, 3, 4, 25], ⟨167, true, (25147/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 30, 13, 12, 7, 33, 14], ⟨468, true, (64601/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [23, 26, 5, 40, 9, 36, 35], ⟨347, true, (193377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [24, 27, 6, 41, 4, 22], ⟨137, false, (72599/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [25, 28, 7, 42, 10, 30, 18], ⟨478, true, (2837/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [21, 28, 42, 17, 46, 10, 41], ⟨236, true, (122259/1000000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (122259/1000000)⟩, ⟨478, true, (2837/20000)⟩, ⟨137, false, (72599/125000)⟩, ⟨347, true, (193377/1000000)⟩, ⟨468, true, (64601/500000)⟩, ⟨167, true, (25147/200000)⟩, ⟨156, true, (166913/500000)⟩, ⟨13, true, (86379/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [26, 21, 41, 0, 15, 14, 44], ⟨67, true, (134467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [26, 7, 37, 22, 47, 8], ⟨36, true, (4497/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [27, 32, 12, 26, 9, 10], ⟨17, true, (7977/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 8, 38, 39, 42, 6], ⟨346, true, (100873/1000000)⟩⟩, ⟨.polynomial 41, [2, 49, 0], ⟨34, true, (153149/500000)⟩⟩, ⟨.polynomial 24, [50, 48, 9], ⟨48, true, (157601/500000)⟩⟩, ⟨.polynomial 25, [50, 3, 36], ⟨15, true, (17277/50000)⟩⟩, ⟨.polynomial 28, [43, 42, 12], ⟨137, true, (62347/200000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (62347/200000)⟩, ⟨15, true, (17277/50000)⟩, ⟨48, true, (157601/500000)⟩, ⟨34, true, (153149/500000)⟩, ⟨346, true, (100873/1000000)⟩, ⟨17, true, (7977/50000)⟩, ⟨36, true, (4497/40000)⟩, ⟨67, true, (134467/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [15, 38, 1, 0, 33], ⟨17, true, (39889/250000)⟩⟩, ⟨.polynomial 13, [53, 0, 39], ⟨15, true, (86389/250000)⟩⟩, ⟨.polynomial 19, [0], ⟨13, true, (86389/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 7, 56, 9, 1, 48, 44], ⟨156, true, (333831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [40, 8, 57, 10, 3, 4, 43], ⟨167, true, (62871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 48, 12, 11, 7, 51, 14], ⟨468, true, (32301/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 44, 5, 58, 9, 54, 53], ⟨347, true, (193379/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 45, 6, 59, 4, 40], ⟨137, false, (290393/500000)⟩⟩]
def state31 : List Endpoint := [⟨137, false, (290393/500000)⟩, ⟨347, true, (193379/1000000)⟩, ⟨468, true, (32301/250000)⟩, ⟨167, true, (62871/500000)⟩, ⟨156, true, (333831/1000000)⟩, ⟨13, true, (86389/250000)⟩, ⟨15, true, (86389/250000)⟩, ⟨17, true, (39889/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨137, false, (290393/500000)⟩, ⟨347, true, (193379/1000000)⟩, ⟨468, true, (32301/250000)⟩, ⟨167, true, (62871/500000)⟩, ⟨156, true, (333831/1000000)⟩, ⟨13, true, (86389/250000)⟩, ⟨15, true, (86389/250000)⟩, ⟨137, true, (62347/200000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (87317/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 37, 40, 41, 44, 46, 47, 49, 50, 51, 52, 53, 55, 59, 60, 61, 62] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 4, 17, 8, 23, 5], ⟨36, true, (7027/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [11, 13, 8, 10, 6, 7], ⟨17, true, (31913/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 5, 18, 19, 21, 3], ⟨346, true, (50437/500000)⟩⟩, ⟨.polynomial 24, [25, 23, 5], ⟨48, true, (78801/250000)⟩⟩, ⟨.polynomial 25, [25, 2, 16], ⟨15, true, (69113/200000)⟩⟩, ⟨.polynomial 28, [22, 21, 8], ⟨137, true, (155871/500000)⟩⟩, ⟨.polynomial 37, [11, 18, 1, 0, 16], ⟨17, true, (159571/1000000)⟩⟩, ⟨.polynomial 13, [28, 0, 19], ⟨15, true, (345571/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (345571/1000000)⟩, ⟨17, true, (159571/1000000)⟩, ⟨137, true, (155871/500000)⟩, ⟨15, true, (69113/200000)⟩, ⟨48, true, (78801/250000)⟩, ⟨346, true, (50437/500000)⟩, ⟨17, true, (31913/200000)⟩, ⟨36, true, (7027/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [19, 5, 30, 7, 0, 26, 22], ⟨156, true, (333833/1000000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (333833/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-78801/250000),[])]
def factor1 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-333833/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (78801/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((78801/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (333833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((333833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(15823/31250)), ((529671/1000000),(220/251)), ((42529/100000),(220/251)), ((529671/1000000),(220/251)), ((103553/200000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(594811/1000000)), ((211917/1000000),(161721/250000)), ((17217/31250),(220/251)), ((702049/1000000),1), ((31/251),(561291/1000000)), ((31/251),(508989/1000000)), ((34591/50000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(42529/100000)⟩, ⟨0,11,false,(561291/1000000)⟩, ⟨1,9,true,(17217/31250)⟩, ⟨2,6,false,(87991/125000)⟩, ⟨3,7,false,(594811/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpm.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmm
