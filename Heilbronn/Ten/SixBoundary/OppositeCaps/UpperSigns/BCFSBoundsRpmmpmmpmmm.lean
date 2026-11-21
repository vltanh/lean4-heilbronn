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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-71185069179/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((16784474101389/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2246182273/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3805483/157502500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-20497961239/980468750000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1567333942503/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((218596129873/3137500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10402638485029/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 5 7 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 1 9 false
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

def seeds : List Endpoint := [⟨149, false, (21172150311/40000000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5287181851/6300100000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (5337138917483/7843750000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1226671877643/7843750000000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (16756961286813/50200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (21172150311/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((21172150311/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (28277097/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((28277097/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (34447881817167/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((34447881817167/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1635618763/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1635618763/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (5287181851/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((5287181851/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (5337138917483/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 2 5 true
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
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (1226671877643/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1226671877643/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (21922903/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21922903/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (16756961286813/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-16756961286813/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.2
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 40, 32], ⟨349, true, (85597/250000)⟩⟩, ⟨.polynomial 1, [5, 45, 32], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [80, 69, 77, 75, 24], ⟨13, true, (110527/1000000)⟩⟩, ⟨.polynomial 3, [80, 56, 78, 60, 10], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [62, 58, 61, 59, 12], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [83, 53, 2, 67, 25], ⟨123, true, (54409/500000)⟩⟩, ⟨.polynomial 6, [57, 47, 5, 51, 8], ⟨346, true, (26397/250000)⟩⟩, ⟨.polynomial 7, [55, 48, 53, 52, 9], ⟨356, true, (131867/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (131867/1000000)⟩, ⟨346, true, (26397/250000)⟩, ⟨123, true, (54409/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (110527/1000000)⟩, ⟨357, false, (100899/200000)⟩, ⟨349, true, (85597/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 47, 75, 60, 12], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 9, [82, 40, 75, 57, 24], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 10, [85, 58, 77, 4, 15], ⟨13, true, (114233/1000000)⟩⟩, ⟨.polynomial 11, [82, 42, 77, 55, 9], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [8, 46, 77, 69, 28], ⟨129, true, (27807/250000)⟩⟩, ⟨.polynomial 13, [65, 1, 52, 84, 64, 79, 17], ⟨47, true, (3741/25000)⟩⟩, ⟨.polynomial 14, [59, 68, 55, 70, 57, 69, 25], ⟨169, true, (1721/15625)⟩⟩, ⟨.polynomial 15, [82, 55, 46, 85, 81, 58, 18], ⟨17, true, (6461/62500)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (6461/62500)⟩, ⟨169, true, (1721/15625)⟩, ⟨47, true, (3741/25000)⟩, ⟨129, true, (27807/250000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨13, true, (114233/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 57, 71, 15, 74, 62, 25], ⟨456, true, (22241/200000)⟩⟩, ⟨.polynomial 17, [93, 51, 84, 74, 92, 53, 22], ⟨49, true, (1509/5000)⟩⟩, ⟨.polynomial 18, [95, 46, 0, 73, 14, 1, 24], ⟨56, true, (13393/100000)⟩⟩, ⟨.polynomial 19, [92, 44, 86, 59, 8, 45, 23], ⟨79, true, (24481/250000)⟩⟩, ⟨.polynomial 20, [92, 89, 13], ⟨34, true, (72897/250000)⟩⟩, ⟨.polynomial 21, [7, 1, 53], ⟨49, true, (85141/250000)⟩⟩, ⟨.polynomial 22, [88, 6, 53], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 23, [4, 86, 52], ⟨58, true, (31993/100000)⟩⟩]
def state2 : List Endpoint := [⟨58, true, (31993/100000)⟩, ⟨15, true, (9043/31250)⟩, ⟨49, true, (85141/250000)⟩, ⟨34, true, (72897/250000)⟩, ⟨79, true, (24481/250000)⟩, ⟨56, true, (13393/100000)⟩, ⟨49, true, (1509/5000)⟩, ⟨456, true, (22241/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [85, 79, 16], ⟨235, true, (317867/1000000)⟩⟩, ⟨.polynomial 25, [83, 80, 8], ⟨245, true, (59441/200000)⟩⟩, ⟨.polynomial 26, [16, 66, 52], ⟨359, true, (358429/1000000)⟩⟩, ⟨.polynomial 27, [72, 68, 12], ⟨139, true, (18509/62500)⟩⟩, ⟨.polynomial 28, [61, 28], ⟨146, true, (33661/250000)⟩⟩, ⟨.polynomial 29, [6], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 30, [69], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 31, [79], ⟨345, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨146, true, (33661/250000)⟩, ⟨139, true, (18509/62500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨245, true, (59441/200000)⟩, ⟨235, true, (317867/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [53, 25, 101, 104, 16, 76, 67], ⟨167, true, (115259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [54, 26, 102, 105, 98, 5, 67], ⟨169, true, (34199/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 26, 15, 106, 102, 83, 71], ⟨468, true, (120983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [53, 77, 99, 107, 26, 87, 73], ⟨456, true, (55639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [54, 78, 100, 108, 12, 83, 63], ⟨568, true, (30381/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [52, 68, 21, 103, 57, 56], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [53, 69, 22, 104, 52, 50], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 70, 23, 105, 18, 91, 90], ⟨347, true, (47831/250000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (47831/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (30381/250000)⟩, ⟨456, true, (55639/500000)⟩, ⟨468, true, (120983/1000000)⟩, ⟨169, true, (34199/250000)⟩, ⟨167, true, (115259/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (47831/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (30381/250000)⟩, ⟨456, true, (55639/500000)⟩, ⟨468, true, (120983/1000000)⟩, ⟨169, true, (34199/250000)⟩, ⟨167, true, (115259/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨146, true, (33661/250000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨245, true, (59441/200000)⟩, ⟨235, true, (317867/1000000)⟩, ⟨15, true, (9043/31250)⟩, ⟨49, true, (85141/250000)⟩, ⟨34, true, (72897/250000)⟩, ⟨79, true, (24481/250000)⟩, ⟨56, true, (13393/100000)⟩, ⟨17, true, (6461/62500)⟩, ⟨129, true, (27807/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨346, true, (26397/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 27, 30, 33, 35, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 60, 61, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 87, 88, 89, 91, 92, 95, 97, 98, 100, 103, 105, 106, 109, 113, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [37, 47, 20, 71, 10, 28], ⟨137, false, (294351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [37, 4, 70, 20, 79, 15, 69], ⟨236, true, (116859/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [37, 46, 20, 73, 76, 67, 26], ⟨267, true, (49187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [38, 47, 21, 74, 75, 7, 52], ⟨467, true, (121921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [37, 62, 1, 2, 17, 68, 58], ⟨456, true, (126321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [36, 0, 70, 72, 34, 57], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 17, 65, 29, 84, 83, 81], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 51, 63, 29, 17, 22, 77], ⟨17, true, (141507/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (141507/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨456, true, (126321/1000000)⟩, ⟨467, true, (121921/1000000)⟩, ⟨267, true, (49187/500000)⟩, ⟨236, true, (116859/1000000)⟩, ⟨137, false, (294351/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [7, 15, 66, 67, 72, 63, 62], ⟨456, true, (25671/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [8, 16, 67, 68, 69, 55, 54], ⟨568, true, (122383/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [36, 16, 67, 69, 71, 22], ⟨356, true, (142631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 58, 62, 65, 88, 87, 86], ⟨27, true, (137027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 59, 63, 66, 29, 85, 22], ⟨37, true, (164707/500000)⟩⟩, ⟨.polynomial 32, [6, 85, 80], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 33, [86, 83, 19], ⟨48, true, (306983/1000000)⟩⟩, ⟨.polynomial 34, [86, 7, 62], ⟨15, true, (327507/1000000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (327507/1000000)⟩, ⟨48, true, (306983/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨37, true, (164707/500000)⟩, ⟨27, true, (137027/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨568, true, (122383/1000000)⟩, ⟨456, true, (25671/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [14, 81, 5], ⟨235, true, (35249/100000)⟩⟩, ⟨.polynomial 36, [84, 82, 8], ⟨245, true, (62871/200000)⟩⟩, ⟨.polynomial 0, [18, 74, 66], ⟨349, true, (94331/250000)⟩⟩, ⟨.polynomial 37, [78, 77, 26], ⟨137, true, (301259/1000000)⟩⟩, ⟨.polynomial 38, [79, 77, 26], ⟨139, true, (80699/250000)⟩⟩, ⟨.polynomial 39, [17, 69, 62], ⟨469, true, (307921/1000000)⟩⟩, ⟨.polynomial 3, [8, 43, 97, 88, 52], ⟨29, true, (56043/500000)⟩⟩, ⟨.polynomial 5, [101, 84, 33, 6, 62], ⟨123, true, (190011/1000000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (190011/1000000)⟩, ⟨29, true, (56043/500000)⟩, ⟨469, true, (307921/1000000)⟩, ⟨139, true, (80699/250000)⟩, ⟨137, true, (301259/1000000)⟩, ⟨349, true, (94331/250000)⟩, ⟨245, true, (62871/200000)⟩, ⟨235, true, (35249/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [97, 83, 34, 13, 52], ⟨36, true, (10329/100000)⟩⟩, ⟨.polynomial 41, [1, 85, 93, 86, 59], ⟨138, true, (54591/500000)⟩⟩, ⟨.polynomial 42, [90, 0, 88, 87, 35], ⟨358, true, (5411/50000)⟩⟩, ⟨.polynomial 6, [90, 84, 8, 86, 53], ⟨346, true, (110323/1000000)⟩⟩, ⟨.polynomial 43, [91, 81, 90, 83, 36], ⟨148, true, (2719/12500)⟩⟩, ⟨.polynomial 8, [102, 84, 13, 93, 57], ⟨45, true, (859/4000)⟩⟩, ⟨.polynomial 44, [3, 82, 42, 83, 38], ⟨589, true, (2216/15625)⟩⟩, ⟨.polynomial 45, [41, 78, 15, 11, 59], ⟨17, true, (143271/1000000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (143271/1000000)⟩, ⟨589, true, (2216/15625)⟩, ⟨45, true, (859/4000)⟩, ⟨148, true, (2719/12500)⟩, ⟨346, true, (110323/1000000)⟩, ⟨358, true, (5411/50000)⟩, ⟨138, true, (54591/500000)⟩, ⟨36, true, (10329/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (143271/1000000)⟩, ⟨589, true, (2216/15625)⟩, ⟨45, true, (859/4000)⟩, ⟨148, true, (2719/12500)⟩, ⟨346, true, (110323/1000000)⟩, ⟨358, true, (5411/50000)⟩, ⟨36, true, (10329/100000)⟩, ⟨29, true, (56043/500000)⟩, ⟨469, true, (307921/1000000)⟩, ⟨139, true, (80699/250000)⟩, ⟨137, true, (301259/1000000)⟩, ⟨349, true, (94331/250000)⟩, ⟨245, true, (62871/200000)⟩, ⟨235, true, (35249/100000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨48, true, (306983/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨37, true, (164707/500000)⟩, ⟨27, true, (137027/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨568, true, (122383/1000000)⟩, ⟨456, true, (25671/200000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨236, true, (116859/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨359, true, (358429/1000000)⟩, ⟨49, true, (85141/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 33, 34, 40, 41, 42, 44, 48, 54, 57, 58, 59, 60, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [61, 22, 14, 24, 29, 65, 44], ⟨126, true, (167001/1000000)⟩⟩, ⟨.polynomial 47, [3, 61, 22, 30, 73, 62, 29], ⟨56, true, (168733/1000000)⟩⟩, ⟨.polynomial 48, [74, 11, 10, 31, 33, 62, 30], ⟨69, true, (4183/20000)⟩⟩, ⟨.polynomial 16, [15, 61, 68, 14, 70, 33, 41], ⟨456, true, (4053/31250)⟩⟩, ⟨.polynomial 49, [65, 76, 18, 8, 33, 0, 48], ⟨146, true, (78839/500000)⟩⟩, ⟨.polynomial 19, [78, 53, 19, 62, 34, 54, 41], ⟨79, true, (60827/500000)⟩⟩, ⟨.polynomial 20, [12, 78, 10], ⟨34, true, (306613/1000000)⟩⟩, ⟨.polynomial 22, [78, 7, 57], ⟨15, true, (329271/1000000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (329271/1000000)⟩, ⟨34, true, (306613/1000000)⟩, ⟨79, true, (60827/500000)⟩, ⟨146, true, (78839/500000)⟩, ⟨456, true, (4053/31250)⟩, ⟨69, true, (4183/20000)⟩, ⟨56, true, (168733/1000000)⟩, ⟨126, true, (167001/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [6, 77, 28], ⟨58, true, (96029/250000)⟩⟩, ⟨.polynomial 25, [76, 74, 5], ⟨245, true, (19731/62500)⟩⟩, ⟨.polynomial 29, [2], ⟨13, true, (329271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 15, 83, 17, 3, 72, 67], ⟨156, true, (166209/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [57, 16, 84, 18, 12, 22, 65], ⟨167, true, (2463/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [58, 17, 85, 19, 83, 22, 65], ⟨169, true, (4441/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 33, 12, 20, 29, 76, 68], ⟨468, true, (127821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [58, 73, 12, 21, 6, 20, 16], ⟨568, true, (35817/250000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (35817/250000)⟩, ⟨468, true, (127821/1000000)⟩, ⟨169, true, (4441/31250)⟩, ⟨167, true, (2463/20000)⟩, ⟨156, true, (166209/500000)⟩, ⟨13, true, (329271/1000000)⟩, ⟨245, true, (19731/62500)⟩, ⟨58, true, (96029/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 66, 16, 87, 38, 81, 15], ⟨267, true, (13351/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [59, 67, 17, 88, 10, 81, 80], ⟨347, true, (193441/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 2, 87, 16, 93, 31, 86], ⟨236, true, (120533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [59, 68, 13, 90, 91, 15, 27], ⟨467, true, (2032/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 39, 85, 1, 38, 37, 91], ⟨67, true, (65269/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 16, 81, 25, 96, 37, 95], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 10, 82, 41, 95, 11], ⟨36, true, (54891/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 72, 80, 55, 12, 15, 93], ⟨17, true, (75681/500000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (75681/500000)⟩, ⟨36, true, (54891/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨67, true, (65269/500000)⟩, ⟨467, true, (2032/15625)⟩, ⟨236, true, (120533/1000000)⟩, ⟨347, true, (193441/1000000)⟩, ⟨267, true, (13351/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨17, true, (75681/500000)⟩, ⟨36, true, (54891/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨67, true, (65269/500000)⟩, ⟨467, true, (2032/15625)⟩, ⟨236, true, (120533/1000000)⟩, ⟨347, true, (193441/1000000)⟩, ⟨267, true, (13351/125000)⟩, ⟨468, true, (127821/1000000)⟩, ⟨169, true, (4441/31250)⟩, ⟨167, true, (2463/20000)⟩, ⟨13, true, (329271/1000000)⟩, ⟨245, true, (19731/62500)⟩, ⟨34, true, (306613/1000000)⟩, ⟨456, true, (4053/31250)⟩, ⟨148, true, (2719/12500)⟩, ⟨29, true, (56043/500000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨356, true, (142631/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 20, 27, 31, 40, 43, 47, 49, 50, 51, 52, 54, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [26, 41, 44, 46, 13, 64, 11], ⟨37, true, (347181/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [20, 38, 43, 5, 18, 3, 17], ⟨27, true, (35389/250000)⟩⟩, ⟨.polynomial 50, [19, 31], ⟨25, true, (189959/1000000)⟩⟩, ⟨.polynomial 32, [5, 66, 61], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 33, [67, 64, 12], ⟨48, true, (313821/1000000)⟩⟩, ⟨.polynomial 34, [67, 5, 46], ⟨15, true, (168681/500000)⟩⟩, ⟨.polynomial 51, [11, 13, 56], ⟨237, true, (320341/1000000)⟩⟩, ⟨.polynomial 0, [13, 55, 49], ⟨349, true, (379441/1000000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (379441/1000000)⟩, ⟨237, true, (320341/1000000)⟩, ⟨15, true, (168681/500000)⟩, ⟨48, true, (313821/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨27, true, (35389/250000)⟩, ⟨37, true, (347181/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [59, 58, 18], ⟨137, true, (6183/20000)⟩⟩, ⟨.polynomial 38, [60, 58, 18], ⟨139, true, (20507/62500)⟩⟩, ⟨.polynomial 39, [14, 52, 47], ⟨469, true, (19753/62500)⟩⟩, ⟨.polynomial 6, [65, 60, 3, 62, 38], ⟨346, true, (11061/100000)⟩⟩, ⟨.polynomial 8, [76, 59, 6, 67, 40], ⟨45, true, (108069/500000)⟩⟩, ⟨.polynomial 45, [24, 54, 7, 4, 41], ⟨17, true, (19241/125000)⟩⟩, ⟨.polynomial 46, [66, 16, 8, 19, 25, 70, 49], ⟨126, true, (176413/1000000)⟩⟩, ⟨.polynomial 47, [2, 66, 29, 26, 78, 67, 38], ⟨56, true, (88313/500000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (88313/500000)⟩, ⟨126, true, (176413/1000000)⟩, ⟨17, true, (19241/125000)⟩, ⟨45, true, (108069/500000)⟩, ⟨346, true, (11061/100000)⟩, ⟨469, true, (19753/62500)⟩, ⟨139, true, (20507/62500)⟩, ⟨137, true, (6183/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [28, 65, 72, 8, 74, 40, 46], ⟨456, true, (130123/1000000)⟩⟩, ⟨.polynomial 52, [28, 6, 7, 80, 78, 5, 51], ⟨146, true, (87153/500000)⟩⟩, ⟨.polynomial 19, [82, 57, 12, 66, 29, 58, 46], ⟨79, true, (126933/1000000)⟩⟩, ⟨.polynomial 20, [20, 82, 7], ⟨34, true, (19587/62500)⟩⟩, ⟨.polynomial 22, [82, 6, 61], ⟨15, true, (42491/125000)⟩⟩, ⟨.polynomial 25, [79, 77, 4], ⟨245, true, (316123/1000000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (42491/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [59, 11, 86, 24, 2, 75, 70], ⟨156, true, (166931/500000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (166931/500000)⟩, ⟨13, true, (42491/125000)⟩, ⟨245, true, (316123/1000000)⟩, ⟨15, true, (42491/125000)⟩, ⟨34, true, (19587/62500)⟩, ⟨79, true, (126933/1000000)⟩, ⟨146, true, (87153/500000)⟩, ⟨456, true, (130123/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 12, 87, 25, 10, 15, 68], ⟨167, true, (62741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [61, 13, 88, 26, 86, 15, 68], ⟨169, true, (144171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 44, 10, 27, 21, 79, 71], ⟨468, true, (128933/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 68, 13, 89, 29, 83, 12], ⟨267, true, (10857/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 69, 14, 90, 8, 83, 82], ⟨347, true, (194397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [61, 69, 10, 91, 92, 12, 18], ⟨467, true, (131569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [50, 68, 90, 33, 96, 23, 89], ⟨236, true, (60871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [62, 49, 87, 0, 29, 30, 93], ⟨67, true, (13359/100000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (13359/100000)⟩, ⟨236, true, (60871/500000)⟩, ⟨467, true, (131569/1000000)⟩, ⟨347, true, (194397/1000000)⟩, ⟨267, true, (10857/100000)⟩, ⟨468, true, (128933/1000000)⟩, ⟨169, true, (144171/1000000)⟩, ⟨167, true, (62741/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 14, 83, 20, 98, 28, 97], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 9, 84, 51, 97, 10], ⟨36, true, (27879/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [62, 75, 25, 59, 11, 13], ⟨17, true, (38991/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [61, 76, 79, 81, 31, 32, 100], ⟨27, true, (36047/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 77, 80, 82, 16, 100, 13], ⟨37, true, (353481/1000000)⟩⟩, ⟨.polynomial 50, [33, 66], ⟨25, true, (191899/1000000)⟩⟩, ⟨.polynomial 32, [5, 101, 96], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 33, [102, 99, 12], ⟨48, true, (314933/1000000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (314933/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨37, true, (353481/1000000)⟩, ⟨27, true, (36047/250000)⟩, ⟨17, true, (38991/250000)⟩, ⟨36, true, (27879/250000)⟩, ⟨26, true, (24097/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨48, true, (314933/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨37, true, (353481/1000000)⟩, ⟨27, true, (36047/250000)⟩, ⟨17, true, (38991/250000)⟩, ⟨36, true, (27879/250000)⟩, ⟨26, true, (24097/200000)⟩, ⟨67, true, (13359/100000)⟩, ⟨236, true, (60871/500000)⟩, ⟨467, true, (131569/1000000)⟩, ⟨347, true, (194397/1000000)⟩, ⟨267, true, (10857/100000)⟩, ⟨169, true, (144171/1000000)⟩, ⟨167, true, (62741/500000)⟩, ⟨13, true, (42491/125000)⟩, ⟨245, true, (316123/1000000)⟩, ⟨456, true, (130123/1000000)⟩, ⟨148, true, (2719/12500)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 23, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [62, 5, 41], ⟨15, true, (85491/250000)⟩⟩, ⟨.polynomial 51, [10, 13, 51], ⟨237, true, (20207/62500)⟩⟩, ⟨.polynomial 0, [13, 50, 44], ⟨349, true, (380397/1000000)⟩⟩, ⟨.polynomial 37, [54, 53, 17], ⟨137, true, (155741/500000)⟩⟩, ⟨.polynomial 38, [55, 53, 17], ⟨139, true, (330171/1000000)⟩⟩, ⟨.polynomial 39, [15, 47, 42], ⟨469, true, (317569/1000000)⟩⟩, ⟨.polynomial 6, [60, 55, 3, 57, 33], ⟨346, true, (110739/1000000)⟩⟩, ⟨.polynomial 8, [71, 54, 6, 62, 35], ⟨45, true, (216787/1000000)⟩⟩]
def state17 : List Endpoint := [⟨45, true, (216787/1000000)⟩, ⟨346, true, (110739/1000000)⟩, ⟨469, true, (317569/1000000)⟩, ⟨139, true, (330171/1000000)⟩, ⟨137, true, (155741/500000)⟩, ⟨349, true, (380397/1000000)⟩, ⟨237, true, (20207/62500)⟩, ⟨15, true, (85491/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [23, 49, 7, 4, 36], ⟨17, true, (19699/125000)⟩⟩, ⟨.polynomial 46, [61, 16, 8, 18, 24, 65, 44], ⟨126, true, (44741/250000)⟩⟩, ⟨.polynomial 47, [2, 61, 27, 25, 73, 62, 33], ⟨56, true, (44707/250000)⟩⟩, ⟨.polynomial 16, [27, 60, 67, 8, 69, 35, 41], ⟨456, true, (65147/500000)⟩⟩, ⟨.polynomial 52, [27, 6, 7, 75, 73, 5, 46], ⟨146, true, (7169/40000)⟩⟩, ⟨.polynomial 19, [77, 52, 12, 61, 28, 53, 41], ⟨79, true, (16069/125000)⟩⟩, ⟨.polynomial 20, [20, 77, 7], ⟨34, true, (63051/200000)⟩⟩, ⟨.polynomial 22, [77, 6, 56], ⟨15, true, (42949/125000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (42949/125000)⟩, ⟨34, true, (63051/200000)⟩, ⟨79, true, (16069/125000)⟩, ⟨146, true, (7169/40000)⟩, ⟨456, true, (65147/500000)⟩, ⟨56, true, (44707/250000)⟩, ⟨126, true, (44741/250000)⟩, ⟨17, true, (19699/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [74, 72, 4], ⟨245, true, (158147/500000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (42949/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 11, 81, 24, 2, 70, 65], ⟨156, true, (167181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [55, 12, 82, 25, 10, 15, 63], ⟨167, true, (25249/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [56, 13, 83, 26, 81, 15, 63], ⟨169, true, (144793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 40, 10, 27, 21, 74, 66], ⟨468, true, (64557/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 63, 13, 84, 29, 78, 12], ⟨267, true, (54493/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [56, 64, 14, 85, 8, 78, 77], ⟨347, true, (194659/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (194659/1000000)⟩, ⟨267, true, (54493/500000)⟩, ⟨468, true, (64557/500000)⟩, ⟨169, true, (144793/1000000)⟩, ⟨167, true, (25249/200000)⟩, ⟨156, true, (167181/500000)⟩, ⟨13, true, (42949/125000)⟩, ⟨245, true, (158147/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 65, 15, 86, 24, 69, 42], ⟨478, true, (141819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 65, 11, 87, 88, 13, 19], ⟨467, true, (32977/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [46, 64, 86, 34, 92, 24, 85], ⟨236, true, (61059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 46, 83, 0, 31, 30, 89], ⟨67, true, (134867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 15, 79, 21, 94, 29, 93], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [57, 10, 80, 48, 93, 11], ⟨36, true, (7007/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [58, 71, 26, 55, 12, 14], ⟨17, true, (158559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [57, 72, 75, 77, 32, 33, 96], ⟨27, true, (5783/40000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (5783/40000)⟩, ⟨17, true, (158559/1000000)⟩, ⟨36, true, (7007/62500)⟩, ⟨26, true, (15067/125000)⟩, ⟨67, true, (134867/1000000)⟩, ⟨236, true, (61059/500000)⟩, ⟨467, true, (32977/250000)⟩, ⟨478, true, (141819/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (5783/40000)⟩, ⟨17, true, (158559/1000000)⟩, ⟨36, true, (7007/62500)⟩, ⟨26, true, (15067/125000)⟩, ⟨67, true, (134867/1000000)⟩, ⟨236, true, (61059/500000)⟩, ⟨467, true, (32977/250000)⟩, ⟨478, true, (141819/1000000)⟩, ⟨347, true, (194659/1000000)⟩, ⟨267, true, (54493/500000)⟩, ⟨468, true, (64557/500000)⟩, ⟨169, true, (144793/1000000)⟩, ⟨167, true, (25249/200000)⟩, ⟨13, true, (42949/125000)⟩, ⟨245, true, (158147/500000)⟩, ⟨34, true, (63051/200000)⟩, ⟨24, true, (61297/200000)⟩, ⟨148, true, (2719/12500)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 33, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [25, 40, 43, 45, 15, 63, 13], ⟨37, true, (355333/1000000)⟩⟩, ⟨.polynomial 50, [17, 29], ⟨25, true, (192149/1000000)⟩⟩, ⟨.polynomial 32, [5, 64, 59], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 33, [65, 62, 13], ⟨48, true, (157557/500000)⟩⟩, ⟨.polynomial 34, [65, 5, 44], ⟨15, true, (344559/1000000)⟩⟩, ⟨.polynomial 51, [10, 14, 54], ⟨237, true, (40513/125000)⟩⟩, ⟨.polynomial 0, [14, 53, 47], ⟨349, true, (380659/1000000)⟩⟩, ⟨.polynomial 37, [57, 56, 19], ⟨137, true, (62449/200000)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (62449/200000)⟩, ⟨349, true, (380659/1000000)⟩, ⟨237, true, (40513/125000)⟩, ⟨15, true, (344559/1000000)⟩, ⟨48, true, (157557/500000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨37, true, (355333/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [58, 56, 19], ⟨139, true, (330793/1000000)⟩⟩, ⟨.polynomial 39, [15, 50, 45], ⟨469, true, (79477/250000)⟩⟩, ⟨.polynomial 6, [63, 58, 3, 60, 36], ⟨346, true, (4431/40000)⟩⟩, ⟨.polynomial 45, [24, 51, 6, 3, 38], ⟨17, true, (159203/1000000)⟩⟩, ⟨.polynomial 46, [63, 15, 7, 17, 25, 67, 46], ⟨126, true, (179901/1000000)⟩⟩, ⟨.polynomial 16, [27, 61, 68, 6, 70, 36, 42], ⟨456, true, (32587/250000)⟩⟩, ⟨.polynomial 52, [27, 4, 5, 76, 74, 3, 47], ⟨146, true, (180839/1000000)⟩⟩, ⟨.polynomial 19, [78, 53, 10, 62, 28, 54, 42], ⟨79, true, (2019/15625)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (2019/15625)⟩, ⟨146, true, (180839/1000000)⟩, ⟨456, true, (32587/250000)⟩, ⟨126, true, (179901/1000000)⟩, ⟨17, true, (159203/1000000)⟩, ⟨346, true, (4431/40000)⟩, ⟨469, true, (79477/250000)⟩, ⟨139, true, (330793/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [18, 78, 5], ⟨34, true, (315887/1000000)⟩⟩, ⟨.polynomial 22, [78, 5, 57], ⟨15, true, (345203/1000000)⟩⟩, ⟨.polynomial 25, [75, 73, 4], ⟨245, true, (79087/250000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (345203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 9, 82, 22, 2, 71, 66], ⟨156, true, (334581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [56, 10, 83, 23, 9, 13, 64], ⟨167, true, (2531/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [57, 11, 84, 24, 82, 13, 64], ⟨169, true, (72499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 72, 27, 25, 19, 75, 30], ⟨468, true, (64583/500000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (64583/500000)⟩, ⟨169, true, (72499/500000)⟩, ⟨167, true, (2531/20000)⟩, ⟨156, true, (334581/1000000)⟩, ⟨13, true, (345203/1000000)⟩, ⟨245, true, (79087/250000)⟩, ⟨15, true, (345203/1000000)⟩, ⟨34, true, (315887/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 64, 12, 85, 27, 79, 11], ⟨267, true, (873/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [57, 65, 13, 86, 8, 79, 78], ⟨347, true, (48687/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [58, 66, 14, 87, 22, 70, 43], ⟨478, true, (35461/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [58, 66, 11, 88, 89, 13, 17], ⟨467, true, (33001/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [47, 65, 87, 32, 93, 22, 86], ⟨236, true, (61109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 47, 84, 0, 29, 28, 90], ⟨67, true, (135169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 15, 80, 19, 95, 27, 94], ⟨26, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 10, 81, 49, 94, 11], ⟨36, true, (899/8000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (899/8000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨67, true, (135169/1000000)⟩, ⟨236, true, (61109/500000)⟩, ⟨467, true, (33001/250000)⟩, ⟨478, true, (35461/250000)⟩, ⟨347, true, (48687/250000)⟩, ⟨267, true, (873/8000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [59, 72, 24, 56, 12, 14], ⟨17, true, (159603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 73, 76, 78, 30, 31, 97], ⟨27, true, (9039/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 74, 77, 79, 17, 97, 14], ⟨37, true, (356023/1000000)⟩⟩, ⟨.polynomial 50, [32, 63], ⟨25, true, (192181/1000000)⟩⟩, ⟨.polynomial 32, [5, 98, 93], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 33, [99, 96, 13], ⟨48, true, (157583/500000)⟩⟩, ⟨.polynomial 34, [99, 5, 78], ⟨15, true, (345603/1000000)⟩⟩, ⟨.polynomial 51, [10, 14, 88], ⟨237, true, (324343/1000000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (324343/1000000)⟩, ⟨15, true, (345603/1000000)⟩, ⟨48, true, (157583/500000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (356023/1000000)⟩, ⟨27, true, (9039/62500)⟩, ⟨17, true, (159603/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨237, true, (324343/1000000)⟩, ⟨15, true, (345603/1000000)⟩, ⟨48, true, (157583/500000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (356023/1000000)⟩, ⟨27, true, (9039/62500)⟩, ⟨36, true, (899/8000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨67, true, (135169/1000000)⟩, ⟨236, true, (61109/500000)⟩, ⟨467, true, (33001/250000)⟩, ⟨478, true, (35461/250000)⟩, ⟨347, true, (48687/250000)⟩, ⟨169, true, (72499/500000)⟩, ⟨167, true, (2531/20000)⟩, ⟨13, true, (345203/1000000)⟩, ⟨245, true, (79087/250000)⟩, ⟨148, true, (2719/12500)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [13, 48, 42], ⟨349, true, (95187/250000)⟩⟩, ⟨.polynomial 37, [52, 51, 16], ⟨137, true, (6251/20000)⟩⟩, ⟨.polynomial 38, [53, 51, 16], ⟨139, true, (165499/500000)⟩⟩, ⟨.polynomial 39, [14, 45, 40], ⟨469, true, (79501/250000)⟩⟩, ⟨.polynomial 6, [58, 53, 3, 55, 31], ⟨346, true, (110787/1000000)⟩⟩, ⟨.polynomial 45, [21, 46, 6, 3, 33], ⟨17, true, (79933/500000)⟩⟩, ⟨.polynomial 46, [58, 14, 7, 16, 22, 62, 41], ⟨126, true, (180263/1000000)⟩⟩, ⟨.polynomial 16, [24, 56, 63, 6, 65, 31, 37], ⟨456, true, (26073/200000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (26073/200000)⟩, ⟨126, true, (180263/1000000)⟩, ⟨17, true, (79933/500000)⟩, ⟨346, true, (110787/1000000)⟩, ⟨469, true, (79501/250000)⟩, ⟨139, true, (165499/500000)⟩, ⟨137, true, (6251/20000)⟩, ⟨349, true, (95187/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [24, 4, 5, 71, 69, 3, 42], ⟨146, true, (181519/1000000)⟩⟩, ⟨.polynomial 20, [16, 72, 4], ⟨34, true, (158081/500000)⟩⟩, ⟨.polynomial 22, [72, 4, 51], ⟨15, true, (172933/500000)⟩⟩, ⟨.polynomial 25, [69, 67, 3], ⟨245, true, (63273/200000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (172933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 8, 76, 20, 2, 65, 60], ⟨156, true, (334671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 9, 77, 21, 8, 12, 58], ⟨167, true, (63337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 65, 24, 22, 17, 68, 27], ⟨468, true, (25839/200000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (25839/200000)⟩, ⟨167, true, (63337/500000)⟩, ⟨156, true, (334671/1000000)⟩, ⟨13, true, (172933/500000)⟩, ⟨245, true, (63273/200000)⟩, ⟨15, true, (172933/500000)⟩, ⟨34, true, (158081/500000)⟩, ⟨146, true, (181519/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 57, 10, 78, 24, 72, 9], ⟨267, true, (109177/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 58, 11, 79, 7, 72, 71], ⟨347, true, (194787/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 59, 12, 80, 20, 63, 36], ⟨478, true, (141851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [39, 57, 79, 28, 85, 19, 78], ⟨236, true, (15281/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 39, 76, 0, 26, 25, 82], ⟨67, true, (4227/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 12, 72, 16, 87, 24, 86], ⟨26, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [50, 8, 73, 41, 86, 9], ⟨36, true, (56241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [51, 64, 21, 48, 10, 12], ⟨17, true, (16003/100000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (16003/100000)⟩, ⟨36, true, (56241/500000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (4227/31250)⟩, ⟨236, true, (15281/125000)⟩, ⟨478, true, (141851/1000000)⟩, ⟨347, true, (194787/1000000)⟩, ⟨267, true, (109177/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 65, 68, 70, 27, 28, 89], ⟨27, true, (144631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 66, 69, 71, 15, 89, 12], ⟨37, true, (89079/250000)⟩⟩, ⟨.polynomial 50, [29, 55], ⟨25, true, (96093/500000)⟩⟩, ⟨.polynomial 32, [5, 90, 85], ⟨24, true, (19159/62500)⟩⟩, ⟨.polynomial 33, [91, 88, 12], ⟨48, true, (63039/200000)⟩⟩, ⟨.polynomial 34, [91, 5, 70], ⟨15, true, (34603/100000)⟩⟩, ⟨.polynomial 51, [10, 13, 80], ⟨237, true, (12977/40000)⟩⟩, ⟨.polynomial 0, [13, 79, 73], ⟨349, true, (380787/1000000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (380787/1000000)⟩, ⟨237, true, (12977/40000)⟩, ⟨15, true, (34603/100000)⟩, ⟨48, true, (63039/200000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨37, true, (89079/250000)⟩, ⟨27, true, (144631/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨349, true, (380787/1000000)⟩, ⟨237, true, (12977/40000)⟩, ⟨15, true, (34603/100000)⟩, ⟨48, true, (63039/200000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨37, true, (89079/250000)⟩, ⟨27, true, (144631/1000000)⟩, ⟨36, true, (56241/500000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (4227/31250)⟩, ⟨236, true, (15281/125000)⟩, ⟨478, true, (141851/1000000)⟩, ⟨167, true, (63337/500000)⟩, ⟨13, true, (172933/500000)⟩, ⟨245, true, (63273/200000)⟩, ⟨148, true, (2719/12500)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 19, 20, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [46, 45, 13], ⟨137, true, (156337/500000)⟩⟩, ⟨.polynomial 6, [50, 45, 1, 47, 26], ⟨346, true, (13849/125000)⟩⟩, ⟨.polynomial 45, [16, 38, 4, 1, 28], ⟨17, true, (80069/500000)⟩⟩, ⟨.polynomial 46, [50, 12, 5, 14, 17, 54, 34], ⟨126, true, (36081/200000)⟩⟩, ⟨.polynomial 16, [19, 48, 55, 4, 57, 26, 31], ⟨456, true, (32593/250000)⟩⟩, ⟨.polynomial 20, [13, 62, 3], ⟨34, true, (158137/500000)⟩⟩, ⟨.polynomial 22, [62, 3, 42], ⟨15, true, (173069/500000)⟩⟩, ⟨.polynomial 25, [60, 58, 2], ⟨245, true, (79093/250000)⟩⟩]
def state30 : List Endpoint := [⟨245, true, (79093/250000)⟩, ⟨15, true, (173069/500000)⟩, ⟨34, true, (158137/500000)⟩, ⟨456, true, (32593/250000)⟩, ⟨126, true, (36081/200000)⟩, ⟨17, true, (80069/500000)⟩, ⟨346, true, (13849/125000)⟩, ⟨137, true, (156337/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 29, [1], ⟨13, true, (173069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 7, 66, 17, 2, 56, 51], ⟨156, true, (83677/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [42, 8, 67, 18, 7, 9, 49], ⟨167, true, (5069/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 56, 21, 19, 14, 59, 23], ⟨468, true, (129207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 48, 9, 68, 21, 63, 8], ⟨267, true, (109197/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 49, 10, 69, 7, 63, 62], ⟨347, true, (194803/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [44, 50, 11, 70, 17, 54, 30], ⟨478, true, (4433/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [33, 48, 70, 25, 75, 16, 69], ⟨236, true, (122259/1000000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (122259/1000000)⟩, ⟨478, true, (4433/31250)⟩, ⟨347, true, (194803/1000000)⟩, ⟨267, true, (109197/1000000)⟩, ⟨468, true, (129207/1000000)⟩, ⟨167, true, (5069/40000)⟩, ⟨156, true, (83677/250000)⟩, ⟨13, true, (173069/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 33, 67, 0, 23, 22, 72], ⟨67, true, (135301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 7, 63, 34, 75, 8], ⟨36, true, (112527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [44, 54, 17, 41, 9, 11], ⟨17, true, (32041/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 55, 58, 60, 23, 24, 78], ⟨27, true, (18079/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 56, 59, 61, 14, 78, 11], ⟨37, true, (89109/250000)⟩⟩, ⟨.polynomial 33, [78, 76, 9], ⟨48, true, (315207/1000000)⟩⟩, ⟨.polynomial 34, [78, 3, 58], ⟨15, true, (69241/200000)⟩⟩, ⟨.polynomial 51, [7, 10, 68], ⟨237, true, (40557/125000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (40557/125000)⟩, ⟨15, true, (69241/200000)⟩, ⟨48, true, (315207/1000000)⟩, ⟨37, true, (89109/250000)⟩, ⟨27, true, (18079/125000)⟩, ⟨17, true, (32041/200000)⟩, ⟨36, true, (112527/1000000)⟩, ⟨67, true, (135301/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 0, [10, 67, 61], ⟨349, true, (380803/1000000)⟩⟩, ⟨.polynomial 37, [71, 70, 14], ⟨137, true, (12509/40000)⟩⟩, ⟨.polynomial 6, [75, 70, 1, 72, 51], ⟨346, true, (55397/500000)⟩⟩, ⟨.polynomial 45, [18, 63, 4, 1, 53], ⟨17, true, (160249/1000000)⟩⟩, ⟨.polynomial 46, [75, 37, 5, 12, 19, 79, 59], ⟨126, true, (180463/1000000)⟩⟩, ⟨.polynomial 16, [21, 73, 80, 4, 82, 51, 56], ⟨456, true, (1043/8000)⟩⟩, ⟨.polynomial 19, [88, 64, 7, 73, 21, 65, 56], ⟨79, true, (129661/1000000)⟩⟩, ⟨.polynomial 20, [13, 88, 4], ⟨34, true, (316321/1000000)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (316321/1000000)⟩, ⟨79, true, (129661/1000000)⟩, ⟨456, true, (1043/8000)⟩, ⟨126, true, (180463/1000000)⟩, ⟨17, true, (160249/1000000)⟩, ⟨346, true, (55397/500000)⟩, ⟨137, true, (12509/40000)⟩, ⟨349, true, (380803/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨34, true, (316321/1000000)⟩, ⟨79, true, (129661/1000000)⟩, ⟨456, true, (1043/8000)⟩, ⟨126, true, (180463/1000000)⟩, ⟨17, true, (160249/1000000)⟩, ⟨346, true, (55397/500000)⟩, ⟨137, true, (12509/40000)⟩, ⟨237, true, (40557/125000)⟩, ⟨48, true, (315207/1000000)⟩, ⟨37, true, (89109/250000)⟩, ⟨27, true, (18079/125000)⟩, ⟨36, true, (112527/1000000)⟩, ⟨67, true, (135301/1000000)⟩, ⟨478, true, (4433/31250)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨148, true, (2719/12500)⟩, ⟨356, true, (142631/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 17, 36, 41, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [53, 4, 33], ⟨15, true, (346249/1000000)⟩⟩, ⟨.polynomial 25, [51, 49, 3], ⟨245, true, (2531/8000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (346249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [33, 8, 57, 14, 7, 9, 39], ⟨167, true, (25349/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [23, 46, 16, 15, 12, 49, 17], ⟨468, true, (32303/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 38, 9, 58, 20, 53, 8], ⟨267, true, (21841/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [34, 39, 10, 59, 6, 53, 52], ⟨347, true, (194809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [35, 40, 11, 60, 4, 32], ⟨137, false, (36293/62500)⟩⟩]
def state34 : List Endpoint := [⟨137, false, (36293/62500)⟩, ⟨347, true, (194809/1000000)⟩, ⟨267, true, (21841/200000)⟩, ⟨468, true, (32303/250000)⟩, ⟨167, true, (25349/200000)⟩, ⟨13, true, (346249/1000000)⟩, ⟨245, true, (2531/8000)⟩, ⟨15, true, (346249/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [36, 41, 12, 61, 16, 45, 24], ⟨478, true, (141857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [36, 41, 10, 62, 23, 7, 58], ⟨247, true, (5673/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [28, 41, 62, 22, 66, 17, 61], ⟨236, true, (122263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [37, 28, 59, 0, 21, 20, 64], ⟨67, true, (33829/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [37, 45, 18, 34, 9, 11], ⟨17, true, (160277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 46, 49, 51, 13, 68, 10], ⟨37, true, (178243/500000)⟩⟩, ⟨.polynomial 33, [68, 66, 9], ⟨48, true, (78803/250000)⟩⟩, ⟨.polynomial 34, [68, 2, 48], ⟨15, true, (346277/1000000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (346277/1000000)⟩, ⟨48, true, (78803/250000)⟩, ⟨37, true, (178243/500000)⟩, ⟨17, true, (160277/1000000)⟩, ⟨67, true, (33829/250000)⟩, ⟨236, true, (122263/1000000)⟩, ⟨247, true, (5673/15625)⟩, ⟨478, true, (141857/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [5, 10, 58], ⟨237, true, (81117/250000)⟩⟩, ⟨.polynomial 0, [10, 57, 51], ⟨349, true, (380809/1000000)⟩⟩, ⟨.polynomial 37, [61, 60, 14], ⟨137, true, (62549/200000)⟩⟩, ⟨.polynomial 53, [16, 61, 5, 62, 11], ⟨36, true, (56273/500000)⟩⟩, ⟨.polynomial 6, [66, 61, 2, 63, 44], ⟨346, true, (22159/200000)⟩⟩, ⟨.polynomial 45, [18, 54, 5, 2, 46], ⟨17, true, (80147/500000)⟩⟩, ⟨.polynomial 46, [66, 37, 6, 11, 19, 70, 51], ⟨126, true, (90243/500000)⟩⟩, ⟨.polynomial 20, [3, 77, 2], ⟨34, true, (316341/1000000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (316341/1000000)⟩, ⟨126, true, (90243/500000)⟩, ⟨17, true, (80147/500000)⟩, ⟨346, true, (22159/200000)⟩, ⟨36, true, (56273/500000)⟩, ⟨137, true, (62549/200000)⟩, ⟨349, true, (380809/1000000)⟩, ⟨237, true, (81117/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨34, true, (316341/1000000)⟩, ⟨126, true, (90243/500000)⟩, ⟨17, true, (80147/500000)⟩, ⟨346, true, (22159/200000)⟩, ⟨36, true, (56273/500000)⟩, ⟨137, true, (62549/200000)⟩, ⟨237, true, (81117/250000)⟩, ⟨48, true, (78803/250000)⟩, ⟨67, true, (33829/250000)⟩, ⟨247, true, (5673/15625)⟩, ⟨478, true, (141857/1000000)⟩, ⟨26, true, (3767/31250)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 9, 12, 14, 15, 39, 42, 43, 44, 45, 46, 47, 48, 49, 52, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [41, 2, 23], ⟨15, true, (173147/500000)⟩⟩, ⟨.polynomial 29, [0], ⟨13, true, (173147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [23, 5, 44, 6, 4, 7, 28], ⟨167, true, (63377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [16, 34, 11, 7, 10, 37, 13], ⟨468, true, (64607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [24, 27, 6, 45, 15, 41, 5], ⟨267, true, (109209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [25, 28, 7, 46, 5, 41, 40], ⟨347, true, (48703/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [26, 29, 8, 47, 4, 25], ⟨137, false, (290341/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 29, 47, 15, 51, 13, 46], ⟨236, true, (15283/125000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (15283/125000)⟩, ⟨137, false, (290341/500000)⟩, ⟨347, true, (48703/250000)⟩, ⟨267, true, (109209/1000000)⟩, ⟨468, true, (64607/500000)⟩, ⟨167, true, (63377/500000)⟩, ⟨13, true, (173147/500000)⟩, ⟨15, true, (173147/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [27, 31, 13, 24, 6, 7], ⟨17, true, (32061/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [28, 32, 14, 25, 23, 24], ⟨347, false, (496421/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 33, 36, 37, 10, 53, 8], ⟨37, true, (356507/1000000)⟩⟩, ⟨.polynomial 33, [53, 51, 7], ⟨48, true, (157607/500000)⟩⟩, ⟨.polynomial 34, [53, 3, 35], ⟨15, true, (69261/200000)⟩⟩, ⟨.polynomial 51, [5, 8, 44], ⟨237, true, (324473/1000000)⟩⟩, ⟨.polynomial 0, [8, 43, 38], ⟨349, true, (95203/250000)⟩⟩, ⟨.polynomial 37, [47, 46, 12], ⟨137, true, (156377/500000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (156377/500000)⟩, ⟨349, true, (95203/250000)⟩, ⟨237, true, (324473/1000000)⟩, ⟨15, true, (69261/200000)⟩, ⟨48, true, (157607/500000)⟩, ⟨37, true, (356507/1000000)⟩, ⟨347, false, (496421/1000000)⟩, ⟨17, true, (32061/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨137, true, (156377/500000)⟩, ⟨349, true, (95203/250000)⟩, ⟨237, true, (324473/1000000)⟩, ⟨15, true, (69261/200000)⟩, ⟨48, true, (157607/500000)⟩, ⟨37, true, (356507/1000000)⟩, ⟨347, false, (496421/1000000)⟩, ⟨137, false, (290341/500000)⟩, ⟨13, true, (173147/500000)⟩, ⟨247, true, (5673/15625)⟩, ⟨357, true, (172429/1000000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨249, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 9, 14, 25, 32, 34, 35, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 54, 57, 58] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [8, 21, 5, 22, 7], ⟨36, true, (56279/500000)⟩⟩, ⟨.polynomial 6, [25, 21, 2, 23, 12], ⟨346, true, (27699/250000)⟩⟩, ⟨.polynomial 45, [10, 16, 5, 2, 14], ⟨17, true, (160313/1000000)⟩⟩, ⟨.polynomial 54, [5, 18, 12, 22, 9], ⟨279, true, (25761/200000)⟩⟩, ⟨.polynomial 22, [30, 1, 18], ⟨15, true, (346313/1000000)⟩⟩, ⟨.polynomial 29, [0], ⟨13, true, (346313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [19, 4, 33, 5, 1, 29, 24], ⟨156, true, (334731/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 21, 7, 17, 1, 2], ⟨17, true, (80159/500000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (80159/500000)⟩, ⟨156, true, (334731/1000000)⟩, ⟨13, true, (346313/1000000)⟩, ⟨15, true, (346313/1000000)⟩, ⟨279, true, (25761/200000)⟩, ⟨17, true, (160313/1000000)⟩, ⟨346, true, (27699/250000)⟩, ⟨36, true, (56279/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-346313/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-157607/500000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-334731/1000000),[])]
def factor5 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-324473/1000000),[])]
def factor6 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-80159/500000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-25761/200000),[])]
def factor8 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (346313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((346313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (157607/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((157607/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (334731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((334731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (324473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((324473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (80159/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((80159/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (25761/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((25761/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(5063/10000)), ((529671/1000000),(220/251)), ((85061/200000),(220/251)), ((529671/1000000),(220/251)), ((518617/1000000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(593787/1000000)), ((230729/1000000),(161721/250000)), ((275627/500000),(220/251)), ((702049/1000000),1), ((31/251),(561281/1000000)), ((31/251),(508989/1000000)), ((375061/500000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(5063/10000)), ((529671/1000000),(220/251)), ((85061/200000),(220/251)), ((529671/1000000),(220/251)), ((518617/1000000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(593787/1000000)), ((212909/1000000),(161721/250000)), ((17217/31250),(220/251)), ((702049/1000000),1), ((31/251),(561281/1000000)), ((31/251),(508989/1000000)), ((375061/500000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(518617/1000000)⟩, ⟨1,3,true,(85061/200000)⟩, ⟨1,11,false,(561281/1000000)⟩, ⟨2,13,true,(90763/125000)⟩, ⟨3,13,true,(375061/500000)⟩, ⟨4,7,false,(593787/1000000)⟩, ⟨5,1,false,(5063/10000)⟩, ⟨6,8,true,(212909/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,8,true,(230729/1000000)⟩, ⟨8,9,true,(275627/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_bounds p hbox hs hstate39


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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmm
