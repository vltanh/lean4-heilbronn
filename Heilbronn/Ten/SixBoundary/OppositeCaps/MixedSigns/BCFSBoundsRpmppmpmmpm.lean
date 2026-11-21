module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmpmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmppmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmpmmpm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-63037051389/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8891881071/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-286537621/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1530422643/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4720128957/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9023664601/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-148389671103/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-35786297121/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-481202031/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-9525287643/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (101614717407/125000000000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨278, false, (83543056797/125000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨237, false, (7337324337/12500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨37, false, (160921993729/250000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨28, false, (237049473197/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (54306861483/250000000000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (166818550521/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨34, true, (88799718287/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (101614717407/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101614717407/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (368785838091/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((368785838091/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (9377/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((9377/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (109227/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((109227/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51278080187/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51278080187/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218693876937/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218693876937/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (83543056797/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((83543056797/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (12932291477/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((12932291477/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (41132716241/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((41132716241/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54734764101/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54734764101/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (7337324337/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((7337324337/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (821453331/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((821453331/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (1024221579/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((1024221579/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (821453331/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((821453331/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (4107262881/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((4107262881/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (37603/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((37603/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (60298075479/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((60298075479/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (160921993729/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((160921993729/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (4107262881/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((4107262881/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (109227/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((109227/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (4111049493/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((4111049493/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (237049473197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((237049473197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (152627252091/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-152627252091/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (62589024587/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-62589024587/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (54824151869/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-54824151869/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (54306861483/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-54306861483/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (66555943619/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-66555943619/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (15773/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-15773/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (266864069217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-266864069217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11141211231/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11141211231/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (166818550521/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-166818550521/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (888950507/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-888950507/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (556867030343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-556867030343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (88799718287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-88799718287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (3519389609/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-3519389609/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [41, 36, 28], ⟨349, true, (403227/1000000)⟩⟩, ⟨.polynomial 1, [67, 55, 65, 58, 17], ⟨56, true, (85841/500000)⟩⟩, ⟨.polynomial 2, [73, 50, 70, 52, 9], ⟨24, true, (42253/200000)⟩⟩, ⟨.polynomial 3, [69, 43, 65, 46, 23], ⟨358, true, (21161/200000)⟩⟩, ⟨.polynomial 4, [71, 42, 68, 46, 22], ⟨346, true, (125617/1000000)⟩⟩, ⟨.polynomial 5, [70, 45, 67, 47, 25], ⟨138, true, (26529/125000)⟩⟩, ⟨.polynomial 6, [68, 5, 67, 46, 26], ⟨389, true, (2631/15625)⟩⟩, ⟨.polynomial 7, [73, 45, 71, 46, 25], ⟨356, true, (19549/125000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (19549/125000)⟩, ⟨389, true, (2631/15625)⟩, ⟨138, true, (26529/125000)⟩, ⟨346, true, (125617/1000000)⟩, ⟨358, true, (21161/200000)⟩, ⟨24, true, (42253/200000)⟩, ⟨56, true, (85841/500000)⟩, ⟨349, true, (403227/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 33, 63, 47, 22], ⟨139, true, (117069/1000000)⟩⟩, ⟨.polynomial 9, [59, 73, 40, 82, 58, 74, 29], ⟨126, true, (24697/200000)⟩⟩, ⟨.polynomial 10, [32, 76, 46, 69, 1, 68, 23], ⟨137, true, (134857/1000000)⟩⟩, ⟨.polynomial 11, [41, 68, 34, 71, 40, 69, 25], ⟨478, true, (111859/1000000)⟩⟩, ⟨.polynomial 12, [77, 61, 50, 9, 76, 62, 24], ⟨16, true, (454/3125)⟩⟩, ⟨.polynomial 13, [51, 61, 50, 63, 7, 62, 25], ⟨168, true, (145417/1000000)⟩⟩, ⟨.polynomial 14, [57, 84, 74, 67, 80, 63, 34], ⟨256, true, (97369/1000000)⟩⟩, ⟨.polynomial 15, [12, 53, 64, 80, 85, 57, 26], ⟨46, true, (144731/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (144731/1000000)⟩, ⟨256, true, (97369/1000000)⟩, ⟨168, true, (145417/1000000)⟩, ⟨16, true, (454/3125)⟩, ⟨478, true, (111859/1000000)⟩, ⟨137, true, (134857/1000000)⟩, ⟨126, true, (24697/200000)⟩, ⟨139, true, (117069/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 5, 50, 81, 74, 58, 19], ⟨47, true, (569/5000)⟩⟩, ⟨.polynomial 17, [66, 11, 62, 59, 65, 55, 28], ⟨468, true, (36217/250000)⟩⟩, ⟨.polynomial 18, [3, 12, 63, 57, 65, 56, 29], ⟨568, true, (74257/500000)⟩⟩, ⟨.polynomial 19, [91, 49, 77, 69, 88, 54, 34], ⟨257, true, (103241/1000000)⟩⟩, ⟨.polynomial 20, [86, 50, 78, 62, 83, 55, 35], ⟨357, true, (181143/1000000)⟩⟩, ⟨.polynomial 21, [1, 50, 65, 56, 68, 51, 30], ⟨578, true, (51199/500000)⟩⟩, ⟨.polynomial 22, [19, 49, 72, 80, 93, 56, 37], ⟨257, true, (51813/500000)⟩⟩, ⟨.polynomial 23, [89, 45, 82, 59, 88, 47, 26], ⟨79, true, (59327/500000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (59327/500000)⟩, ⟨257, true, (51813/500000)⟩, ⟨578, true, (51199/500000)⟩, ⟨357, true, (181143/1000000)⟩, ⟨257, true, (103241/1000000)⟩, ⟨568, true, (74257/500000)⟩, ⟨468, true, (36217/250000)⟩, ⟨47, true, (569/5000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 8, 19], ⟨34, true, (90837/250000)⟩⟩, ⟨.polynomial 25, [89, 12, 63], ⟨13, true, (4141/12500)⟩⟩, ⟨.polynomial 26, [9, 82, 56], ⟨14, true, (1499/5000)⟩⟩, ⟨.polynomial 27, [85, 3, 51], ⟨59, true, (152327/500000)⟩⟩, ⟨.polynomial 28, [81, 77, 23], ⟨234, true, (311617/1000000)⟩⟩, ⟨.polynomial 29, [82, 19, 67], ⟨123, true, (61897/200000)⟩⟩, ⟨.polynomial 30, [79, 75, 12], ⟨248, true, (82717/250000)⟩⟩, ⟨.polynomial 31, [16, 76, 12], ⟨258, true, (338883/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (338883/1000000)⟩, ⟨248, true, (82717/250000)⟩, ⟨123, true, (61897/200000)⟩, ⟨234, true, (311617/1000000)⟩, ⟨59, true, (152327/500000)⟩, ⟨14, true, (1499/5000)⟩, ⟨13, true, (4141/12500)⟩, ⟨34, true, (90837/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 77, 18], ⟨128, true, (180951/500000)⟩⟩, ⟨.polynomial 33, [12, 69, 57], ⟨359, true, (367143/1000000)⟩⟩, ⟨.polynomial 34, [64, 22, 57], ⟨148, true, (297859/1000000)⟩⟩, ⟨.polynomial 35, [103, 41], ⟨27, true, (24181/250000)⟩⟩, ⟨.polynomial 36, [10, 53], ⟨17, true, (122833/1000000)⟩⟩, ⟨.polynomial 37, [7, 47], ⟨127, true, (26381/200000)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (311617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 84, 93, 109, 12, 89, 4], ⟨146, true, (86127/250000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (86127/250000)⟩, ⟨123, true, (311617/1000000)⟩, ⟨127, true, (26381/200000)⟩, ⟨17, true, (122833/1000000)⟩, ⟨27, true, (24181/250000)⟩, ⟨148, true, (297859/1000000)⟩, ⟨359, true, (367143/1000000)⟩, ⟨128, true, (180951/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 32, 38, 104, 95, 31, 65], ⟨169, true, (1527/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [59, 79, 28, 105, 16, 83], ⟨346, true, (12677/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [60, 80, 29, 106, 102, 85, 77], ⟨456, true, (26569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 80, 97, 107, 102, 82, 69], ⟨156, true, (335969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [59, 74, 7, 27, 16, 76, 69], ⟨579, true, (119173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 72, 8, 103, 115, 30, 35], ⟨267, true, (9813/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [60, 73, 9, 104, 114, 14, 13], ⟨278, true, (12077/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 74, 10, 105, 22, 90, 89], ⟨347, true, (5431/25000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (5431/25000)⟩, ⟨278, true, (12077/40000)⟩, ⟨267, true, (9813/100000)⟩, ⟨579, true, (119173/1000000)⟩, ⟨156, true, (335969/1000000)⟩, ⟨456, true, (26569/200000)⟩, ⟨346, true, (12677/100000)⟩, ⟨169, true, (1527/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨347, true, (5431/25000)⟩, ⟨278, true, (12077/40000)⟩, ⟨267, true, (9813/100000)⟩, ⟨579, true, (119173/1000000)⟩, ⟨156, true, (335969/1000000)⟩, ⟨456, true, (26569/200000)⟩, ⟨346, true, (12677/100000)⟩, ⟨169, true, (1527/15625)⟩, ⟨146, true, (86127/250000)⟩, ⟨123, true, (311617/1000000)⟩, ⟨127, true, (26381/200000)⟩, ⟨17, true, (122833/1000000)⟩, ⟨27, true, (24181/250000)⟩, ⟨148, true, (297859/1000000)⟩, ⟨359, true, (367143/1000000)⟩, ⟨258, true, (338883/1000000)⟩, ⟨248, true, (82717/250000)⟩, ⟨14, true, (1499/5000)⟩, ⟨13, true, (4141/12500)⟩, ⟨79, true, (59327/500000)⟩, ⟨257, true, (51813/500000)⟩, ⟨578, true, (51199/500000)⟩, ⟨357, true, (181143/1000000)⟩, ⟨47, true, (569/5000)⟩, ⟨46, true, (144731/1000000)⟩, ⟨256, true, (97369/1000000)⟩, ⟨137, true, (134857/1000000)⟩, ⟨126, true, (24697/200000)⟩, ⟨356, true, (19549/125000)⟩, ⟨389, true, (2631/15625)⟩, ⟨358, true, (21161/200000)⟩, ⟨24, true, (42253/200000)⟩, ⟨158, false, (101614717407/125000000000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 22, 24, 25, 26, 27, 31, 32, 33, 37, 38, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 68, 70, 71, 73, 74, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 110, 111, 112, 114, 116, 119, 120, 121] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 53, 11, 75, 24, 5, 8], ⟨467, true, (164481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,8, false⟩, [44, 4, 20, 76, 79, 31, 30], ⟨378, true, (146069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [44, 8, 70, 74, 86, 83, 79], ⟨56, true, (57567/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [45, 9, 71, 75, 86, 21, 20], ⟨16, true, (78073/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 10, 72, 76, 16, 83, 27], ⟨67, true, (125007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [46, 66, 32, 77, 75, 70, 63], ⟨456, true, (132879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [47, 67, 33, 78, 22, 69, 19], ⟨468, true, (155653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [48, 68, 34, 79, 22, 37, 59], ⟨568, true, (33403/200000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (33403/200000)⟩, ⟨468, true, (155653/1000000)⟩, ⟨456, true, (132879/1000000)⟩, ⟨67, true, (125007/1000000)⟩, ⟨16, true, (78073/500000)⟩, ⟨56, true, (57567/250000)⟩, ⟨378, true, (146069/1000000)⟩, ⟨467, true, (164481/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 69, 35, 80, 9, 6, 58], ⟨678, true, (66269/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 62, 19, 29, 25, 66, 22], ⟨478, true, (29139/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 65, 36, 10, 24, 66, 61], ⟨579, true, (3817/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 65, 70, 11, 20, 80, 78], ⟨127, true, (83869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 1, 71, 34, 30, 88, 86], ⟨17, true, (19357/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [47, 2, 72, 35, 74, 17, 20], ⟨167, true, (124263/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [47, 64, 4, 69, 45, 97, 96], ⟨27, true, (32841/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 65, 36, 68, 43, 76, 75], ⟨367, true, (25063/250000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (25063/250000)⟩, ⟨27, true, (32841/250000)⟩, ⟨167, true, (124263/1000000)⟩, ⟨17, true, (19357/125000)⟩, ⟨127, true, (83869/500000)⟩, ⟨579, true, (3817/31250)⟩, ⟨478, true, (29139/200000)⟩, ⟨678, true, (66269/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨367, true, (25063/250000)⟩, ⟨27, true, (32841/250000)⟩, ⟨167, true, (124263/1000000)⟩, ⟨17, true, (19357/125000)⟩, ⟨127, true, (83869/500000)⟩, ⟨579, true, (3817/31250)⟩, ⟨478, true, (29139/200000)⟩, ⟨678, true, (66269/500000)⟩, ⟨568, true, (33403/200000)⟩, ⟨468, true, (155653/1000000)⟩, ⟨456, true, (132879/1000000)⟩, ⟨67, true, (125007/1000000)⟩, ⟨16, true, (78073/500000)⟩, ⟨56, true, (57567/250000)⟩, ⟨467, true, (164481/1000000)⟩, ⟨267, true, (9813/100000)⟩, ⟨13, true, (4141/12500)⟩, ⟨256, true, (97369/1000000)⟩, ⟨356, true, (19549/125000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 34, 41, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 96, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [16, 32], ⟨18, true, (3061/12500)⟩⟩, ⟨.polynomial 40, [63, 13, 47], ⟨13, true, (171073/500000)⟩⟩, ⟨.polynomial 41, [64, 13, 2], ⟨37, true, (318259/1000000)⟩⟩, ⟨.polynomial 42, [63, 6, 41], ⟨15, true, (42607/125000)⟩⟩, ⟨.polynomial 43, [57, 55, 13], ⟨248, true, (341653/1000000)⟩⟩, ⟨.polynomial 44, [22, 56, 13], ⟨258, true, (44673/125000)⟩⟩, ⟨.polynomial 45, [21, 57, 13], ⟨278, true, (80917/250000)⟩⟩, ⟨.polynomial 46, [47, 21, 9], ⟨146, true, (23859/62500)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (23859/62500)⟩, ⟨278, true, (80917/250000)⟩, ⟨258, true, (44673/125000)⟩, ⟨248, true, (341653/1000000)⟩, ⟨15, true, (42607/125000)⟩, ⟨37, true, (318259/1000000)⟩, ⟨13, true, (171073/500000)⟩, ⟨18, true, (3061/12500)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [48, 14, 44], ⟨148, true, (66339/200000)⟩⟩, ⟨.polynomial 2, [74, 4, 73, 63, 33], ⟨24, true, (43661/200000)⟩⟩, ⟨.polynomial 8, [8, 47, 69, 57, 40], ⟨139, true, (25201/200000)⟩⟩, ⟨.polynomial 9, [65, 73, 3, 78, 64, 9, 45], ⟨126, true, (17781/125000)⟩⟩, ⟨.polynomial 10, [47, 75, 56, 8, 1, 72, 41], ⟨137, true, (1159/8000)⟩⟩, ⟨.polynomial 48, [63, 16, 56, 10, 62, 73, 34], ⟨47, true, (62311/500000)⟩⟩, ⟨.polynomial 49, [63, 65, 6, 70, 60, 9, 38], ⟨346, true, (141111/1000000)⟩⟩, ⟨.polynomial 19, [81, 55, 75, 69, 16, 58, 46], ⟨257, true, (54813/500000)⟩⟩]
def state9 : List Endpoint := [⟨257, true, (54813/500000)⟩, ⟨346, true, (141111/1000000)⟩, ⟨47, true, (62311/500000)⟩, ⟨137, true, (1159/8000)⟩, ⟨126, true, (17781/125000)⟩, ⟨139, true, (25201/200000)⟩, ⟨24, true, (43661/200000)⟩, ⟨148, true, (66339/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [79, 56, 76, 65, 13, 59, 47], ⟨357, true, (93839/500000)⟩⟩, ⟨.polynomial 21, [1, 8, 10, 60, 11, 57, 43], ⟨578, true, (125737/1000000)⟩⟩, ⟨.polynomial 50, [83, 27, 17, 71, 82, 10, 42], ⟨46, true, (21711/125000)⟩⟩, ⟨.polynomial 24, [81, 0, 4], ⟨34, true, (407799/1000000)⟩⟩, ⟨.polynomial 26, [6, 23, 60], ⟨14, true, (186239/500000)⟩⟩, ⟨.polynomial 29, [78, 9, 67], ⟨123, true, (41031/125000)⟩⟩, ⟨.polynomial 33, [5, 66, 27], ⟨359, true, (201411/500000)⟩⟩, ⟨.polynomial 51, [61, 5, 59], ⟨158, true, (311737/1000000)⟩⟩]
def state10 : List Endpoint := [⟨158, true, (311737/1000000)⟩, ⟨359, true, (201411/500000)⟩, ⟨123, true, (41031/125000)⟩, ⟨14, true, (186239/500000)⟩, ⟨34, true, (407799/1000000)⟩, ⟨46, true, (21711/125000)⟩, ⟨578, true, (125737/1000000)⟩, ⟨357, true, (93839/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 42, 37, 86, 83, 13, 61], ⟨169, true, (101697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 70, 83, 87, 21, 72, 1], ⟨156, true, (362947/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [56, 64, 29, 86, 6, 76, 75], ⟨347, true, (22353/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 65, 30, 87, 8, 37, 19], ⟨467, true, (10867/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 13, 81, 85, 93, 26, 7], ⟨16, true, (167999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 14, 82, 86, 30, 26, 15], ⟨67, true, (30709/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 76, 18, 87, 85, 80, 73], ⟨456, true, (132907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [58, 77, 19, 88, 26, 79, 22], ⟨468, true, (10123/62500)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (10123/62500)⟩, ⟨456, true, (132907/1000000)⟩, ⟨67, true, (30709/200000)⟩, ⟨16, true, (167999/1000000)⟩, ⟨467, true, (10867/62500)⟩, ⟨347, true, (22353/100000)⟩, ⟨156, true, (362947/1000000)⟩, ⟨169, true, (101697/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [57, 70, 36, 16, 27, 74, 23], ⟨478, true, (76459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 73, 20, 6, 10, 74, 70], ⟨579, true, (62969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [56, 73, 78, 7, 12, 88, 86], ⟨127, true, (169623/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 1, 79, 18, 33, 31, 94], ⟨17, true, (82777/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 2, 80, 19, 82, 10, 11], ⟨167, true, (64321/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [56, 73, 4, 77, 27, 102, 101], ⟨27, true, (33063/250000)⟩⟩, ⟨.polynomial 39, [36, 70], ⟨18, true, (15807/62500)⟩⟩, ⟨.polynomial 40, [101, 10, 85], ⟨13, true, (353999/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (353999/1000000)⟩, ⟨18, true, (15807/62500)⟩, ⟨27, true, (33063/250000)⟩, ⟨167, true, (64321/500000)⟩, ⟨17, true, (82777/500000)⟩, ⟨127, true, (169623/1000000)⟩, ⟨579, true, (62969/500000)⟩, ⟨478, true, (76459/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨13, true, (353999/1000000)⟩, ⟨18, true, (15807/62500)⟩, ⟨27, true, (33063/250000)⟩, ⟨167, true, (64321/500000)⟩, ⟨17, true, (82777/500000)⟩, ⟨127, true, (169623/1000000)⟩, ⟨579, true, (62969/500000)⟩, ⟨478, true, (76459/500000)⟩, ⟨468, true, (10123/62500)⟩, ⟨456, true, (132907/1000000)⟩, ⟨67, true, (30709/200000)⟩, ⟨467, true, (10867/62500)⟩, ⟨367, true, (25063/250000)⟩, ⟨56, true, (57567/250000)⟩, ⟨356, true, (19549/125000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 40, 53, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [56, 10, 12], ⟨37, true, (346797/1000000)⟩⟩, ⟨.polynomial 42, [55, 5, 34], ⟨15, true, (175777/500000)⟩⟩, ⟨.polynomial 43, [49, 47, 10], ⟨248, true, (5437/15625)⟩⟩, ⟨.polynomial 46, [38, 14, 6], ⟨146, true, (197757/500000)⟩⟩, ⟨.polynomial 47, [39, 11, 35], ⟨148, true, (169459/500000)⟩⟩, ⟨.polynomial 2, [64, 2, 63, 53, 25], ⟨24, true, (109507/500000)⟩⟩, ⟨.polynomial 8, [6, 38, 59, 47, 31], ⟨139, true, (63841/500000)⟩⟩, ⟨.polynomial 9, [55, 63, 3, 68, 54, 7, 36], ⟨126, true, (145147/1000000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (145147/1000000)⟩, ⟨139, true, (63841/500000)⟩, ⟨24, true, (109507/500000)⟩, ⟨148, true, (169459/500000)⟩, ⟨146, true, (197757/500000)⟩, ⟨248, true, (5437/15625)⟩, ⟨15, true, (175777/500000)⟩, ⟨37, true, (346797/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [38, 65, 47, 6, 1, 62, 32], ⟨137, true, (73313/500000)⟩⟩, ⟨.polynomial 48, [53, 13, 47, 8, 52, 63, 26], ⟨47, true, (26051/200000)⟩⟩, ⟨.polynomial 49, [53, 55, 6, 60, 50, 7, 30], ⟨346, true, (17921/125000)⟩⟩, ⟨.polynomial 19, [71, 46, 65, 59, 13, 49, 37], ⟨257, true, (54887/500000)⟩⟩, ⟨.polynomial 20, [69, 47, 66, 55, 11, 50, 38], ⟨357, true, (48107/250000)⟩⟩, ⟨.polynomial 50, [72, 21, 14, 60, 71, 9, 33], ⟨46, true, (89971/500000)⟩⟩, ⟨.polynomial 24, [70, 0, 3], ⟨34, true, (41631/100000)⟩⟩, ⟨.polynomial 26, [5, 19, 50], ⟨14, true, (388809/1000000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (388809/1000000)⟩, ⟨34, true, (41631/100000)⟩, ⟨46, true, (89971/500000)⟩, ⟨357, true, (48107/250000)⟩, ⟨257, true, (54887/500000)⟩, ⟨346, true, (17921/125000)⟩, ⟨47, true, (26051/200000)⟩, ⟨137, true, (73313/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [67, 8, 56], ⟨123, true, (331147/1000000)⟩⟩, ⟨.polynomial 33, [4, 56, 23], ⟨359, true, (205683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 32, 31, 74, 71, 11, 50], ⟨169, true, (102139/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 52, 23, 73, 4, 63, 62], ⟨347, true, (44947/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 53, 24, 74, 6, 29, 16], ⟨467, true, (88363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 10, 68, 72, 80, 21, 5], ⟨16, true, (171997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 11, 69, 73, 24, 21, 12], ⟨67, true, (161413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [45, 63, 15, 74, 72, 67, 61], ⟨456, true, (8307/62500)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (8307/62500)⟩, ⟨67, true, (161413/1000000)⟩, ⟨16, true, (171997/1000000)⟩, ⟨467, true, (88363/500000)⟩, ⟨347, true, (44947/200000)⟩, ⟨169, true, (102139/1000000)⟩, ⟨359, true, (205683/500000)⟩, ⟨123, true, (331147/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 64, 16, 75, 21, 66, 19], ⟨468, true, (40971/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [46, 58, 30, 13, 22, 62, 20], ⟨478, true, (77319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 61, 17, 6, 8, 62, 58], ⟨579, true, (63423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [45, 61, 66, 7, 10, 75, 73], ⟨127, true, (5311/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 62, 67, 8, 68, 24, 9], ⟨167, true, (64897/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 2, 68, 16, 29, 27, 82], ⟨17, true, (84593/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [45, 61, 4, 65, 24, 89, 88], ⟨27, true, (132341/1000000)⟩⟩, ⟨.polynomial 39, [31, 58], ⟨18, true, (130837/500000)⟩⟩]
def state16 : List Endpoint := [⟨18, true, (130837/500000)⟩, ⟨27, true, (132341/1000000)⟩, ⟨17, true, (84593/500000)⟩, ⟨167, true, (64897/500000)⟩, ⟨127, true, (5311/31250)⟩, ⟨579, true, (63423/500000)⟩, ⟨478, true, (77319/500000)⟩, ⟨468, true, (40971/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨18, true, (130837/500000)⟩, ⟨27, true, (132341/1000000)⟩, ⟨17, true, (84593/500000)⟩, ⟨167, true, (64897/500000)⟩, ⟨127, true, (5311/31250)⟩, ⟨579, true, (63423/500000)⟩, ⟨478, true, (77319/500000)⟩, ⟨468, true, (40971/250000)⟩, ⟨456, true, (8307/62500)⟩, ⟨67, true, (161413/1000000)⟩, ⟨16, true, (171997/1000000)⟩, ⟨467, true, (88363/500000)⟩, ⟨367, true, (25063/250000)⟩, ⟨56, true, (57567/250000)⟩, ⟨356, true, (19549/125000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [55, 10, 39], ⟨13, true, (357997/1000000)⟩⟩, ⟨.polynomial 41, [56, 10, 13], ⟨37, true, (70933/200000)⟩⟩, ⟨.polynomial 42, [55, 4, 34], ⟨15, true, (177593/500000)⟩⟩, ⟨.polynomial 43, [49, 47, 10], ⟨248, true, (87471/250000)⟩⟩, ⟨.polynomial 46, [38, 15, 7], ⟨146, true, (2497/6250)⟩⟩, ⟨.polynomial 47, [39, 11, 35], ⟨148, true, (170319/500000)⟩⟩, ⟨.polynomial 2, [64, 2, 63, 53, 26], ⟨24, true, (21923/100000)⟩⟩, ⟨.polynomial 8, [6, 38, 59, 47, 31], ⟨139, true, (16031/125000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (16031/125000)⟩, ⟨24, true, (21923/100000)⟩, ⟨148, true, (170319/500000)⟩, ⟨146, true, (2497/6250)⟩, ⟨248, true, (87471/250000)⟩, ⟨15, true, (177593/500000)⟩, ⟨37, true, (70933/200000)⟩, ⟨13, true, (357997/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 9, [55, 63, 3, 68, 54, 7, 36], ⟨126, true, (36513/250000)⟩⟩, ⟨.polynomial 48, [52, 11, 46, 7, 51, 62, 26], ⟨47, true, (131907/1000000)⟩⟩, ⟨.polynomial 49, [52, 54, 5, 59, 49, 6, 30], ⟨346, true, (72017/500000)⟩⟩, ⟨.polynomial 19, [70, 45, 64, 58, 12, 48, 36], ⟨257, true, (109789/1000000)⟩⟩, ⟨.polynomial 20, [68, 46, 65, 54, 10, 49, 37], ⟨357, true, (193737/1000000)⟩⟩, ⟨.polynomial 50, [71, 20, 13, 59, 70, 8, 33], ⟨46, true, (45623/250000)⟩⟩, ⟨.polynomial 23, [70, 43, 11, 52, 13, 19, 31], ⟨79, true, (149037/1000000)⟩⟩, ⟨.polynomial 24, [70, 1, 4], ⟨34, true, (209763/500000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (209763/500000)⟩, ⟨79, true, (149037/1000000)⟩, ⟨46, true, (45623/250000)⟩, ⟨357, true, (193737/1000000)⟩, ⟨257, true, (109789/1000000)⟩, ⟨346, true, (72017/500000)⟩, ⟨47, true, (131907/1000000)⟩, ⟨126, true, (36513/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [6, 18, 50], ⟨14, true, (394093/1000000)⟩⟩, ⟨.polynomial 27, [70, 2, 22], ⟨59, true, (368883/1000000)⟩⟩, ⟨.polynomial 29, [68, 9, 57], ⟨123, true, (83013/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 33, 32, 74, 71, 11, 50], ⟨169, true, (6393/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 54, 22, 10, 2, 55, 51], ⟨579, true, (25423/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 53, 23, 74, 5, 64, 63], ⟨347, true, (22519/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 54, 24, 75, 8, 30, 17], ⟨467, true, (88829/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 12, 69, 73, 81, 22, 6], ⟨16, true, (86657/500000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (86657/500000)⟩, ⟨467, true, (88829/500000)⟩, ⟨347, true, (22519/100000)⟩, ⟨579, true, (25423/200000)⟩, ⟨169, true, (6393/62500)⟩, ⟨123, true, (83013/250000)⟩, ⟨59, true, (368883/1000000)⟩, ⟨14, true, (394093/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 13, 70, 74, 25, 22, 14], ⟨67, true, (81803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [47, 64, 16, 75, 73, 68, 62], ⟨456, true, (132913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 65, 17, 76, 22, 67, 20], ⟨468, true, (82199/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 59, 31, 15, 23, 63, 21], ⟨478, true, (155089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [46, 61, 66, 6, 9, 75, 73], ⟨127, true, (85027/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 62, 67, 7, 68, 24, 9], ⟨167, true, (65147/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 9, 68, 17, 29, 27, 82], ⟨17, true, (21301/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [46, 61, 3, 65, 24, 89, 88], ⟨27, true, (8273/62500)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (8273/62500)⟩, ⟨17, true, (21301/125000)⟩, ⟨167, true, (65147/500000)⟩, ⟨127, true, (85027/500000)⟩, ⟨478, true, (155089/1000000)⟩, ⟨468, true, (82199/500000)⟩, ⟨456, true, (132913/1000000)⟩, ⟨67, true, (81803/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (8273/62500)⟩, ⟨17, true, (21301/125000)⟩, ⟨167, true, (65147/500000)⟩, ⟨127, true, (85027/500000)⟩, ⟨478, true, (155089/1000000)⟩, ⟨468, true, (82199/500000)⟩, ⟨456, true, (132913/1000000)⟩, ⟨67, true, (81803/500000)⟩, ⟨16, true, (86657/500000)⟩, ⟨467, true, (88829/500000)⟩, ⟨579, true, (25423/200000)⟩, ⟨13, true, (357997/1000000)⟩, ⟨367, true, (25063/250000)⟩, ⟨56, true, (57567/250000)⟩, ⟨356, true, (19549/125000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 31, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [11, 26], ⟨18, true, (264629/1000000)⟩⟩, ⟨.polynomial 40, [56, 9, 40], ⟨13, true, (179657/500000)⟩⟩, ⟨.polynomial 41, [57, 9, 14], ⟨37, true, (178429/500000)⟩⟩, ⟨.polynomial 42, [56, 4, 35], ⟨15, true, (44551/125000)⟩⟩, ⟨.polynomial 43, [50, 48, 9], ⟨248, true, (175199/500000)⟩⟩, ⟨.polynomial 46, [39, 14, 7], ⟨146, true, (50119/125000)⟩⟩, ⟨.polynomial 47, [40, 10, 36], ⟨148, true, (341089/1000000)⟩⟩, ⟨.polynomial 2, [65, 2, 64, 54, 27], ⟨24, true, (219287/1000000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (219287/1000000)⟩, ⟨148, true, (341089/1000000)⟩, ⟨146, true, (50119/125000)⟩, ⟨248, true, (175199/500000)⟩, ⟨15, true, (44551/125000)⟩, ⟨37, true, (178429/500000)⟩, ⟨13, true, (179657/500000)⟩, ⟨18, true, (264629/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 8, [6, 39, 60, 48, 32], ⟨139, true, (25687/200000)⟩⟩, ⟨.polynomial 9, [56, 64, 3, 69, 55, 7, 37], ⟨126, true, (146363/1000000)⟩⟩, ⟨.polynomial 48, [53, 11, 47, 7, 52, 63, 27], ⟨47, true, (132397/1000000)⟩⟩, ⟨.polynomial 49, [53, 55, 5, 60, 50, 6, 31], ⟨346, true, (36063/250000)⟩⟩, ⟨.polynomial 19, [71, 46, 65, 59, 12, 49, 37], ⟨257, true, (109793/1000000)⟩⟩, ⟨.polynomial 20, [69, 47, 66, 55, 10, 50, 38], ⟨357, true, (97051/500000)⟩⟩, ⟨.polynomial 50, [72, 19, 13, 60, 71, 8, 34], ⟨46, true, (36673/200000)⟩⟩, ⟨.polynomial 23, [71, 44, 11, 53, 13, 25, 32], ⟨79, true, (149469/1000000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (149469/1000000)⟩, ⟨46, true, (36673/200000)⟩, ⟨357, true, (97051/500000)⟩, ⟨257, true, (109793/1000000)⟩, ⟨346, true, (36063/250000)⟩, ⟨47, true, (132397/1000000)⟩, ⟨126, true, (146363/1000000)⟩, ⟨139, true, (25687/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [71, 1, 4], ⟨34, true, (420617/1000000)⟩⟩, ⟨.polynomial 26, [6, 18, 51], ⟨14, true, (79161/200000)⟩⟩, ⟨.polynomial 27, [71, 2, 28], ⟨59, true, (23099/62500)⟩⟩, ⟨.polynomial 29, [69, 9, 58], ⟨123, true, (332363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 34, 33, 75, 72, 11, 51], ⟨169, true, (102337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 55, 22, 10, 2, 56, 52], ⟨579, true, (63601/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 54, 23, 75, 5, 65, 64], ⟨347, true, (3521/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 55, 24, 76, 8, 29, 17], ⟨467, true, (35597/200000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (35597/200000)⟩, ⟨347, true, (3521/15625)⟩, ⟨579, true, (63601/500000)⟩, ⟨169, true, (102337/1000000)⟩, ⟨123, true, (332363/1000000)⟩, ⟨59, true, (23099/62500)⟩, ⟨14, true, (79161/200000)⟩, ⟨34, true, (420617/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 12, 70, 74, 82, 22, 6], ⟨16, true, (10859/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 13, 71, 75, 25, 22, 14], ⟨67, true, (164221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 65, 16, 76, 74, 69, 63], ⟨456, true, (66457/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [49, 66, 17, 77, 22, 68, 20], ⟨468, true, (32907/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [49, 60, 31, 15, 23, 64, 21], ⟨478, true, (19401/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 62, 67, 6, 9, 76, 74], ⟨127, true, (17009/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 63, 68, 7, 69, 24, 9], ⟨167, true, (130471/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 9, 69, 17, 29, 27, 83], ⟨17, true, (170813/1000000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (170813/1000000)⟩, ⟨167, true, (130471/1000000)⟩, ⟨127, true, (17009/100000)⟩, ⟨478, true, (19401/125000)⟩, ⟨468, true, (32907/200000)⟩, ⟨456, true, (66457/500000)⟩, ⟨67, true, (164221/1000000)⟩, ⟨16, true, (10859/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨17, true, (170813/1000000)⟩, ⟨167, true, (130471/1000000)⟩, ⟨127, true, (17009/100000)⟩, ⟨478, true, (19401/125000)⟩, ⟨468, true, (32907/200000)⟩, ⟨456, true, (66457/500000)⟩, ⟨67, true, (164221/1000000)⟩, ⟨16, true, (10859/62500)⟩, ⟨467, true, (35597/200000)⟩, ⟨579, true, (63601/500000)⟩, ⟨24, true, (219287/1000000)⟩, ⟨13, true, (179657/500000)⟩, ⟨367, true, (25063/250000)⟩, ⟨56, true, (57567/250000)⟩, ⟨356, true, (19549/125000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 24, 30, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [15, 30, 3, 34, 10, 57, 56], ⟨27, true, (16547/125000)⟩⟩, ⟨.polynomial 39, [12, 27], ⟨18, true, (265603/1000000)⟩⟩, ⟨.polynomial 40, [56, 9, 41], ⟨13, true, (5621/15625)⟩⟩, ⟨.polynomial 41, [57, 9, 15], ⟨37, true, (357473/1000000)⟩⟩, ⟨.polynomial 42, [56, 4, 36], ⟨15, true, (356813/1000000)⟩⟩, ⟨.polynomial 43, [51, 49, 9], ⟨248, true, (70107/200000)⟩⟩, ⟨.polynomial 46, [40, 14, 7], ⟨146, true, (25091/62500)⟩⟩, ⟨.polynomial 47, [41, 10, 37], ⟨148, true, (42651/125000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (42651/125000)⟩, ⟨146, true, (25091/62500)⟩, ⟨248, true, (70107/200000)⟩, ⟨15, true, (356813/1000000)⟩, ⟨37, true, (357473/1000000)⟩, ⟨13, true, (5621/15625)⟩, ⟨18, true, (265603/1000000)⟩, ⟨27, true, (16547/125000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 2, [65, 2, 64, 55, 28], ⟨24, true, (219303/1000000)⟩⟩, ⟨.polynomial 8, [6, 40, 60, 49, 33], ⟨139, true, (25699/200000)⟩⟩, ⟨.polynomial 9, [57, 64, 3, 69, 56, 7, 38], ⟨126, true, (146469/1000000)⟩⟩, ⟨.polynomial 48, [54, 11, 48, 7, 53, 63, 28], ⟨47, true, (2071/15625)⟩⟩, ⟨.polynomial 49, [54, 56, 5, 60, 51, 6, 32], ⟨346, true, (36081/250000)⟩⟩, ⟨.polynomial 19, [71, 47, 65, 60, 12, 50, 38], ⟨257, true, (21959/200000)⟩⟩, ⟨.polynomial 20, [69, 48, 66, 56, 10, 51, 39], ⟨357, true, (38841/200000)⟩⟩, ⟨.polynomial 50, [72, 19, 13, 61, 71, 8, 35], ⟨46, true, (183659/1000000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (183659/1000000)⟩, ⟨357, true, (38841/200000)⟩, ⟨257, true, (21959/200000)⟩, ⟨346, true, (36081/250000)⟩, ⟨47, true, (2071/15625)⟩, ⟨126, true, (146469/1000000)⟩, ⟨139, true, (25699/200000)⟩, ⟨24, true, (219303/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [71, 45, 11, 54, 13, 25, 33], ⟨79, true, (14961/100000)⟩⟩, ⟨.polynomial 24, [71, 1, 4], ⟨34, true, (420983/1000000)⟩⟩, ⟨.polynomial 26, [6, 18, 52], ⟨14, true, (396357/1000000)⟩⟩, ⟨.polynomial 27, [71, 2, 28], ⟨59, true, (92453/250000)⟩⟩, ⟨.polynomial 29, [69, 9, 59], ⟨123, true, (332469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 35, 34, 75, 72, 11, 52], ⟨169, true, (102353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 56, 22, 10, 2, 57, 53], ⟨579, true, (12723/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 55, 23, 75, 5, 66, 65], ⟨347, true, (56349/250000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (56349/250000)⟩, ⟨579, true, (12723/100000)⟩, ⟨169, true, (102353/1000000)⟩, ⟨123, true, (332469/1000000)⟩, ⟨59, true, (92453/250000)⟩, ⟨14, true, (396357/1000000)⟩, ⟨34, true, (420983/1000000)⟩, ⟨79, true, (14961/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 56, 24, 76, 8, 29, 17], ⟨467, true, (89049/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 12, 71, 74, 82, 22, 6], ⟨16, true, (173883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 13, 72, 75, 25, 22, 14], ⟨67, true, (32867/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [49, 66, 16, 76, 21, 68, 19], ⟨468, true, (164571/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [49, 60, 30, 14, 22, 64, 20], ⟨478, true, (3881/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 62, 67, 5, 8, 76, 74], ⟨127, true, (85051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 63, 68, 6, 69, 23, 8], ⟨167, true, (130533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 8, 69, 16, 28, 26, 82], ⟨17, true, (85473/500000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (85473/500000)⟩, ⟨167, true, (130533/1000000)⟩, ⟨127, true, (85051/500000)⟩, ⟨478, true, (3881/25000)⟩, ⟨468, true, (164571/1000000)⟩, ⟨67, true, (32867/200000)⟩, ⟨16, true, (173883/1000000)⟩, ⟨467, true, (89049/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨17, true, (85473/500000)⟩, ⟨167, true, (130533/1000000)⟩, ⟨127, true, (85051/500000)⟩, ⟨478, true, (3881/25000)⟩, ⟨468, true, (164571/1000000)⟩, ⟨67, true, (32867/200000)⟩, ⟨16, true, (173883/1000000)⟩, ⟨467, true, (89049/500000)⟩, ⟨579, true, (12723/100000)⟩, ⟨257, true, (21959/200000)⟩, ⟨24, true, (219303/1000000)⟩, ⟨13, true, (5621/15625)⟩, ⟨456, true, (66457/500000)⟩, ⟨367, true, (25063/250000)⟩, ⟨56, true, (57567/250000)⟩, ⟨356, true, (19549/125000)⟩, ⟨148, false, (368785838091/500000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 18, 23, 29, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [16, 31, 3, 35, 10, 58, 57], ⟨27, true, (66189/500000)⟩⟩, ⟨.polynomial 39, [12, 28], ⟨18, true, (265921/1000000)⟩⟩, ⟨.polynomial 40, [57, 8, 42], ⟨13, true, (359883/1000000)⟩⟩, ⟨.polynomial 41, [58, 8, 16], ⟨37, true, (357587/1000000)⟩⟩, ⟨.polynomial 42, [57, 4, 37], ⟨15, true, (178473/500000)⟩⟩, ⟨.polynomial 43, [52, 50, 9], ⟨248, true, (350571/1000000)⟩⟩, ⟨.polynomial 46, [41, 13, 7], ⟨146, true, (401631/1000000)⟩⟩, ⟨.polynomial 47, [42, 10, 38], ⟨148, true, (8531/25000)⟩⟩]
def state29 : List Endpoint := [⟨148, true, (8531/25000)⟩, ⟨146, true, (401631/1000000)⟩, ⟨248, true, (350571/1000000)⟩, ⟨15, true, (178473/500000)⟩, ⟨37, true, (357587/1000000)⟩, ⟨13, true, (359883/1000000)⟩, ⟨18, true, (265921/1000000)⟩, ⟨27, true, (66189/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [5, 40, 60, 49, 33], ⟨139, true, (25703/200000)⟩⟩, ⟨.polynomial 9, [57, 64, 2, 68, 56, 6, 38], ⟨126, true, (18313/125000)⟩⟩, ⟨.polynomial 48, [54, 10, 48, 6, 53, 63, 28], ⟨47, true, (132579/1000000)⟩⟩, ⟨.polynomial 49, [54, 56, 4, 60, 51, 5, 32], ⟨346, true, (36087/250000)⟩⟩, ⟨.polynomial 20, [68, 47, 65, 55, 8, 50, 38], ⟨357, true, (12139/62500)⟩⟩, ⟨.polynomial 50, [71, 17, 11, 60, 70, 6, 34], ⟨46, true, (91879/500000)⟩⟩, ⟨.polynomial 23, [70, 44, 9, 53, 11, 22, 32], ⟨79, true, (18707/125000)⟩⟩, ⟨.polynomial 24, [70, 1, 3], ⟨34, true, (210553/500000)⟩⟩]
def state30 : List Endpoint := [⟨34, true, (210553/500000)⟩, ⟨79, true, (18707/125000)⟩, ⟨46, true, (91879/500000)⟩, ⟨357, true, (12139/62500)⟩, ⟨346, true, (36087/250000)⟩, ⟨47, true, (132579/1000000)⟩, ⟨126, true, (18313/125000)⟩, ⟨139, true, (25703/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [5, 16, 51], ⟨14, true, (15861/40000)⟩⟩, ⟨.polynomial 27, [70, 2, 25], ⟨59, true, (184943/500000)⟩⟩, ⟨.polynomial 29, [68, 8, 58], ⟨123, true, (41563/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 34, 33, 74, 71, 10, 51], ⟨169, true, (51179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 55, 20, 9, 2, 56, 52], ⟨579, true, (127239/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 54, 21, 74, 5, 65, 64], ⟨347, true, (112707/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 55, 22, 75, 8, 34, 15], ⟨467, true, (178137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 11, 70, 73, 81, 20, 6], ⟨16, true, (173927/1000000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (173927/1000000)⟩, ⟨467, true, (178137/1000000)⟩, ⟨347, true, (112707/500000)⟩, ⟨579, true, (127239/1000000)⟩, ⟨169, true, (51179/500000)⟩, ⟨123, true, (41563/125000)⟩, ⟨59, true, (184943/500000)⟩, ⟨14, true, (15861/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 12, 71, 74, 23, 20, 13], ⟨67, true, (82179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 65, 15, 75, 19, 67, 17], ⟨468, true, (164581/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 59, 28, 35, 20, 63, 18], ⟨478, true, (155249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [46, 61, 66, 5, 8, 75, 73], ⟨127, true, (85053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 62, 67, 6, 68, 21, 8], ⟨167, true, (26111/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 8, 68, 16, 26, 24, 81], ⟨17, true, (170989/1000000)⟩⟩, ⟨.polynomial 39, [27, 57], ⟨18, true, (266023/1000000)⟩⟩, ⟨.polynomial 40, [86, 7, 71], ⟨13, true, (359927/1000000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (359927/1000000)⟩, ⟨18, true, (266023/1000000)⟩, ⟨17, true, (170989/1000000)⟩, ⟨167, true, (26111/200000)⟩, ⟨127, true, (85053/500000)⟩, ⟨478, true, (155249/1000000)⟩, ⟨468, true, (164581/1000000)⟩, ⟨67, true, (82179/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨13, true, (359927/1000000)⟩, ⟨18, true, (266023/1000000)⟩, ⟨17, true, (170989/1000000)⟩, ⟨167, true, (26111/200000)⟩, ⟨127, true, (85053/500000)⟩, ⟨478, true, (155249/1000000)⟩, ⟨468, true, (164581/1000000)⟩, ⟨67, true, (82179/500000)⟩, ⟨467, true, (178137/1000000)⟩, ⟨579, true, (127239/1000000)⟩, ⟨27, true, (66189/500000)⟩, ⟨257, true, (21959/200000)⟩, ⟨456, true, (66457/500000)⟩, ⟨367, true, (25063/250000)⟩, ⟨56, true, (57567/250000)⟩, ⟨356, true, (19549/125000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨349, false, (51278080187/62500000000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨35, false, (109227/125000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 31, 41, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [52, 7, 13], ⟨37, true, (35761/100000)⟩⟩, ⟨.polynomial 42, [51, 3, 32], ⟨15, true, (356989/1000000)⟩⟩, ⟨.polynomial 43, [46, 45, 8], ⟨248, true, (350581/1000000)⟩⟩, ⟨.polynomial 46, [36, 11, 6], ⟨146, true, (100423/250000)⟩⟩, ⟨.polynomial 47, [37, 9, 33], ⟨148, true, (341249/1000000)⟩⟩, ⟨.polynomial 8, [5, 35, 54, 44, 29], ⟨139, true, (128521/1000000)⟩⟩, ⟨.polynomial 9, [51, 58, 2, 62, 50, 6, 33], ⟨126, true, (36629/250000)⟩⟩, ⟨.polynomial 48, [49, 9, 43, 6, 48, 57, 24], ⟨47, true, (132589/1000000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (132589/1000000)⟩, ⟨126, true, (36629/250000)⟩, ⟨139, true, (128521/1000000)⟩, ⟨148, true, (341249/1000000)⟩, ⟨146, true, (100423/250000)⟩, ⟨248, true, (350581/1000000)⟩, ⟨15, true, (356989/1000000)⟩, ⟨37, true, (35761/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [49, 51, 4, 54, 46, 5, 28], ⟨346, true, (36089/250000)⟩⟩, ⟨.polynomial 20, [62, 42, 59, 50, 8, 45, 34], ⟨357, true, (48557/250000)⟩⟩, ⟨.polynomial 50, [65, 16, 11, 54, 64, 6, 30], ⟨46, true, (183791/1000000)⟩⟩, ⟨.polynomial 23, [64, 39, 9, 48, 11, 20, 28], ⟨79, true, (149671/1000000)⟩⟩, ⟨.polynomial 24, [64, 1, 3], ⟨34, true, (421147/1000000)⟩⟩, ⟨.polynomial 26, [5, 15, 46], ⟨14, true, (198289/500000)⟩⟩, ⟨.polynomial 27, [64, 2, 23], ⟨59, true, (36991/100000)⟩⟩, ⟨.polynomial 28, [62, 59, 6], ⟨234, true, (82589/250000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (82589/250000)⟩, ⟨59, true, (36991/100000)⟩, ⟨14, true, (198289/500000)⟩, ⟨34, true, (421147/1000000)⟩, ⟨79, true, (149671/1000000)⟩, ⟨46, true, (183791/1000000)⟩, ⟨357, true, (48557/250000)⟩, ⟨346, true, (36089/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [63, 9, 54], ⟨123, true, (83129/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 32, 31, 69, 66, 11, 47], ⟨169, true, (2559/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [43, 51, 20, 10, 3, 52, 48], ⟨579, true, (63621/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 50, 21, 69, 6, 61, 60], ⟨347, true, (225419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 51, 22, 70, 9, 32, 16], ⟨467, true, (3563/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 12, 65, 68, 76, 21, 7], ⟨16, true, (8697/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 13, 66, 69, 32, 21, 14], ⟨67, true, (82181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [45, 61, 16, 70, 20, 63, 18], ⟨468, true, (164583/1000000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (164583/1000000)⟩, ⟨67, true, (82181/500000)⟩, ⟨16, true, (8697/50000)⟩, ⟨467, true, (3563/20000)⟩, ⟨347, true, (225419/1000000)⟩, ⟨579, true, (63621/500000)⟩, ⟨169, true, (2559/25000)⟩, ⟨123, true, (83129/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [45, 55, 28, 35, 21, 59, 19], ⟨478, true, (155251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 57, 62, 5, 63, 21, 7], ⟨167, true, (65281/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 7, 63, 16, 26, 24, 75], ⟨17, true, (171003/1000000)⟩⟩, ⟨.polynomial 40, [79, 5, 65], ⟨13, true, (17997/50000)⟩⟩, ⟨.polynomial 41, [80, 5, 41], ⟨37, true, (178807/500000)⟩⟩, ⟨.polynomial 42, [79, 2, 60], ⟨15, true, (357003/1000000)⟩⟩, ⟨.polynomial 43, [74, 73, 6], ⟨248, true, (350583/1000000)⟩⟩, ⟨.polynomial 46, [64, 10, 5], ⟨146, true, (25107/62500)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (25107/62500)⟩, ⟨248, true, (350583/1000000)⟩, ⟨15, true, (357003/1000000)⟩, ⟨37, true, (178807/500000)⟩, ⟨13, true, (17997/50000)⟩, ⟨17, true, (171003/1000000)⟩, ⟨167, true, (65281/500000)⟩, ⟨478, true, (155251/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨146, true, (25107/62500)⟩, ⟨248, true, (350583/1000000)⟩, ⟨15, true, (357003/1000000)⟩, ⟨37, true, (178807/500000)⟩, ⟨13, true, (17997/50000)⟩, ⟨17, true, (171003/1000000)⟩, ⟨478, true, (155251/1000000)⟩, ⟨579, true, (63621/500000)⟩, ⟨123, true, (83129/250000)⟩, ⟨234, true, (82589/250000)⟩, ⟨357, true, (48557/250000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨14, false, (37603/50000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 13, 15, 16, 22, 48, 49, 51, 52, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [24, 6, 20], ⟨148, true, (341251/1000000)⟩⟩, ⟨.polynomial 9, [35, 42, 1, 45, 34, 5, 19], ⟨126, true, (3663/25000)⟩⟩, ⟨.polynomial 48, [33, 7, 28, 5, 32, 41, 14], ⟨47, true, (132591/1000000)⟩⟩, ⟨.polynomial 49, [33, 35, 3, 38, 31, 4, 17], ⟨346, true, (72179/500000)⟩⟩, ⟨.polynomial 23, [46, 23, 6, 31, 8, 11, 16], ⟨79, true, (37419/250000)⟩⟩, ⟨.polynomial 52, [14, 24, 39, 32, 13, 28, 18], ⟨279, true, (63607/500000)⟩⟩, ⟨.polynomial 26, [3, 11, 30], ⟨14, true, (198297/500000)⟩⟩, ⟨.polynomial 27, [46, 2, 14], ⟨59, true, (184959/500000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (184959/500000)⟩, ⟨14, true, (198297/500000)⟩, ⟨279, true, (63607/500000)⟩, ⟨79, true, (37419/250000)⟩, ⟨346, true, (72179/500000)⟩, ⟨47, true, (132591/1000000)⟩, ⟨126, true, (3663/25000)⟩, ⟨148, true, (341251/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [25, 32, 13, 5, 0, 33, 29], ⟨579, true, (127243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [25, 5, 42, 45, 52, 13, 2], ⟨16, true, (34789/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [25, 38, 8, 46, 11, 39, 9], ⟨468, true, (20573/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [22, 2, 38, 21, 15, 13, 49], ⟨17, true, (2672/15625)⟩⟩, ⟨.polynomial 40, [53, 2, 40], ⟨13, true, (71989/200000)⟩⟩, ⟨.polynomial 42, [52, 1, 35], ⟨15, true, (22313/62500)⟩⟩, ⟨.polynomial 43, [47, 46, 3], ⟨248, true, (43823/125000)⟩⟩, ⟨.polynomial 23, [57, 34, 1, 42, 2, 6, 27], ⟨79, true, (149677/1000000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (149677/1000000)⟩, ⟨248, true, (43823/125000)⟩, ⟨15, true, (22313/62500)⟩, ⟨13, true, (71989/200000)⟩, ⟨17, true, (2672/15625)⟩, ⟨468, true, (20573/125000)⟩, ⟨16, true, (34789/200000)⟩, ⟨579, true, (127243/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨79, true, (149677/1000000)⟩, ⟨248, true, (43823/125000)⟩, ⟨13, true, (71989/200000)⟩, ⟨579, true, (127243/1000000)⟩, ⟨279, true, (63607/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 3, 7, 10, 37, 40, 44, 45, 49, 52, 53, 55, 56] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 27, [12, 0, 3], ⟨59, true, (1156/3125)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (1156/3125)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-71989/200000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-1156/3125),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-43823/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-63607/500000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (71989/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((71989/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (1156/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((1156/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (43823/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((43823/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (63607/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((63607/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123991/1000000),(92807/200000)), ((123667/1000000),(460917/1000000)), ((283341/500000),(109211/125000)), ((537493/1000000),(109211/125000)), ((109189/200000),(109211/125000)), ((537493/1000000),(876009/1000000)), ((354473/1000000),(643863/1000000)), ((123991/1000000),(377227/1000000)), ((250881/1000000),(550549/1000000)), ((19279/40000),(24451/31250)), ((741257/1000000),1), ((34359/250000),(473651/1000000)), ((123667/1000000),(45143/100000)), ((709381/1000000),1)]

def box0 : Box := [((12397/100000),(464107/1000000)), ((15457/125000),(230561/500000)), ((283309/500000),(436903/500000)), ((53691/100000),(109227/125000)), ((136481/250000),(109227/125000)), ((535893/1000000),(87603/100000)), ((354409/1000000),(643999/1000000)), ((12397/100000),(384771/1000000)), ((15667/62500),(275351/500000)), ((240849/500000),(782481/1000000)), ((740887/1000000),1), ((68429/500000),(118441/250000)), ((15457/125000),(112887/250000)), ((141473/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(68429/500000)⟩, ⟨1,0,false,(464107/1000000)⟩, ⟨1,5,true,(535893/1000000)⟩, ⟨2,4,true,(136481/250000)⟩, ⟨2,12,false,(112887/250000)⟩, ⟨3,3,true,(53691/100000)⟩, ⟨3,11,false,(118441/250000)⟩, ⟨4,2,false,(436903/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmpmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12397/100000),(464107/1000000)), ((15457/125000),(230561/500000)), ((283309/500000),(436903/500000)), ((53691/100000),(109227/125000)), ((136481/250000),(436903/500000)), ((53691/100000),(87603/100000)), ((354409/1000000),(643999/1000000)), ((12397/100000),(377327/1000000)), ((25087/100000),(275343/500000)), ((96381/200000),(782481/1000000)), ((185231/250000),1), ((68429/500000),(118441/250000)), ((15457/125000),(112887/250000)), ((707999/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(185231/250000)⟩, ⟨5,13,true,(707999/1000000)⟩, ⟨6,8,true,(25087/100000)⟩, ⟨7,8,false,(275343/500000)⟩, ⟨7,9,true,(96381/200000)⟩, ⟨8,7,false,(377327/1000000)⟩, ⟨9,5,true,(53691/100000)⟩, ⟨10,4,false,(436903/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12397/100000),(464107/1000000)), ((15457/125000),(230561/500000)), ((283309/500000),(218427/250000)), ((537471/1000000),(436903/500000)), ((136481/250000),(436903/500000)), ((53691/100000),(87603/100000)), ((354409/1000000),(643999/1000000)), ((12397/100000),(377327/1000000)), ((25087/100000),(275343/500000)), ((96381/200000),(782481/1000000)), ((185301/250000),1), ((137419/1000000),(236877/500000)), ((15457/125000),(225769/500000)), ((354437/500000),1)]
def cutGroup2 : List Cut := [⟨11,3,false,(436903/500000)⟩, ⟨0,11,true,(137419/1000000)⟩, ⟨2,12,false,(225769/500000)⟩, ⟨3,3,true,(537471/1000000)⟩, ⟨3,11,false,(236877/500000)⟩, ⟨4,2,false,(218427/250000)⟩, ⟨4,10,true,(185301/250000)⟩, ⟨5,13,true,(354437/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123991/1000000),(464107/1000000)), ((15457/125000),(460967/1000000)), ((283309/500000),(218427/250000)), ((537471/1000000),(436903/500000)), ((136481/250000),(218427/250000)), ((537471/1000000),(876009/1000000)), ((177219/500000),(128777/200000)), ((123991/1000000),(377327/1000000)), ((25087/100000),(275343/500000)), ((96381/200000),(782481/1000000)), ((185301/250000),1), ((137419/1000000),(236877/500000)), ((15457/125000),(225769/500000)), ((354437/500000),1)]
def cutGroup3 : List Cut := [⟨12,7,true,(123991/1000000)⟩, ⟨13,6,false,(128777/200000)⟩, ⟨14,1,false,(460967/1000000)⟩, ⟨14,6,true,(177219/500000)⟩, ⟨9,5,true,(537471/1000000)⟩, ⟨10,4,false,(218427/250000)⟩, ⟨15,0,true,(123991/1000000)⟩, ⟨16,5,false,(876009/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123991/1000000),(92807/200000)), ((123667/1000000),(460967/1000000)), ((566647/1000000),(218427/250000)), ((537471/1000000),(218427/250000)), ((109189/200000),(218427/250000)), ((537471/1000000),(876009/1000000)), ((177219/500000),(128777/200000)), ((123991/1000000),(377327/1000000)), ((25087/100000),(275343/500000)), ((96381/200000),(782481/1000000)), ((185301/250000),1), ((34359/250000),(236877/500000)), ((123667/1000000),(45143/100000)), ((354437/500000),1)]
def cutGroup4 : List Cut := [⟨17,12,true,(123667/1000000)⟩, ⟨18,1,true,(123667/1000000)⟩, ⟨19,2,true,(566647/1000000)⟩, ⟨11,3,false,(218427/250000)⟩, ⟨0,11,true,(34359/250000)⟩, ⟨1,0,false,(92807/200000)⟩, ⟨2,4,true,(109189/200000)⟩, ⟨2,12,false,(45143/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123991/1000000),(92807/200000)), ((123667/1000000),(460967/1000000)), ((566647/1000000),(109211/125000)), ((537493/1000000),(218427/250000)), ((109189/200000),(218427/250000)), ((537471/1000000),(876009/1000000)), ((177219/500000),(643863/1000000)), ((123991/1000000),(377327/1000000)), ((250881/1000000),(275343/500000)), ((96381/200000),(24451/31250)), ((741257/1000000),1), ((34359/250000),(473651/1000000)), ((123667/1000000),(45143/100000)), ((709381/1000000),1)]
def cutGroup5 : List Cut := [⟨3,3,true,(537493/1000000)⟩, ⟨3,11,false,(473651/1000000)⟩, ⟨4,2,false,(109211/125000)⟩, ⟨4,10,true,(741257/1000000)⟩, ⟨5,13,true,(709381/1000000)⟩, ⟨13,6,false,(643863/1000000)⟩, ⟨6,8,true,(250881/1000000)⟩, ⟨20,9,false,(24451/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123991/1000000),(92807/200000)), ((123667/1000000),(460917/1000000)), ((283341/500000),(109211/125000)), ((537493/1000000),(218427/250000)), ((109189/200000),(109211/125000)), ((537493/1000000),(876009/1000000)), ((354473/1000000),(643863/1000000)), ((123991/1000000),(377227/1000000)), ((250881/1000000),(550549/1000000)), ((19279/40000),(24451/31250)), ((741257/1000000),1), ((34359/250000),(473651/1000000)), ((123667/1000000),(45143/100000)), ((709381/1000000),1)]
def cutGroup6 : List Cut := [⟨7,8,false,(550549/1000000)⟩, ⟨7,9,true,(19279/40000)⟩, ⟨8,7,false,(377227/1000000)⟩, ⟨14,1,false,(460917/1000000)⟩, ⟨14,6,true,(354473/1000000)⟩, ⟨9,5,true,(537493/1000000)⟩, ⟨10,4,false,(109211/125000)⟩, ⟨19,2,true,(283341/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨11,3,false,(109211/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_bounds p hbox hs hstate39


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-25316767983/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9318662199/100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2001017849/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-49408916859/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-38157044751/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-23165646267/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-80133/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-37283199069/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2478705523/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-481529957/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2309712809/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (101504000027/125000000000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨278, false, (83523399819/125000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨124, false, (875721968893/1000000000000)⟩, ⟨237, false, (18338763471/31250000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨37, false, (643535121467/1000000000000)⟩, ⟨13, false, (41064318899/62500000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨28, false, (29279198617/62500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (311574534997/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (217519817619/1000000000000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (9318662199/100000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (343854057233/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22257011217/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨34, true, (89578785091/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (101504000027/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101504000027/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (736852542503/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((736852542503/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (750021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (109211/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((109211/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20509372233/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20509372233/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (437346865539/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((437346865539/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (83523399819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((83523399819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (413125296607/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((413125296607/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (822508110939/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((822508110939/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875721968893/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875721968893/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (18338763471/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((18338763471/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (657025146189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((657025146189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (81910543431/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((81910543431/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (657025146189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((657025146189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41064318899/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41064318899/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376009/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376009/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (7381818497/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((7381818497/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (643535121467/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((643535121467/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41064318899/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41064318899/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (109211/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((109211/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (102742988783/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((102742988783/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (29279198617/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((29279198617/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (311574534997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-311574534997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (25051627669/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25051627669/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (548516201367/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-548516201367/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (217519817619/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-217519817619/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (537493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-537493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (15789/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-15789/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (537493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-537493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (22306241319/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-22306241319/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (9318662199/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9318662199/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (343854057233/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-343854057233/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (22257011217/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-22257011217/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (111411861241/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-111411861241/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (89578785091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-89578785091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (88012835749/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-88012835749/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 55, 37], ⟨39, true, (139593/500000)⟩⟩, ⟨.polynomial 1, [43, 37, 29], ⟨349, true, (403519/1000000)⟩⟩, ⟨.polynomial 2, [69, 58, 67, 61, 18], ⟨56, true, (88673/500000)⟩⟩, ⟨.polynomial 3, [75, 52, 72, 54, 10], ⟨24, true, (106449/500000)⟩⟩, ⟨.polynomial 4, [71, 45, 67, 48, 24], ⟨358, true, (6619/62500)⟩⟩, ⟨.polynomial 5, [73, 44, 70, 48, 23], ⟨346, true, (63399/500000)⟩⟩, ⟨.polynomial 6, [72, 47, 69, 49, 26], ⟨138, true, (107007/500000)⟩⟩, ⟨.polynomial 7, [70, 5, 6, 48, 27], ⟨389, true, (168559/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (168559/1000000)⟩, ⟨138, true, (107007/500000)⟩, ⟨346, true, (63399/500000)⟩, ⟨358, true, (6619/62500)⟩, ⟨24, true, (106449/500000)⟩, ⟨56, true, (88673/500000)⟩, ⟨349, true, (403519/1000000)⟩, ⟨39, true, (139593/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 47, 73, 48, 26], ⟨356, true, (15649/100000)⟩⟩, ⟨.polynomial 9, [75, 34, 66, 49, 23], ⟨139, true, (117131/1000000)⟩⟩, ⟨.polynomial 10, [61, 75, 41, 84, 60, 76, 30], ⟨126, true, (123951/1000000)⟩⟩, ⟨.polynomial 11, [33, 78, 47, 72, 1, 71, 24], ⟨137, true, (134921/1000000)⟩⟩, ⟨.polynomial 12, [42, 71, 35, 74, 41, 72, 26], ⟨478, true, (22673/200000)⟩⟩, ⟨.polynomial 13, [79, 63, 52, 9, 78, 64, 25], ⟨16, true, (73047/500000)⟩⟩, ⟨.polynomial 14, [53, 63, 52, 65, 7, 64, 26], ⟨168, true, (36563/250000)⟩⟩, ⟨.polynomial 15, [59, 86, 77, 69, 82, 65, 35], ⟨256, true, (97467/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (97467/1000000)⟩, ⟨168, true, (36563/250000)⟩, ⟨16, true, (73047/500000)⟩, ⟨478, true, (22673/200000)⟩, ⟨137, true, (134921/1000000)⟩, ⟨126, true, (123951/1000000)⟩, ⟨139, true, (117131/1000000)⟩, ⟨356, true, (15649/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 55, 66, 82, 87, 59, 27], ⟨46, true, (145707/1000000)⟩⟩, ⟨.polynomial 17, [79, 5, 51, 83, 77, 60, 20], ⟨47, true, (14301/125000)⟩⟩, ⟨.polynomial 18, [68, 11, 64, 61, 67, 57, 29], ⟨468, true, (29173/200000)⟩⟩, ⟨.polynomial 19, [3, 12, 65, 59, 67, 58, 30], ⟨568, true, (1861/12500)⟩⟩, ⟨.polynomial 20, [93, 50, 80, 71, 90, 55, 35], ⟨257, true, (103729/1000000)⟩⟩, ⟨.polynomial 21, [88, 51, 81, 64, 85, 56, 36], ⟨357, true, (181831/1000000)⟩⟩, ⟨.polynomial 22, [1, 51, 67, 57, 70, 52, 31], ⟨578, true, (102583/1000000)⟩⟩, ⟨.polynomial 23, [19, 50, 74, 83, 95, 57, 38], ⟨257, true, (104299/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (104299/1000000)⟩, ⟨578, true, (102583/1000000)⟩, ⟨357, true, (181831/1000000)⟩, ⟨257, true, (103729/1000000)⟩, ⟨568, true, (1861/12500)⟩, ⟨468, true, (29173/200000)⟩, ⟨47, true, (14301/125000)⟩, ⟨46, true, (145707/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 46, 85, 60, 90, 48, 27], ⟨79, true, (29673/250000)⟩⟩, ⟨.polynomial 25, [90, 8, 19], ⟨34, true, (73101/200000)⟩⟩, ⟨.polynomial 26, [91, 12, 65], ⟨13, true, (166047/500000)⟩⟩, ⟨.polynomial 27, [9, 85, 57], ⟨14, true, (37551/125000)⟩⟩, ⟨.polynomial 28, [88, 3, 52], ⟨59, true, (76173/250000)⟩⟩, ⟨.polynomial 29, [83, 79, 23], ⟨234, true, (156399/500000)⟩⟩, ⟨.polynomial 30, [84, 19, 69], ⟨123, true, (309951/1000000)⟩⟩, ⟨.polynomial 31, [81, 77, 12], ⟨248, true, (66373/200000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (66373/200000)⟩, ⟨123, true, (309951/1000000)⟩, ⟨234, true, (156399/500000)⟩, ⟨59, true, (76173/250000)⟩, ⟨14, true, (37551/125000)⟩, ⟨13, true, (166047/500000)⟩, ⟨34, true, (73101/200000)⟩, ⟨79, true, (29673/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 78, 12], ⟨258, true, (339347/1000000)⟩⟩, ⟨.polynomial 33, [22, 79, 18], ⟨128, true, (363203/1000000)⟩⟩, ⟨.polynomial 34, [12, 70, 58], ⟨359, true, (367831/1000000)⟩⟩, ⟨.polynomial 35, [65, 22, 58], ⟨148, true, (59873/200000)⟩⟩, ⟨.polynomial 36, [105, 42], ⟨27, true, (96767/1000000)⟩⟩, ⟨.polynomial 37, [10, 54], ⟨17, true, (7699/62500)⟩⟩, ⟨.polynomial 38, [7, 48], ⟨127, true, (33037/250000)⟩⟩, ⟨.polynomial 39, [9], ⟨123, true, (156399/500000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (156399/500000)⟩, ⟨127, true, (33037/250000)⟩, ⟨17, true, (7699/62500)⟩, ⟨27, true, (96767/1000000)⟩, ⟨148, true, (59873/200000)⟩, ⟨359, true, (367831/1000000)⟩, ⟨128, true, (363203/1000000)⟩, ⟨258, true, (339347/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 86, 96, 111, 12, 91, 4], ⟨146, true, (69369/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 32, 38, 106, 98, 31, 66], ⟨169, true, (48949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [60, 81, 28, 107, 16, 85], ⟨346, true, (25563/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [61, 82, 29, 108, 105, 87, 78], ⟨456, true, (26593/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 83, 30, 109, 103, 39, 70], ⟨568, true, (21087/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [61, 83, 101, 110, 106, 85, 71], ⟨156, true, (338467/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 76, 8, 28, 17, 78, 71], ⟨579, true, (119179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 74, 9, 107, 118, 31, 36], ⟨267, true, (49109/500000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (49109/500000)⟩, ⟨579, true, (119179/1000000)⟩, ⟨156, true, (338467/1000000)⟩, ⟨568, true, (21087/125000)⟩, ⟨456, true, (26593/200000)⟩, ⟨346, true, (25563/200000)⟩, ⟨169, true, (48949/500000)⟩, ⟨146, true, (69369/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨267, true, (49109/500000)⟩, ⟨579, true, (119179/1000000)⟩, ⟨156, true, (338467/1000000)⟩, ⟨568, true, (21087/125000)⟩, ⟨456, true, (26593/200000)⟩, ⟨346, true, (25563/200000)⟩, ⟨169, true, (48949/500000)⟩, ⟨146, true, (69369/200000)⟩, ⟨123, true, (156399/500000)⟩, ⟨127, true, (33037/250000)⟩, ⟨17, true, (7699/62500)⟩, ⟨27, true, (96767/1000000)⟩, ⟨148, true, (59873/200000)⟩, ⟨359, true, (367831/1000000)⟩, ⟨128, true, (363203/1000000)⟩, ⟨258, true, (339347/1000000)⟩, ⟨248, true, (66373/200000)⟩, ⟨14, true, (37551/125000)⟩, ⟨13, true, (166047/500000)⟩, ⟨34, true, (73101/200000)⟩, ⟨79, true, (29673/250000)⟩, ⟨257, true, (104299/1000000)⟩, ⟨578, true, (102583/1000000)⟩, ⟨357, true, (181831/1000000)⟩, ⟨47, true, (14301/125000)⟩, ⟨46, true, (145707/1000000)⟩, ⟨256, true, (97467/1000000)⟩, ⟨137, true, (134921/1000000)⟩, ⟨126, true, (123951/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨389, true, (168559/1000000)⟩, ⟨358, true, (6619/62500)⟩, ⟨24, true, (106449/500000)⟩, ⟨158, false, (101504000027/125000000000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨124, false, (875721968893/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (22257011217/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 36, 37, 39, 40, 43, 44, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 68, 70, 71, 73, 75, 76, 78, 80, 81, 83, 84, 86, 87, 88, 89, 91, 92, 94, 95, 98, 99, 100, 101, 102, 104, 105, 108, 109, 110, 111, 112, 113, 115, 117, 120, 121, 122] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [45, 53, 10, 75, 82, 15, 14], ⟨278, true, (37779/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 54, 11, 76, 20, 66, 65], ⟨347, true, (218369/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 55, 12, 77, 27, 6, 9], ⟨467, true, (82521/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,8, false⟩, [47, 4, 23, 78, 81, 34, 33], ⟨378, true, (14617/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 9, 72, 76, 88, 85, 81], ⟨56, true, (230391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 10, 73, 77, 88, 23, 22], ⟨16, true, (9773/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 11, 74, 78, 17, 85, 30], ⟨67, true, (125133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [49, 68, 35, 79, 77, 72, 65], ⟨456, true, (66493/500000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (66493/500000)⟩, ⟨67, true, (125133/1000000)⟩, ⟨16, true, (9773/62500)⟩, ⟨56, true, (230391/1000000)⟩, ⟨378, true, (14617/100000)⟩, ⟨467, true, (82521/500000)⟩, ⟨347, true, (218369/1000000)⟩, ⟨278, true, (37779/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 69, 36, 80, 24, 71, 20], ⟨468, true, (156021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [51, 70, 37, 81, 8, 5, 60], ⟨678, true, (66323/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [50, 63, 19, 31, 26, 67, 22], ⟨478, true, (2284/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 66, 38, 9, 24, 67, 63], ⟨579, true, (6111/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [49, 66, 71, 10, 20, 81, 79], ⟨127, true, (33661/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 1, 72, 36, 31, 89, 87], ⟨17, true, (6201/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [49, 2, 73, 37, 75, 16, 20], ⟨167, true, (7789/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [49, 66, 4, 70, 47, 98, 97], ⟨27, true, (16451/125000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (16451/125000)⟩, ⟨167, true, (7789/62500)⟩, ⟨17, true, (6201/40000)⟩, ⟨127, true, (33661/200000)⟩, ⟨579, true, (6111/50000)⟩, ⟨478, true, (2284/15625)⟩, ⟨678, true, (66323/500000)⟩, ⟨468, true, (156021/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (16451/125000)⟩, ⟨167, true, (7789/62500)⟩, ⟨17, true, (6201/40000)⟩, ⟨127, true, (33661/200000)⟩, ⟨579, true, (6111/50000)⟩, ⟨478, true, (2284/15625)⟩, ⟨678, true, (66323/500000)⟩, ⟨468, true, (156021/1000000)⟩, ⟨456, true, (66493/500000)⟩, ⟨67, true, (125133/1000000)⟩, ⟨16, true, (9773/62500)⟩, ⟨56, true, (230391/1000000)⟩, ⟨467, true, (82521/500000)⟩, ⟨267, true, (49109/500000)⟩, ⟨568, true, (21087/125000)⟩, ⟨13, true, (166047/500000)⟩, ⟨578, true, (102583/1000000)⟩, ⟨256, true, (97467/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨158, false, (101504000027/125000000000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨124, false, (875721968893/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 19, 34, 38, 42, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 96, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [19, 37, 16, 39, 18, 47, 46], ⟨367, true, (100271/1000000)⟩⟩, ⟨.polynomial 40, [16, 34], ⟨18, true, (61817/250000)⟩⟩, ⟨.polynomial 41, [65, 12, 49], ⟨13, true, (10699/31250)⟩⟩, ⟨.polynomial 42, [66, 12, 2], ⟨37, true, (79601/250000)⟩⟩, ⟨.polynomial 43, [65, 6, 43], ⟨15, true, (13641/40000)⟩⟩, ⟨.polynomial 44, [59, 57, 12], ⟨248, true, (342021/1000000)⟩⟩, ⟨.polynomial 45, [23, 58, 20], ⟨258, true, (359163/1000000)⟩⟩, ⟨.polynomial 46, [20, 59, 13], ⟨278, true, (40483/125000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (40483/125000)⟩, ⟨258, true, (359163/1000000)⟩, ⟨248, true, (342021/1000000)⟩, ⟨15, true, (13641/40000)⟩, ⟨37, true, (79601/250000)⟩, ⟨13, true, (10699/31250)⟩, ⟨18, true, (61817/250000)⟩, ⟨367, true, (100271/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [49, 20, 9], ⟨146, true, (191333/500000)⟩⟩, ⟨.polynomial 48, [50, 14, 46], ⟨148, true, (20761/62500)⟩⟩, ⟨.polynomial 3, [76, 4, 75, 65, 35], ⟨24, true, (219991/1000000)⟩⟩, ⟨.polynomial 9, [8, 49, 71, 59, 42], ⟨139, true, (126101/1000000)⟩⟩, ⟨.polynomial 10, [67, 75, 3, 80, 66, 9, 47], ⟨126, true, (2857/20000)⟩⟩, ⟨.polynomial 11, [49, 77, 58, 8, 1, 74, 43], ⟨137, true, (14497/100000)⟩⟩, ⟨.polynomial 49, [65, 16, 58, 10, 64, 75, 36], ⟨47, true, (62637/500000)⟩⟩, ⟨.polynomial 50, [65, 67, 6, 72, 62, 9, 40], ⟨346, true, (71033/500000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (71033/500000)⟩, ⟨47, true, (62637/500000)⟩, ⟨137, true, (14497/100000)⟩, ⟨126, true, (2857/20000)⟩, ⟨139, true, (126101/1000000)⟩, ⟨24, true, (219991/1000000)⟩, ⟨148, true, (20761/62500)⟩, ⟨146, true, (191333/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [83, 57, 77, 71, 16, 60, 48], ⟨257, true, (110159/1000000)⟩⟩, ⟨.polynomial 21, [81, 58, 78, 67, 13, 61, 49], ⟨357, true, (94197/500000)⟩⟩, ⟨.polynomial 22, [1, 8, 10, 62, 11, 59, 45], ⟨578, true, (126251/1000000)⟩⟩, ⟨.polynomial 51, [85, 26, 17, 73, 84, 10, 44], ⟨46, true, (174607/1000000)⟩⟩, ⟨.polynomial 25, [83, 0, 4], ⟨34, true, (409673/1000000)⟩⟩, ⟨.polynomial 27, [6, 23, 62], ⟨14, true, (373299/1000000)⟩⟩, ⟨.polynomial 30, [80, 9, 69], ⟨123, true, (6577/20000)⟩⟩, ⟨.polynomial 34, [5, 68, 27], ⟨359, true, (201807/500000)⟩⟩]
def state10 : List Endpoint := [⟨359, true, (201807/500000)⟩, ⟨123, true, (6577/20000)⟩, ⟨14, true, (373299/1000000)⟩, ⟨34, true, (409673/1000000)⟩, ⟨46, true, (174607/1000000)⟩, ⟨578, true, (126251/1000000)⟩, ⟨357, true, (94197/500000)⟩, ⟨257, true, (110159/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [63, 5, 61], ⟨158, true, (312251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 43, 36, 88, 85, 13, 63], ⟨169, true, (3179/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 72, 85, 89, 21, 74, 1], ⟨156, true, (45553/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [58, 66, 29, 88, 6, 78, 77], ⟨347, true, (224621/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 67, 30, 89, 8, 36, 19], ⟨467, true, (87109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [58, 13, 83, 87, 95, 26, 7], ⟨16, true, (168171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 14, 84, 88, 30, 26, 15], ⟨67, true, (19257/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [59, 78, 18, 89, 87, 82, 75], ⟨456, true, (16627/125000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (16627/125000)⟩, ⟨67, true, (19257/125000)⟩, ⟨16, true, (168171/1000000)⟩, ⟨467, true, (87109/500000)⟩, ⟨347, true, (224621/1000000)⟩, ⟨156, true, (45553/125000)⟩, ⟨169, true, (3179/31250)⟩, ⟨158, true, (312251/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨456, true, (16627/125000)⟩, ⟨67, true, (19257/125000)⟩, ⟨16, true, (168171/1000000)⟩, ⟨467, true, (87109/500000)⟩, ⟨347, true, (224621/1000000)⟩, ⟨156, true, (45553/125000)⟩, ⟨169, true, (3179/31250)⟩, ⟨359, true, (201807/500000)⟩, ⟨123, true, (6577/20000)⟩, ⟨357, true, (94197/500000)⟩, ⟨257, true, (110159/1000000)⟩, ⟨137, true, (14497/100000)⟩, ⟨126, true, (2857/20000)⟩, ⟨24, true, (219991/1000000)⟩, ⟨148, true, (20761/62500)⟩, ⟨248, true, (342021/1000000)⟩, ⟨15, true, (13641/40000)⟩, ⟨13, true, (10699/31250)⟩, ⟨367, true, (100271/1000000)⟩, ⟨127, true, (33661/200000)⟩, ⟨56, true, (230391/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 15, 18, 19, 21, 22, 26, 27, 29, 31, 35, 43, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [29, 47, 12, 58, 15, 49, 14], ⟨468, true, (81051/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [29, 41, 20, 11, 16, 45, 15], ⟨478, true, (153189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [28, 44, 13, 6, 9, 45, 41], ⟨579, true, (5041/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [28, 44, 49, 7, 11, 58, 56], ⟨127, true, (1361/8000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [27, 1, 50, 13, 21, 20, 64], ⟨17, true, (33131/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [28, 2, 51, 14, 52, 10, 11], ⟨167, true, (128847/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [28, 44, 4, 48, 19, 72, 71], ⟨27, true, (132503/1000000)⟩⟩, ⟨.polynomial 40, [24, 41], ⟨18, true, (127459/500000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (127459/500000)⟩, ⟨27, true, (132503/1000000)⟩, ⟨167, true, (128847/1000000)⟩, ⟨17, true, (33131/200000)⟩, ⟨127, true, (1361/8000)⟩, ⟨579, true, (5041/40000)⟩, ⟨478, true, (153189/1000000)⟩, ⟨468, true, (81051/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [71, 10, 55], ⟨13, true, (354171/1000000)⟩⟩, ⟨.polynomial 42, [72, 10, 27], ⟨37, true, (347327/1000000)⟩⟩, ⟨.polynomial 43, [71, 5, 50], ⟨15, true, (70331/200000)⟩⟩, ⟨.polynomial 44, [65, 63, 10], ⟨248, true, (174051/500000)⟩⟩, ⟨.polynomial 47, [54, 15, 6], ⟨146, true, (79213/200000)⟩⟩, ⟨.polynomial 48, [55, 11, 51], ⟨148, true, (339189/1000000)⟩⟩, ⟨.polynomial 3, [80, 2, 79, 69, 41], ⟨24, true, (55169/250000)⟩⟩, ⟨.polynomial 9, [6, 54, 75, 63, 47], ⟨139, true, (127771/1000000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (127771/1000000)⟩, ⟨24, true, (55169/250000)⟩, ⟨148, true, (339189/1000000)⟩, ⟨146, true, (79213/200000)⟩, ⟨248, true, (174051/500000)⟩, ⟨15, true, (70331/200000)⟩, ⟨37, true, (347327/1000000)⟩, ⟨13, true, (354171/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [71, 79, 3, 84, 70, 7, 52], ⟨126, true, (145701/1000000)⟩⟩, ⟨.polynomial 11, [54, 81, 63, 6, 1, 78, 48], ⟨137, true, (146711/1000000)⟩⟩, ⟨.polynomial 49, [69, 13, 63, 8, 68, 79, 42], ⟨47, true, (65479/500000)⟩⟩, ⟨.polynomial 50, [69, 71, 6, 76, 66, 7, 46], ⟨346, true, (144259/1000000)⟩⟩, ⟨.polynomial 20, [87, 62, 81, 75, 13, 65, 53], ⟨257, true, (27577/250000)⟩⟩, ⟨.polynomial 21, [85, 63, 82, 71, 11, 66, 54], ⟨357, true, (193211/1000000)⟩⟩, ⟨.polynomial 51, [88, 21, 14, 76, 87, 9, 49], ⟨46, true, (180677/1000000)⟩⟩, ⟨.polynomial 25, [86, 0, 3], ⟨34, true, (26121/62500)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (26121/62500)⟩, ⟨46, true, (180677/1000000)⟩, ⟨357, true, (193211/1000000)⟩, ⟨257, true, (27577/250000)⟩, ⟨346, true, (144259/1000000)⟩, ⟨47, true, (65479/500000)⟩, ⟨137, true, (146711/1000000)⟩, ⟨126, true, (145701/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [5, 19, 66], ⟨14, true, (389613/1000000)⟩⟩, ⟨.polynomial 30, [83, 8, 72], ⟨123, true, (331701/1000000)⟩⟩, ⟨.polynomial 34, [4, 72, 23], ⟨359, true, (103059/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 48, 47, 90, 87, 11, 66], ⟨169, true, (102169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [60, 68, 23, 89, 4, 79, 78], ⟨347, true, (225791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 69, 24, 90, 6, 29, 16], ⟨467, true, (35399/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 10, 84, 88, 96, 21, 5], ⟨16, true, (86081/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 11, 85, 89, 24, 21, 12], ⟨67, true, (32401/200000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (32401/200000)⟩, ⟨16, true, (86081/500000)⟩, ⟨467, true, (35399/200000)⟩, ⟨347, true, (225791/1000000)⟩, ⟨169, true, (102169/1000000)⟩, ⟨359, true, (103059/250000)⟩, ⟨123, true, (331701/1000000)⟩, ⟨14, true, (389613/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨67, true, (32401/200000)⟩, ⟨16, true, (86081/500000)⟩, ⟨467, true, (35399/200000)⟩, ⟨347, true, (225791/1000000)⟩, ⟨169, true, (102169/1000000)⟩, ⟨359, true, (103059/250000)⟩, ⟨123, true, (331701/1000000)⟩, ⟨357, true, (193211/1000000)⟩, ⟨257, true, (27577/250000)⟩, ⟨137, true, (146711/1000000)⟩, ⟨126, true, (145701/1000000)⟩, ⟨24, true, (55169/250000)⟩, ⟨148, true, (339189/1000000)⟩, ⟨146, true, (79213/200000)⟩, ⟨248, true, (174051/500000)⟩, ⟨15, true, (70331/200000)⟩, ⟨13, true, (354171/1000000)⟩, ⟨127, true, (1361/8000)⟩, ⟨367, true, (100271/1000000)⟩, ⟨56, true, (230391/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 10, 11, 14, 15, 17, 18, 19, 20, 21, 23, 28, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [28, 46, 10, 57, 55, 50, 44], ⟨456, true, (6651/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [29, 47, 11, 58, 15, 49, 13], ⟨468, true, (40989/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [29, 41, 19, 10, 16, 45, 14], ⟨478, true, (7743/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [28, 44, 12, 6, 8, 45, 41], ⟨579, true, (63471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [28, 44, 49, 7, 10, 58, 56], ⟨127, true, (10653/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 45, 50, 8, 51, 18, 9], ⟨167, true, (129879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [28, 2, 51, 13, 22, 21, 65], ⟨17, true, (6771/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [28, 44, 4, 48, 18, 72, 71], ⟨27, true, (132589/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (132589/1000000)⟩, ⟨17, true, (6771/40000)⟩, ⟨167, true, (129879/1000000)⟩, ⟨127, true, (10653/62500)⟩, ⟨579, true, (63471/500000)⟩, ⟨478, true, (7743/50000)⟩, ⟨468, true, (40989/250000)⟩, ⟨456, true, (6651/50000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [24, 41], ⟨18, true, (131853/500000)⟩⟩, ⟨.polynomial 41, [71, 10, 55], ⟨13, true, (179081/500000)⟩⟩, ⟨.polynomial 42, [72, 10, 28], ⟨37, true, (88819/250000)⟩⟩, ⟨.polynomial 43, [71, 4, 50], ⟨15, true, (14211/40000)⟩⟩, ⟨.polynomial 44, [65, 63, 10], ⟨248, true, (87489/250000)⟩⟩, ⟨.polynomial 47, [54, 15, 7], ⟨146, true, (199937/500000)⟩⟩, ⟨.polynomial 48, [55, 11, 51], ⟨148, true, (17043/50000)⟩⟩, ⟨.polynomial 3, [80, 2, 79, 69, 41], ⟨24, true, (44177/200000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (44177/200000)⟩, ⟨148, true, (17043/50000)⟩, ⟨146, true, (199937/500000)⟩, ⟨248, true, (87489/250000)⟩, ⟨15, true, (14211/40000)⟩, ⟨37, true, (88819/250000)⟩, ⟨13, true, (179081/500000)⟩, ⟨18, true, (131853/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 9, [6, 54, 75, 63, 47], ⟨139, true, (8021/62500)⟩⟩, ⟨.polynomial 10, [71, 79, 3, 84, 70, 7, 52], ⟨126, true, (18323/125000)⟩⟩, ⟨.polynomial 11, [54, 81, 63, 6, 1, 78, 48], ⟨137, true, (147303/1000000)⟩⟩, ⟨.polynomial 49, [69, 12, 63, 8, 68, 79, 42], ⟨47, true, (132621/1000000)⟩⟩, ⟨.polynomial 50, [69, 71, 6, 76, 66, 7, 46], ⟨346, true, (2264/15625)⟩⟩, ⟨.polynomial 20, [87, 62, 81, 75, 13, 65, 53], ⟨257, true, (110323/1000000)⟩⟩, ⟨.polynomial 21, [85, 63, 82, 71, 11, 66, 54], ⟨357, true, (24317/125000)⟩⟩, ⟨.polynomial 51, [88, 21, 14, 76, 87, 9, 49], ⟨46, true, (183161/1000000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (183161/1000000)⟩, ⟨357, true, (24317/125000)⟩, ⟨257, true, (110323/1000000)⟩, ⟨346, true, (2264/15625)⟩, ⟨47, true, (132621/1000000)⟩, ⟨137, true, (147303/1000000)⟩, ⟨126, true, (18323/125000)⟩, ⟨139, true, (8021/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [86, 0, 3], ⟨34, true, (421057/1000000)⟩⟩, ⟨.polynomial 27, [5, 18, 66], ⟨14, true, (24681/62500)⟩⟩, ⟨.polynomial 30, [83, 8, 72], ⟨123, true, (41573/125000)⟩⟩, ⟨.polynomial 34, [4, 72, 23], ⟨359, true, (207239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 48, 47, 90, 87, 11, 66], ⟨169, true, (51159/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [60, 68, 22, 89, 4, 79, 78], ⟨347, true, (226233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 69, 23, 90, 6, 29, 16], ⟨467, true, (177889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 10, 84, 88, 96, 21, 5], ⟨16, true, (86739/500000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (86739/500000)⟩, ⟨467, true, (177889/1000000)⟩, ⟨347, true, (226233/1000000)⟩, ⟨169, true, (51159/500000)⟩, ⟨359, true, (207239/500000)⟩, ⟨123, true, (41573/125000)⟩, ⟨14, true, (24681/62500)⟩, ⟨34, true, (421057/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 11, 85, 89, 24, 21, 12], ⟨67, true, (164197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [61, 79, 15, 90, 88, 83, 77], ⟨456, true, (66511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 80, 16, 91, 21, 82, 19], ⟨468, true, (32891/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [62, 74, 30, 13, 22, 78, 20], ⟨478, true, (155299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 77, 17, 6, 8, 78, 74], ⟨579, true, (6359/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 77, 82, 7, 10, 91, 89], ⟨127, true, (42637/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 78, 83, 8, 84, 24, 9], ⟨167, true, (130357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 2, 84, 16, 29, 27, 98], ⟨17, true, (42621/250000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (42621/250000)⟩, ⟨167, true, (130357/1000000)⟩, ⟨127, true, (42637/250000)⟩, ⟨579, true, (6359/50000)⟩, ⟨478, true, (155299/1000000)⟩, ⟨468, true, (32891/200000)⟩, ⟨456, true, (66511/500000)⟩, ⟨67, true, (164197/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨17, true, (42621/250000)⟩, ⟨167, true, (130357/1000000)⟩, ⟨127, true, (42637/250000)⟩, ⟨579, true, (6359/50000)⟩, ⟨478, true, (155299/1000000)⟩, ⟨468, true, (32891/200000)⟩, ⟨456, true, (66511/500000)⟩, ⟨67, true, (164197/1000000)⟩, ⟨16, true, (86739/500000)⟩, ⟨467, true, (177889/1000000)⟩, ⟨24, true, (44177/200000)⟩, ⟨13, true, (179081/500000)⟩, ⟨367, true, (100271/1000000)⟩, ⟨56, true, (230391/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24, 30, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [15, 31, 4, 35, 10, 59, 58], ⟨27, true, (16577/125000)⟩⟩, ⟨.polynomial 40, [12, 28], ⟨18, true, (133339/500000)⟩⟩, ⟨.polynomial 41, [58, 10, 42], ⟨13, true, (179739/500000)⟩⟩, ⟨.polynomial 42, [59, 10, 15], ⟨37, true, (89367/250000)⟩⟩, ⟨.polynomial 43, [58, 4, 37], ⟨15, true, (89121/250000)⟩⟩, ⟨.polynomial 44, [52, 50, 10], ⟨248, true, (70091/200000)⟩⟩, ⟨.polynomial 47, [41, 15, 7], ⟨146, true, (200623/500000)⟩⟩, ⟨.polynomial 48, [42, 11, 38], ⟨148, true, (341299/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (341299/1000000)⟩, ⟨146, true, (200623/500000)⟩, ⟨248, true, (70091/200000)⟩, ⟨15, true, (89121/250000)⟩, ⟨37, true, (89367/250000)⟩, ⟨13, true, (179739/500000)⟩, ⟨18, true, (133339/500000)⟩, ⟨27, true, (16577/125000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 3, [67, 2, 66, 56, 28], ⟨24, true, (220941/1000000)⟩⟩, ⟨.polynomial 9, [6, 41, 62, 50, 34], ⟨139, true, (128523/1000000)⟩⟩, ⟨.polynomial 10, [58, 66, 3, 71, 57, 7, 39], ⟨126, true, (18361/125000)⟩⟩, ⟨.polynomial 11, [41, 68, 50, 6, 1, 65, 35], ⟨137, true, (147501/1000000)⟩⟩, ⟨.polynomial 49, [56, 12, 50, 8, 55, 66, 29], ⟨47, true, (13311/100000)⟩⟩, ⟨.polynomial 50, [56, 58, 6, 63, 53, 7, 33], ⟨346, true, (145107/1000000)⟩⟩, ⟨.polynomial 20, [74, 49, 68, 62, 13, 52, 40], ⟨257, true, (110327/1000000)⟩⟩, ⟨.polynomial 21, [72, 50, 69, 58, 11, 53, 41], ⟨357, true, (194901/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, true, (194901/1000000)⟩, ⟨257, true, (110327/1000000)⟩, ⟨346, true, (145107/1000000)⟩, ⟨47, true, (13311/100000)⟩, ⟨137, true, (147501/1000000)⟩, ⟨126, true, (18361/125000)⟩, ⟨139, true, (128523/1000000)⟩, ⟨24, true, (220941/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 51, [75, 21, 14, 63, 74, 9, 36], ⟨46, true, (36803/200000)⟩⟩, ⟨.polynomial 25, [73, 0, 3], ⟨34, true, (211061/500000)⟩⟩, ⟨.polynomial 27, [5, 18, 53], ⟨14, true, (198297/500000)⟩⟩, ⟨.polynomial 30, [70, 8, 59], ⟨123, true, (41611/125000)⟩⟩, ⟨.polynomial 34, [4, 59, 23], ⟨359, true, (415081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 35, 34, 77, 74, 11, 53], ⟨169, true, (102367/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 55, 22, 76, 4, 66, 65], ⟨347, true, (226383/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 56, 23, 77, 6, 29, 16], ⟨467, true, (35641/200000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (35641/200000)⟩, ⟨347, true, (226383/1000000)⟩, ⟨169, true, (102367/1000000)⟩, ⟨359, true, (415081/1000000)⟩, ⟨123, true, (41611/125000)⟩, ⟨14, true, (198297/500000)⟩, ⟨34, true, (211061/500000)⟩, ⟨46, true, (36803/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 10, 71, 75, 83, 21, 5], ⟨16, true, (86953/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 11, 72, 76, 24, 21, 12], ⟨67, true, (164597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 66, 15, 77, 20, 68, 18], ⟨468, true, (41147/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 60, 29, 12, 21, 64, 19], ⟨478, true, (31083/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 63, 16, 5, 7, 64, 60], ⟨579, true, (31811/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 63, 68, 6, 9, 77, 75], ⟨127, true, (170583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 64, 69, 7, 70, 23, 8], ⟨167, true, (4079/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 2, 70, 15, 28, 26, 84], ⟨17, true, (534/3125)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (534/3125)⟩, ⟨167, true, (4079/31250)⟩, ⟨127, true, (170583/1000000)⟩, ⟨579, true, (31811/250000)⟩, ⟨478, true, (31083/200000)⟩, ⟨468, true, (41147/250000)⟩, ⟨67, true, (164597/1000000)⟩, ⟨16, true, (86953/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨17, true, (534/3125)⟩, ⟨167, true, (4079/31250)⟩, ⟨127, true, (170583/1000000)⟩, ⟨579, true, (31811/250000)⟩, ⟨478, true, (31083/200000)⟩, ⟨468, true, (41147/250000)⟩, ⟨67, true, (164597/1000000)⟩, ⟨16, true, (86953/500000)⟩, ⟨467, true, (35641/200000)⟩, ⟨24, true, (220941/1000000)⟩, ⟨13, true, (179739/500000)⟩, ⟨456, true, (66511/500000)⟩, ⟨367, true, (100271/1000000)⟩, ⟨56, true, (230391/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨245, true, (22306241319/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 29, 38, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [15, 31, 4, 35, 9, 59, 58], ⟨27, true, (132623/1000000)⟩⟩, ⟨.polynomial 40, [11, 28], ⟨18, true, (267657/1000000)⟩⟩, ⟨.polynomial 41, [58, 9, 42], ⟨13, true, (179953/500000)⟩⟩, ⟨.polynomial 42, [59, 9, 15], ⟨37, true, (89467/250000)⟩⟩, ⟨.polynomial 43, [58, 4, 37], ⟨15, true, (4461/12500)⟩⟩, ⟨.polynomial 44, [52, 50, 10], ⟨248, true, (87647/250000)⟩⟩, ⟨.polynomial 47, [41, 14, 7], ⟨146, true, (401733/1000000)⟩⟩, ⟨.polynomial 48, [42, 11, 38], ⟨148, true, (68283/200000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (68283/200000)⟩, ⟨146, true, (401733/1000000)⟩, ⟨248, true, (87647/250000)⟩, ⟨15, true, (4461/12500)⟩, ⟨37, true, (89467/250000)⟩, ⟨13, true, (179953/500000)⟩, ⟨18, true, (267657/1000000)⟩, ⟨27, true, (132623/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [67, 2, 66, 56, 28], ⟨24, true, (55239/250000)⟩⟩, ⟨.polynomial 9, [6, 41, 62, 50, 34], ⟨139, true, (128583/1000000)⟩⟩, ⟨.polynomial 10, [58, 66, 3, 71, 57, 7, 39], ⟨126, true, (9187/62500)⟩⟩, ⟨.polynomial 11, [41, 68, 50, 6, 1, 65, 35], ⟨137, true, (73783/500000)⟩⟩, ⟨.polynomial 49, [56, 12, 50, 8, 55, 66, 29], ⟨47, true, (16653/125000)⟩⟩, ⟨.polynomial 50, [56, 58, 6, 63, 53, 7, 33], ⟨346, true, (145177/1000000)⟩⟩, ⟨.polynomial 20, [74, 49, 68, 62, 13, 52, 40], ⟨257, true, (13791/125000)⟩⟩, ⟨.polynomial 21, [72, 50, 69, 58, 11, 53, 41], ⟨357, true, (194967/1000000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (194967/1000000)⟩, ⟨257, true, (13791/125000)⟩, ⟨346, true, (145177/1000000)⟩, ⟨47, true, (16653/125000)⟩, ⟨137, true, (73783/500000)⟩, ⟨126, true, (9187/62500)⟩, ⟨139, true, (128583/1000000)⟩, ⟨24, true, (55239/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 51, [75, 21, 14, 63, 74, 9, 36], ⟨46, true, (36861/200000)⟩⟩, ⟨.polynomial 25, [73, 0, 3], ⟨34, true, (211241/500000)⟩⟩, ⟨.polynomial 27, [5, 18, 53], ⟨14, true, (24819/62500)⟩⟩, ⟨.polynomial 30, [70, 8, 59], ⟨123, true, (5203/15625)⟩⟩, ⟨.polynomial 34, [4, 59, 23], ⟨359, true, (415211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 35, 34, 77, 74, 11, 53], ⟨169, true, (102383/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 55, 22, 76, 4, 66, 65], ⟨347, true, (113217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 56, 23, 77, 6, 34, 16], ⟨467, true, (35663/200000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (35663/200000)⟩, ⟨347, true, (113217/500000)⟩, ⟨169, true, (102383/1000000)⟩, ⟨359, true, (415211/1000000)⟩, ⟨123, true, (5203/15625)⟩, ⟨14, true, (24819/62500)⟩, ⟨34, true, (211241/500000)⟩, ⟨46, true, (36861/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 10, 71, 75, 83, 21, 5], ⟨16, true, (174039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 11, 72, 76, 24, 21, 12], ⟨67, true, (6587/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 66, 15, 77, 75, 70, 64], ⟨456, true, (133023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [49, 67, 16, 78, 21, 69, 19], ⟨468, true, (164623/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [49, 61, 30, 13, 22, 65, 20], ⟨478, true, (77723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [48, 64, 17, 6, 8, 65, 61], ⟨579, true, (63629/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [48, 64, 69, 7, 10, 78, 76], ⟨127, true, (34119/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 65, 70, 8, 71, 24, 9], ⟨167, true, (32647/250000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (32647/250000)⟩, ⟨127, true, (34119/200000)⟩, ⟨579, true, (63629/500000)⟩, ⟨478, true, (77723/500000)⟩, ⟨468, true, (164623/1000000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨67, true, (6587/40000)⟩, ⟨16, true, (174039/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨167, true, (32647/250000)⟩, ⟨127, true, (34119/200000)⟩, ⟨579, true, (63629/500000)⟩, ⟨478, true, (77723/500000)⟩, ⟨468, true, (164623/1000000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨67, true, (6587/40000)⟩, ⟨16, true, (174039/1000000)⟩, ⟨467, true, (35663/200000)⟩, ⟨357, true, (194967/1000000)⟩, ⟨24, true, (55239/250000)⟩, ⟨15, true, (4461/12500)⟩, ⟨13, true, (179953/500000)⟩, ⟨367, true, (100271/1000000)⟩, ⟨56, true, (230391/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨148, false, (736852542503/1000000000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨125, false, (822508110939/1000000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (88012835749/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 23, 27, 29, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [17, 2, 40, 9, 12, 11, 52], ⟨17, true, (85503/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [17, 33, 4, 37, 11, 59, 58], ⟨27, true, (1061/8000)⟩⟩, ⟨.polynomial 40, [14, 30], ⟨18, true, (33497/125000)⟩⟩, ⟨.polynomial 41, [58, 10, 44], ⟨13, true, (360039/1000000)⟩⟩, ⟨.polynomial 42, [59, 10, 17], ⟨37, true, (178973/500000)⟩⟩, ⟨.polynomial 43, [58, 4, 39], ⟨15, true, (178503/500000)⟩⟩, ⟨.polynomial 44, [53, 52, 10], ⟨248, true, (350623/1000000)⟩⟩, ⟨.polynomial 47, [43, 15, 7], ⟨146, true, (401903/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (401903/1000000)⟩, ⟨248, true, (350623/1000000)⟩, ⟨15, true, (178503/500000)⟩, ⟨37, true, (178973/500000)⟩, ⟨13, true, (360039/1000000)⟩, ⟨18, true, (33497/125000)⟩, ⟨27, true, (1061/8000)⟩, ⟨17, true, (85503/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 48, [44, 11, 40], ⟨148, true, (170723/500000)⟩⟩, ⟨.polynomial 9, [5, 42, 61, 51, 35], ⟨139, true, (64301/500000)⟩⟩, ⟨.polynomial 10, [58, 65, 2, 70, 57, 6, 40], ⟨126, true, (73513/500000)⟩⟩, ⟨.polynomial 11, [42, 67, 51, 5, 1, 64, 36], ⟨137, true, (73793/500000)⟩⟩, ⟨.polynomial 49, [57, 11, 51, 7, 56, 65, 30], ⟨47, true, (66627/500000)⟩⟩, ⟨.polynomial 50, [57, 59, 5, 62, 54, 6, 34], ⟨346, true, (363/2500)⟩⟩, ⟨.polynomial 20, [73, 50, 67, 62, 12, 53, 41], ⟨257, true, (110329/1000000)⟩⟩, ⟨.polynomial 21, [71, 51, 68, 59, 10, 54, 42], ⟨357, true, (9749/50000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (9749/50000)⟩, ⟨257, true, (110329/1000000)⟩, ⟨346, true, (363/2500)⟩, ⟨47, true, (66627/500000)⟩, ⟨137, true, (73793/500000)⟩, ⟨126, true, (73513/500000)⟩, ⟨139, true, (64301/500000)⟩, ⟨148, true, (170723/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [74, 20, 13, 63, 73, 8, 37], ⟨46, true, (92201/500000)⟩⟩, ⟨.polynomial 25, [72, 0, 3], ⟨34, true, (211301/500000)⟩⟩, ⟨.polynomial 27, [5, 17, 54], ⟨14, true, (19863/50000)⟩⟩, ⟨.polynomial 34, [3, 59, 21], ⟨359, true, (207619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 35, 34, 75, 72, 10, 53], ⟨169, true, (25597/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 55, 20, 74, 3, 66, 65], ⟨347, true, (226451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 56, 21, 75, 5, 27, 14], ⟨467, true, (89177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 9, 70, 73, 81, 19, 4], ⟨16, true, (544/3125)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (544/3125)⟩, ⟨467, true, (89177/500000)⟩, ⟨347, true, (226451/1000000)⟩, ⟨169, true, (25597/250000)⟩, ⟨359, true, (207619/500000)⟩, ⟨14, true, (19863/50000)⟩, ⟨34, true, (211301/500000)⟩, ⟨46, true, (92201/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 10, 71, 74, 22, 19, 11], ⟨67, true, (41173/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 66, 14, 75, 18, 68, 16], ⟨468, true, (20579/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 60, 27, 11, 19, 64, 17], ⟨478, true, (77727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 63, 15, 5, 7, 64, 60], ⟨579, true, (127261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 63, 68, 6, 69, 20, 7], ⟨167, true, (130609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 1, 69, 13, 25, 23, 81], ⟨17, true, (85523/500000)⟩⟩, ⟨.polynomial 40, [26, 58], ⟨18, true, (10723/40000)⟩⟩, ⟨.polynomial 41, [86, 7, 72], ⟨13, true, (4501/12500)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (4501/12500)⟩, ⟨18, true, (10723/40000)⟩, ⟨17, true, (85523/500000)⟩, ⟨167, true, (130609/1000000)⟩, ⟨579, true, (127261/1000000)⟩, ⟨478, true, (77727/500000)⟩, ⟨468, true, (20579/125000)⟩, ⟨67, true, (41173/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨13, true, (4501/12500)⟩, ⟨18, true, (10723/40000)⟩, ⟨17, true, (85523/500000)⟩, ⟨167, true, (130609/1000000)⟩, ⟨579, true, (127261/1000000)⟩, ⟨478, true, (77727/500000)⟩, ⟨468, true, (20579/125000)⟩, ⟨67, true, (41173/250000)⟩, ⟨467, true, (89177/500000)⟩, ⟨27, true, (1061/8000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨367, true, (100271/1000000)⟩, ⟨56, true, (230391/1000000)⟩, ⟨356, true, (15649/100000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨349, false, (20509372233/25000000000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨123, false, (657025146189/1000000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨38, false, (7381818497/15625000000)⟩, ⟨35, false, (109211/125000)⟩, ⟨34, false, (102742988783/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 30, 37, 45, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [50, 7, 11], ⟨37, true, (357963/1000000)⟩⟩, ⟨.polynomial 43, [49, 3, 31], ⟨15, true, (178523/500000)⟩⟩, ⟨.polynomial 44, [44, 43, 8], ⟨248, true, (43829/125000)⟩⟩, ⟨.polynomial 47, [35, 11, 6], ⟨146, true, (401963/1000000)⟩⟩, ⟨.polynomial 48, [36, 9, 32], ⟨148, true, (170727/500000)⟩⟩, ⟨.polynomial 9, [5, 34, 52, 42, 27], ⟨139, true, (4019/31250)⟩⟩, ⟨.polynomial 10, [49, 56, 2, 60, 48, 6, 32], ⟨126, true, (147037/1000000)⟩⟩, ⟨.polynomial 49, [47, 9, 41, 6, 46, 55, 22], ⟨47, true, (66631/500000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (66631/500000)⟩, ⟨126, true, (147037/1000000)⟩, ⟨139, true, (4019/31250)⟩, ⟨148, true, (170727/500000)⟩, ⟨146, true, (401963/1000000)⟩, ⟨248, true, (43829/125000)⟩, ⟨15, true, (178523/500000)⟩, ⟨37, true, (357963/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [47, 49, 4, 52, 44, 5, 26], ⟨346, true, (145207/1000000)⟩⟩, ⟨.polynomial 21, [60, 41, 57, 48, 8, 43, 32], ⟨357, true, (194983/1000000)⟩⟩, ⟨.polynomial 51, [63, 16, 11, 52, 62, 6, 28], ⟨46, true, (92217/500000)⟩⟩, ⟨.polynomial 25, [61, 0, 2], ⟨34, true, (422641/1000000)⟩⟩, ⟨.polynomial 27, [4, 14, 44], ⟨14, true, (99327/250000)⟩⟩, ⟨.polynomial 29, [58, 55, 4], ⟨234, true, (331207/1000000)⟩⟩, ⟨.polynomial 30, [59, 7, 50], ⟨123, true, (333037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [40, 28, 27, 65, 62, 9, 44], ⟨169, true, (102389/1000000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (102389/1000000)⟩, ⟨123, true, (333037/1000000)⟩, ⟨234, true, (331207/1000000)⟩, ⟨14, true, (99327/250000)⟩, ⟨34, true, (422641/1000000)⟩, ⟨46, true, (92217/500000)⟩, ⟨357, true, (194983/1000000)⟩, ⟨346, true, (145207/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [38, 46, 18, 64, 4, 56, 55], ⟨347, true, (226457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 47, 19, 65, 6, 27, 13], ⟨467, true, (178367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 9, 60, 63, 71, 18, 5], ⟨16, true, (174093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 10, 61, 64, 28, 18, 11], ⟨67, true, (20587/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [39, 56, 13, 65, 17, 58, 15], ⟨468, true, (32927/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 52, 56, 4, 57, 17, 5], ⟨167, true, (16327/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 26, 57, 12, 22, 20, 69], ⟨17, true, (85529/500000)⟩⟩, ⟨.polynomial 40, [23, 47], ⟨18, true, (134053/500000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (134053/500000)⟩, ⟨17, true, (85529/500000)⟩, ⟨167, true, (16327/125000)⟩, ⟨468, true, (32927/200000)⟩, ⟨67, true, (20587/125000)⟩, ⟨16, true, (174093/1000000)⟩, ⟨467, true, (178367/1000000)⟩, ⟨347, true, (226457/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨18, true, (134053/500000)⟩, ⟨17, true, (85529/500000)⟩, ⟨167, true, (16327/125000)⟩, ⟨468, true, (32927/200000)⟩, ⟨67, true, (20587/125000)⟩, ⟨16, true, (174093/1000000)⟩, ⟨467, true, (178367/1000000)⟩, ⟨123, true, (333037/1000000)⟩, ⟨234, true, (331207/1000000)⟩, ⟨579, true, (127261/1000000)⟩, ⟨367, true, (100271/1000000)⟩, ⟨359, false, (750021/1000000)⟩, ⟨135, false, (109211/125000)⟩, ⟨134, false, (437346865539/500000000000)⟩, ⟨128, false, (413125296607/500000000000)⟩, ⟨234, false, (81910543431/125000000000)⟩, ⟨59, false, (657025146189/1000000000000)⟩, ⟨15, false, (41064318899/62500000000)⟩, ⟨14, false, (376009/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (25051627669/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548516201367/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537493/1000000)⟩, ⟨345, true, (15789/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537493/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (111411861241/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 9, 10, 28, 35, 38, 39, 41, 42, 44, 45, 46, 47, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [41, 5, 27], ⟨13, true, (360093/1000000)⟩⟩, ⟨.polynomial 42, [42, 5, 11], ⟨37, true, (357967/1000000)⟩⟩, ⟨.polynomial 43, [41, 3, 23], ⟨15, true, (178529/500000)⟩⟩, ⟨.polynomial 44, [36, 35, 6], ⟨248, true, (70127/200000)⟩⟩, ⟨.polynomial 47, [27, 10, 6], ⟨146, true, (401983/1000000)⟩⟩, ⟨.polynomial 9, [4, 25, 43, 33, 22], ⟨139, true, (12861/100000)⟩⟩, ⟨.polynomial 11, [25, 48, 32, 3, 0, 45, 22], ⟨137, true, (29519/200000)⟩⟩, ⟨.polynomial 49, [38, 8, 32, 5, 37, 46, 19], ⟨47, true, (8329/62500)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (8329/62500)⟩, ⟨137, true, (29519/200000)⟩, ⟨139, true, (12861/100000)⟩, ⟨146, true, (401983/1000000)⟩, ⟨248, true, (70127/200000)⟩, ⟨15, true, (178529/500000)⟩, ⟨37, true, (357967/1000000)⟩, ⟨13, true, (360093/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [38, 40, 3, 43, 35, 4, 22], ⟨346, true, (14521/100000)⟩⟩, ⟨.polynomial 21, [51, 32, 48, 39, 7, 34, 27], ⟨357, true, (24373/125000)⟩⟩, ⟨.polynomial 51, [54, 13, 10, 43, 53, 5, 24], ⟨46, true, (36889/200000)⟩⟩, ⟨.polynomial 53, [19, 30, 45, 37, 18, 33, 24], ⟨279, true, (31943/250000)⟩⟩, ⟨.polynomial 25, [53, 1, 3], ⟨34, true, (84531/200000)⟩⟩, ⟨.polynomial 27, [5, 14, 36], ⟨14, true, (198661/500000)⟩⟩, ⟨.polynomial 34, [4, 40, 23], ⟨359, true, (83049/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 36, 16, 54, 2, 46, 45], ⟨347, true, (226459/1000000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (226459/1000000)⟩, ⟨359, true, (83049/200000)⟩, ⟨14, true, (198661/500000)⟩, ⟨34, true, (84531/200000)⟩, ⟨279, true, (31943/250000)⟩, ⟨46, true, (36889/200000)⟩, ⟨357, true, (24373/125000)⟩, ⟨346, true, (14521/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [31, 7, 49, 52, 60, 15, 2], ⟨16, true, (174097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 40, 10, 1, 2, 41, 37], ⟨579, true, (63631/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [29, 0, 44, 8, 17, 15, 56], ⟨17, true, (85531/500000)⟩⟩, ⟨.polynomial 41, [60, 2, 46], ⟨13, true, (360097/1000000)⟩⟩, ⟨.polynomial 43, [59, 1, 41], ⟨15, true, (178531/500000)⟩⟩, ⟨.polynomial 24, [63, 40, 0, 47, 1, 3, 33], ⟨79, true, (29951/200000)⟩⟩, ⟨.polynomial 28, [61, 0, 4], ⟨59, true, (370017/1000000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (370017/1000000)⟩, ⟨79, true, (29951/200000)⟩, ⟨15, true, (178531/500000)⟩, ⟨13, true, (360097/1000000)⟩, ⟨17, true, (85531/500000)⟩, ⟨579, true, (63631/500000)⟩, ⟨16, true, (174097/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-360097/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-370017/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-70127/200000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-31943/250000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (360097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((360097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (370017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((370017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (70127/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((70127/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨279, true, (31943/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((31943/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124003/1000000),(23191/50000)), ((123667/1000000),(460843/1000000)), ((566703/1000000),(174729/200000)), ((537779/1000000),(174729/200000)), ((68257/125000),(174729/200000)), ((537779/1000000),(875997/1000000)), ((177247/500000),(321907/500000)), ((124003/1000000),(377071/1000000)), ((251439/1000000),(550471/1000000)), ((482569/1000000),(391203/500000)), ((741429/1000000),1), ((137663/1000000),(473529/1000000)), ((123667/1000000),(361/800)), ((709647/1000000),1)]

def box0 : Box := [((123991/1000000),(115963/250000)), ((123667/1000000),(460917/1000000)), ((283341/500000),(109209/125000)), ((537627/1000000),(109211/125000)), ((68257/125000),(109211/125000)), ((537493/1000000),(876009/1000000)), ((354473/1000000),(643863/1000000)), ((123991/1000000),(377227/1000000)), ((250881/1000000),(550549/1000000)), ((19279/40000),(24451/31250)), ((741327/1000000),1), ((137511/1000000),(118393/250000)), ((123667/1000000),(451299/1000000)), ((709381/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(137511/1000000)⟩, ⟨1,0,false,(115963/250000)⟩, ⟨2,4,true,(68257/125000)⟩, ⟨2,12,false,(451299/1000000)⟩, ⟨3,3,true,(537627/1000000)⟩, ⟨3,11,false,(118393/250000)⟩, ⟨4,2,false,(109209/125000)⟩, ⟨4,10,true,(741327/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123991/1000000),(115963/250000)), ((123667/1000000),(14403/31250)), ((283341/500000),(109209/125000)), ((537627/1000000),(109211/125000)), ((68257/125000),(109211/125000)), ((537627/1000000),(876009/1000000)), ((354473/1000000),(643849/1000000)), ((123991/1000000),(377111/1000000)), ((251439/1000000),(275267/500000)), ((482543/1000000),(24451/31250)), ((741327/1000000),1), ((137511/1000000),(118393/250000)), ((123667/1000000),(451299/1000000)), ((177351/250000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(177351/250000)⟩, ⟨6,6,false,(643849/1000000)⟩, ⟨7,8,true,(251439/1000000)⟩, ⟨8,8,false,(275267/500000)⟩, ⟨8,9,true,(482543/1000000)⟩, ⟨9,7,false,(377111/1000000)⟩, ⟨10,1,false,(14403/31250)⟩, ⟨11,5,true,(537627/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123991/1000000),(115963/250000)), ((123667/1000000),(14403/31250)), ((283341/500000),(174729/200000)), ((537767/1000000),(109209/125000)), ((68257/125000),(109209/125000)), ((537627/1000000),(876009/1000000)), ((354473/1000000),(643849/1000000)), ((123991/1000000),(377111/1000000)), ((251439/1000000),(275267/500000)), ((482543/1000000),(24451/31250)), ((3707/5000),1), ((137651/1000000),(118389/250000)), ((123667/1000000),(451283/1000000)), ((177351/250000),1)]
def cutGroup2 : List Cut := [⟨12,4,false,(109209/125000)⟩, ⟨13,3,false,(109209/125000)⟩, ⟨0,11,true,(137651/1000000)⟩, ⟨2,12,false,(451283/1000000)⟩, ⟨3,3,true,(537767/1000000)⟩, ⟨3,11,false,(118389/250000)⟩, ⟨4,2,false,(174729/200000)⟩, ⟨4,10,true,(3707/5000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123991/1000000),(115963/250000)), ((123667/1000000),(460843/1000000)), ((283341/500000),(174729/200000)), ((537767/1000000),(109209/125000)), ((68257/125000),(109209/125000)), ((537627/1000000),(876009/1000000)), ((177247/500000),(321907/500000)), ((124003/1000000),(3771/10000)), ((251439/1000000),(34407/62500)), ((482543/1000000),(391211/500000)), ((3707/5000),1), ((137651/1000000),(118389/250000)), ((123667/1000000),(451283/1000000)), ((354761/500000),1)]
def cutGroup3 : List Cut := [⟨5,13,true,(354761/500000)⟩, ⟨14,7,true,(124003/1000000)⟩, ⟨6,6,false,(321907/500000)⟩, ⟨15,9,false,(391211/500000)⟩, ⟨8,8,false,(34407/62500)⟩, ⟨9,7,false,(3771/10000)⟩, ⟨10,1,false,(460843/1000000)⟩, ⟨10,6,true,(177247/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124003/1000000),(23191/50000)), ((123667/1000000),(460843/1000000)), ((566703/1000000),(174729/200000)), ((537767/1000000),(174729/200000)), ((68257/125000),(174729/200000)), ((537767/1000000),(875997/1000000)), ((177247/500000),(321907/500000)), ((124003/1000000),(3771/10000)), ((251439/1000000),(34407/62500)), ((482543/1000000),(391211/500000)), ((3707/5000),1), ((137663/1000000),(118389/250000)), ((123667/1000000),(451283/1000000)), ((354761/500000),1)]
def cutGroup4 : List Cut := [⟨11,5,true,(537767/1000000)⟩, ⟨12,4,false,(174729/200000)⟩, ⟨16,0,true,(124003/1000000)⟩, ⟨17,5,false,(875997/1000000)⟩, ⟨18,2,true,(566703/1000000)⟩, ⟨13,3,false,(174729/200000)⟩, ⟨0,11,true,(137663/1000000)⟩, ⟨1,0,false,(23191/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124003/1000000),(23191/50000)), ((123667/1000000),(460843/1000000)), ((566703/1000000),(174729/200000)), ((537779/1000000),(174729/200000)), ((68257/125000),(174729/200000)), ((537767/1000000),(875997/1000000)), ((177247/500000),(321907/500000)), ((124003/1000000),(3771/10000)), ((251439/1000000),(550471/1000000)), ((482569/1000000),(391203/500000)), ((741429/1000000),1), ((137663/1000000),(473529/1000000)), ((123667/1000000),(361/800)), ((709647/1000000),1)]
def cutGroup5 : List Cut := [⟨2,12,false,(361/800)⟩, ⟨3,3,true,(537779/1000000)⟩, ⟨3,11,false,(473529/1000000)⟩, ⟨4,10,true,(741429/1000000)⟩, ⟨5,13,true,(709647/1000000)⟩, ⟨15,9,false,(391203/500000)⟩, ⟨8,8,false,(550471/1000000)⟩, ⟨8,9,true,(482569/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨9,7,false,(377071/1000000)⟩, ⟨11,5,true,(537779/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmpmmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmpmmpm
