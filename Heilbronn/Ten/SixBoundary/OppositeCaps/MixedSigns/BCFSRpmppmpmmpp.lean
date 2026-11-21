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

/-! The scalar contradiction of the BC/FS route Rpmppmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmpp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨389, false, (162045561779/250000000000)⟩, ⟨138, false, (40901181299/62500000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨135, false, (109227/125000)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨259, false, (9377/12500)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨248, false, (40366485957/62500000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨37, false, (160921993729/250000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨34, false, (4111049493/5000000000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (54306861483/250000000000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨258, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (166818550521/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨34, true, (88799718287/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (162045561779/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((162045561779/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (40901181299/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((40901181299/62500000000))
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
    cap_seed hs (3,4,1) true (218693876937/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218693876937/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (109543/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((109543/125000))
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
    cap_seed hs (2,5,9) true (9377/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((9377/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (81860885627/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((81860885627/100000000000))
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
    cap_seed hs (2,4,8) false (40366485957/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((40366485957/62500000000))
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
    cap_seed hs (0,1,8) false (37603/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((37603/50000))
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
    cap_seed hs (0,3,4) true (4111049493/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((4111049493/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (152627252091/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-152627252091/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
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
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,5,1,7⟩
def clause : Clause := [[(-1,[258, 178]), (1,[128, 578]), (-1,[278, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(1,[128, 789]), (-1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (-1,[578, 29]), (1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(1,[127, 389]), (-1,[178, 239]), (-1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(1,[147, 389]), (-1,[178, 349]), (-1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 2 1 8
def clause : Clause := [[(-1,[12, 578]), (-1,[128, 57]), (1,[18, 257]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (1,[357, 18]), (-1,[57, 138]), (-1,[37, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(-1,[237, 189]), (-1,[379, 128]), (1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 3 4 7 9
def clause : Clause := [[(-1,[347, 189]), (1,[479, 138]), (-1,[379, 148]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 3 5 7 9
def clause : Clause := [[(-1,[357, 189]), (1,[579, 138]), (-1,[379, 158]), (-1,[359, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 1 8
def clause : Clause := [[(-1,[13, 789]), (1,[138, 79]), (-1,[18, 379]), (-1,[38, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(1,[126, 278]), (-1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(1,[13, 368]), (-1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,2,5,7,8⟩
def clause : Clause := [[(-1,[125, 178]), (-1,[127, 158]), (1,[128, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 7 2 5 1 8
def clause : Clause := [[(1,[125, 78]), (-1,[158, 27]), (-1,[128, 57]), (-1,[258, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (1,[289, 147]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 8 0 2 5 7
def clause : Clause := [[(-1,[25, 178]), (1,[257, 18]), (-1,[57, 128]), (-1,[27, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 8 0 3 7 9
def clause : Clause := [[(-1,[37, 189]), (-1,[379, 18]), (1,[79, 138]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 2 4 5 1
def clause : Clause := [[(-1,[245, 168]), (-1,[145, 268]), (-1,[125, 468]), (1,[124, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 9 5 1 7 8
def clause : Clause := [[(1,[157, 689]), (-1,[178, 569]), (-1,[578, 169]), (-1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (8,4,5,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (-1,[268, 279]), (1,[269, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(1,[127, 789]), (-1,[278, 179]), (-1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(1,[147, 678]), (-1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 1 2 6 7 8
def clause : Clause := [[(-1,[267, 18]), (-1,[678, 12]), (1,[278, 16]), (-1,[268, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 8 0 3 1 9
def clause : Clause := [[(-1,[13, 289]), (-1,[139, 28]), (-1,[19, 238]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(-1,[267, 189]), (-1,[679, 128]), (1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 7 9 2 4 6 8
def clause : Clause := [[(-1,[246, 789]), (1,[468, 279]), (-1,[268, 479]), (-1,[248, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(1,[126, 678]), (-1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (-1,[267, 169]), (1,[269, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 3) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C103.terms (by simpa [C103.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [49, 40, 31], ⟨349, true, (403227/1000000)⟩⟩, ⟨.polynomial 1, [3, 41, 29], ⟨357, false, (1763/3125)⟩⟩, ⟨.polynomial 2, [79, 68, 77, 71, 20], ⟨56, true, (85841/500000)⟩⟩, ⟨.polynomial 3, [85, 61, 82, 63, 9], ⟨24, true, (42253/200000)⟩⟩, ⟨.polynomial 4, [86, 56, 83, 59, 10], ⟨29, true, (10933/100000)⟩⟩, ⟨.polynomial 5, [65, 59, 64, 61, 15], ⟨126, true, (11049/62500)⟩⟩, ⟨.polynomial 6, [83, 54, 79, 57, 27], ⟨358, true, (21161/200000)⟩⟩, ⟨.polynomial 7, [85, 52, 82, 57, 27], ⟨346, true, (125617/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (125617/1000000)⟩, ⟨358, true, (21161/200000)⟩, ⟨126, true, (11049/62500)⟩, ⟨29, true, (10933/100000)⟩, ⟨24, true, (42253/200000)⟩, ⟨56, true, (85841/500000)⟩, ⟨357, false, (1763/3125)⟩, ⟨349, true, (403227/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 32, 75, 64, 22], ⟨129, true, (2433/25000)⟩⟩, ⟨.polynomial 9, [85, 38, 76, 56, 25], ⟨139, true, (117069/1000000)⟩⟩, ⟨.polynomial 10, [66, 39, 1, 40, 19], ⟨189, true, (114567/1000000)⟩⟩, ⟨.polynomial 11, [58, 37, 55, 41, 12], ⟨157, true, (121291/1000000)⟩⟩, ⟨.polynomial 12, [70, 42, 68, 48, 20], ⟨148, true, (182881/1000000)⟩⟩, ⟨.polynomial 13, [71, 40, 65, 49, 21], ⟨489, true, (110539/1000000)⟩⟩, ⟨.polynomial 14, [71, 40, 67, 44, 20], ⟨578, true, (16781/125000)⟩⟩, ⟨.polynomial 15, [68, 4, 67, 41, 21], ⟨789, true, (583/5000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (583/5000)⟩, ⟨578, true, (16781/125000)⟩, ⟨489, true, (110539/1000000)⟩, ⟨148, true, (182881/1000000)⟩, ⟨157, true, (121291/1000000)⟩, ⟨189, true, (114567/1000000)⟩, ⟨139, true, (117069/1000000)⟩, ⟨129, true, (2433/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 0, 68, 56, 16], ⟨279, true, (74881/500000)⟩⟩, ⟨.polynomial 17, [42, 94, 57, 88, 7, 87, 32], ⟨137, true, (134857/1000000)⟩⟩, ⟨.polynomial 18, [2, 95, 57, 88, 58, 87, 33], ⟨378, true, (185503/1000000)⟩⟩, ⟨.polynomial 19, [3, 16, 41, 89, 42, 88, 34], ⟨678, true, (2929/25000)⟩⟩, ⟨.polynomial 20, [1, 87, 4, 96, 60, 88, 20], ⟨17, true, (58417/500000)⟩⟩, ⟨.polynomial 21, [97, 80, 66, 17, 96, 81, 34], ⟨16, true, (454/3125)⟩⟩, ⟨.polynomial 22, [73, 103, 94, 87, 99, 81, 43], ⟨256, true, (97369/1000000)⟩⟩, ⟨.polynomial 23, [74, 79, 61, 86, 70, 81, 27], ⟨258, true, (288271/1000000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (288271/1000000)⟩, ⟨256, true, (97369/1000000)⟩, ⟨16, true, (454/3125)⟩, ⟨17, true, (58417/500000)⟩, ⟨678, true, (2929/25000)⟩, ⟨378, true, (185503/1000000)⟩, ⟨137, true, (134857/1000000)⟩, ⟨279, true, (74881/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 76, 9, 19, 93, 7, 31], ⟨78, true, (17221/100000)⟩⟩, ⟨.polynomial 25, [21, 70, 84, 101, 106, 75, 37], ⟨46, true, (144731/1000000)⟩⟩, ⟨.polynomial 26, [98, 8, 63, 102, 96, 76, 29], ⟨47, true, (569/5000)⟩⟩, ⟨.polynomial 27, [86, 70, 81, 77, 85, 72, 39], ⟨468, true, (154317/1000000)⟩⟩, ⟨.polynomial 28, [5, 71, 82, 75, 4, 73, 40], ⟨568, true, (159719/1000000)⟩⟩, ⟨.polynomial 29, [18, 94, 81, 74, 20, 70, 35], ⟨369, true, (101789/1000000)⟩⟩, ⟨.polynomial 30, [56, 92, 83, 20, 86, 70, 30], ⟨127, true, (94997/500000)⟩⟩, ⟨.polynomial 31, [57, 30, 63, 21, 18, 71, 31], ⟨147, true, (10089/100000)⟩⟩]
def state3 : List Endpoint := [⟨147, true, (10089/100000)⟩, ⟨127, true, (94997/500000)⟩, ⟨369, true, (101789/1000000)⟩, ⟨568, true, (159719/1000000)⟩, ⟨468, true, (154317/1000000)⟩, ⟨47, true, (569/5000)⟩, ⟨46, true, (144731/1000000)⟩, ⟨78, true, (17221/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [114, 17, 88, 102, 111, 20, 46], ⟨257, true, (73709/500000)⟩⟩, ⟨.polynomial 33, [110, 59, 103, 76, 107, 63, 47], ⟨357, true, (216607/1000000)⟩⟩, ⟨.polynomial 33, [111, 60, 104, 77, 108, 64, 32], ⟨18, true, (231/800)⟩⟩, ⟨.polynomial 34, [99, 24, 75, 91, 97, 61, 36], ⟨279, true, (187117/1000000)⟩⟩, ⟨.polynomial 35, [85, 25, 76, 23, 35, 62, 37], ⟨479, true, (121321/1000000)⟩⟩, ⟨.polynomial 36, [3, 26, 77, 67, 83, 63, 38], ⟨579, true, (120949/1000000)⟩⟩, ⟨.polynomial 37, [114, 22, 3, 78, 111, 63, 39], ⟨79, true, (130393/1000000)⟩⟩, ⟨.polynomial 38, [114, 13, 31], ⟨34, true, (90837/250000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (90837/250000)⟩, ⟨79, true, (130393/1000000)⟩, ⟨579, true, (120949/1000000)⟩, ⟨479, true, (121321/1000000)⟩, ⟨279, true, (187117/1000000)⟩, ⟨18, true, (231/800)⟩, ⟨357, true, (216607/1000000)⟩, ⟨257, true, (73709/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (90837/250000)⟩, ⟨79, true, (130393/1000000)⟩, ⟨579, true, (120949/1000000)⟩, ⟨479, true, (121321/1000000)⟩, ⟨279, true, (187117/1000000)⟩, ⟨357, true, (216607/1000000)⟩, ⟨257, true, (73709/500000)⟩, ⟨147, true, (10089/100000)⟩, ⟨127, true, (94997/500000)⟩, ⟨369, true, (101789/1000000)⟩, ⟨568, true, (159719/1000000)⟩, ⟨468, true, (154317/1000000)⟩, ⟨47, true, (569/5000)⟩, ⟨46, true, (144731/1000000)⟩, ⟨78, true, (17221/100000)⟩, ⟨256, true, (97369/1000000)⟩, ⟨16, true, (454/3125)⟩, ⟨17, true, (58417/500000)⟩, ⟨678, true, (2929/25000)⟩, ⟨378, true, (185503/1000000)⟩, ⟨137, true, (134857/1000000)⟩, ⟨789, true, (583/5000)⟩, ⟨489, true, (110539/1000000)⟩, ⟨148, true, (182881/1000000)⟩, ⟨157, true, (121291/1000000)⟩, ⟨189, true, (114567/1000000)⟩, ⟨139, true, (117069/1000000)⟩, ⟨129, true, (2433/25000)⟩, ⟨358, true, (21161/200000)⟩, ⟨126, true, (11049/62500)⟩, ⟨29, true, (10933/100000)⟩, ⟨24, true, (42253/200000)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨138, false, (40901181299/62500000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨248, false, (40366485957/62500000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨37, false, (160921993729/250000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨347, true, (54306861483/250000000000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266864069217/500000000000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (166818550521/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3519389609/20000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 65, 66, 69, 70, 73, 74, 75, 76, 78, 80, 82, 85, 87, 89, 90, 91, 92, 94, 96, 99, 100, 101, 103, 105, 106, 107, 109, 110, 112, 113, 114, 115, 117, 119, 120, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [83, 16, 63], ⟨13, true, (4141/12500)⟩⟩, ⟨.polynomial 40, [13, 18, 8], ⟨14, true, (82881/250000)⟩⟩, ⟨.polynomial 41, [14, 3, 5], ⟨49, true, (182757/500000)⟩⟩, ⟨.polynomial 42, [82, 20, 27], ⟨15, true, (2649/8000)⟩⟩, ⟨.polynomial 43, [83, 5, 6], ⟨59, true, (172171/500000)⟩⟩, ⟨.polynomial 44, [22, 19, 58], ⟨18, true, (95511/250000)⟩⟩, ⟨.polynomial 45, [20, 7, 27], ⟨89, true, (419203/1000000)⟩⟩, ⟨.polynomial 46, [82, 36, 70], ⟨123, true, (11337/31250)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (11337/31250)⟩, ⟨89, true, (419203/1000000)⟩, ⟨18, true, (95511/250000)⟩, ⟨59, true, (172171/500000)⟩, ⟨15, true, (2649/8000)⟩, ⟨49, true, (182757/500000)⟩, ⟨14, true, (82881/250000)⟩, ⟨13, true, (4141/12500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [79, 77, 19], ⟨248, true, (340317/1000000)⟩⟩, ⟨.polynomial 48, [24, 78, 19], ⟨258, true, (43761/125000)⟩⟩, ⟨.polynomial 49, [16, 14, 12], ⟨259, true, (113871/250000)⟩⟩, ⟨.polynomial 50, [40, 48, 80], ⟨168, false, (557883/1000000)⟩⟩, ⟨.polynomial 51, [20, 49, 65], ⟨278, false, (544673/1000000)⟩⟩, ⟨.polynomial 52, [78, 74, 16], ⟨349, true, (107887/250000)⟩⟩, ⟨.polynomial 53, [19, 75, 16], ⟨359, true, (107639/250000)⟩⟩, ⟨.polynomial 54, [35, 34, 68], ⟨138, true, (5167/12500)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (5167/12500)⟩, ⟨359, true, (107639/250000)⟩, ⟨349, true, (107887/250000)⟩, ⟨278, false, (544673/1000000)⟩, ⟨168, false, (557883/1000000)⟩, ⟨259, true, (113871/250000)⟩, ⟨258, true, (43761/125000)⟩, ⟨248, true, (340317/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [72, 19, 67], ⟨469, true, (307321/1000000)⟩⟩, ⟨.polynomial 56, [35, 68, 38], ⟨689, true, (8169/25000)⟩⟩, ⟨.polynomial 57, [17, 67], ⟨17, true, (122833/1000000)⟩⟩, ⟨.polynomial 58, [4, 51], ⟨589, true, (157751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [70, 83, 36, 103, 20, 86], ⟨346, true, (12677/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [71, 84, 37, 104, 102, 5], ⟨368, true, (97981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [72, 85, 38, 105, 102, 89, 82], ⟨456, true, (26569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 86, 39, 106, 101, 51, 78], ⟨568, true, (2598/15625)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (2598/15625)⟩, ⟨456, true, (26569/200000)⟩, ⟨368, true, (97981/1000000)⟩, ⟨346, true, (12677/100000)⟩, ⟨589, true, (157751/1000000)⟩, ⟨17, true, (122833/1000000)⟩, ⟨689, true, (8169/25000)⟩, ⟨469, true, (307321/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [72, 2, 100, 107, 20, 88, 79], ⟨156, true, (71471/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [73, 3, 101, 108, 102, 51, 50], ⟨169, true, (50899/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [73, 33, 7, 38, 113, 97, 55], ⟨267, true, (52839/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 34, 8, 39, 22, 85, 81], ⟨579, true, (126717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 52, 9, 107, 59, 101, 100], ⟨247, true, (7333/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 53, 10, 108, 29, 96, 95], ⟨347, true, (4549/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [75, 2, 31, 109, 115, 20, 98], ⟨278, true, (175917/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 3, 32, 110, 44, 8, 14], ⟨467, true, (39957/250000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (39957/250000)⟩, ⟨278, true, (175917/500000)⟩, ⟨347, true, (4549/20000)⟩, ⟨247, true, (7333/31250)⟩, ⟨579, true, (126717/1000000)⟩, ⟨267, true, (52839/500000)⟩, ⟨169, true, (50899/500000)⟩, ⟨156, true, (71471/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [77, 4, 33, 111, 108, 8, 14], ⟨678, true, (140619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [77, 86, 47, 14, 113, 93, 92], ⟨457, true, (110853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 13, 105, 109, 123, 118, 114], ⟨56, true, (57567/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 14, 106, 110, 121, 117, 47], ⟨67, true, (122339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [79, 15, 107, 111, 42, 41, 2], ⟨567, true, (2077/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [79, 100, 66, 112, 110, 104, 97], ⟨456, true, (831/6250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [80, 101, 67, 113, 28, 66, 93], ⟨568, true, (843/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 102, 68, 114, 43, 100, 91], ⟨679, true, (106319/1000000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (106319/1000000)⟩, ⟨568, true, (843/5000)⟩, ⟨456, true, (831/6250)⟩, ⟨567, true, (2077/15625)⟩, ⟨67, true, (122339/1000000)⟩, ⟨56, true, (57567/250000)⟩, ⟨457, true, (110853/1000000)⟩, ⟨678, true, (140619/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨679, true, (106319/1000000)⟩, ⟨568, true, (843/5000)⟩, ⟨456, true, (831/6250)⟩, ⟨567, true, (2077/15625)⟩, ⟨67, true, (122339/1000000)⟩, ⟨56, true, (57567/250000)⟩, ⟨678, true, (140619/1000000)⟩, ⟨467, true, (39957/250000)⟩, ⟨278, true, (175917/500000)⟩, ⟨347, true, (4549/20000)⟩, ⟨247, true, (7333/31250)⟩, ⟨267, true, (52839/500000)⟩, ⟨169, true, (50899/500000)⟩, ⟨156, true, (71471/200000)⟩, ⟨368, true, (97981/1000000)⟩, ⟨589, true, (157751/1000000)⟩, ⟨138, true, (5167/12500)⟩, ⟨359, true, (107639/250000)⟩, ⟨349, true, (107887/250000)⟩, ⟨278, false, (544673/1000000)⟩, ⟨168, false, (557883/1000000)⟩, ⟨259, true, (113871/250000)⟩, ⟨248, true, (340317/1000000)⟩, ⟨123, true, (11337/31250)⟩, ⟨89, true, (419203/1000000)⟩, ⟨18, true, (95511/250000)⟩, ⟨49, true, (182757/500000)⟩, ⟨14, true, (82881/250000)⟩, ⟨13, true, (4141/12500)⟩, ⟨279, true, (187117/1000000)⟩, ⟨357, true, (216607/1000000)⟩, ⟨257, true, (73709/500000)⟩, ⟨127, true, (94997/500000)⟩, ⟨369, true, (101789/1000000)⟩, ⟨468, true, (154317/1000000)⟩, ⟨78, true, (17221/100000)⟩, ⟨256, true, (97369/1000000)⟩, ⟨137, true, (134857/1000000)⟩, ⟨489, true, (110539/1000000)⟩, ⟨148, true, (182881/1000000)⟩, ⟨189, true, (114567/1000000)⟩, ⟨129, true, (2433/25000)⟩, ⟨29, true, (10933/100000)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨138, false, (40901181299/62500000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨248, false, (40366485957/62500000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 18, 20, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 37, 38, 39, 44, 45, 46, 48, 49, 51, 54, 55, 60, 62, 63, 65, 67, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 123, 124, 125, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [51, 34, 75, 77, 89, 27, 25], ⟨16, true, (84483/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [52, 35, 76, 78, 43, 27, 25], ⟨69, true, (95419/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 8,9, true⟩, [53, 36, 77, 79, 49, 40], ⟨689, false, (152013/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [51, 65, 11, 35, 82, 19], ⟨378, true, (37233/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [52, 66, 12, 36, 82, 71, 70], ⟨457, true, (58129/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,9, false⟩, [53, 67, 13, 37, 26, 68, 20], ⟨579, true, (74297/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, false⟩, [54, 68, 14, 38, 80, 46], ⟨789, true, (63341/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [26, 13, 82, 18, 36, 81], ⟨269, true, (166599/1000000)⟩⟩]
def state10 : List Endpoint := [⟨269, true, (166599/1000000)⟩, ⟨789, true, (63341/500000)⟩, ⟨579, true, (74297/500000)⟩, ⟨457, true, (58129/500000)⟩, ⟨378, true, (37233/200000)⟩, ⟨689, false, (152013/250000)⟩, ⟨69, true, (95419/500000)⟩, ⟨16, true, (84483/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 2, 76, 38, 78, 21, 20], ⟨167, true, (128313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [53, 71, 5, 46, 81, 48], ⟨147, true, (113353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,9, false⟩, [54, 72, 6, 47, 28, 75, 48], ⟨479, true, (5789/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [55, 73, 7, 48, 82, 75], ⟨157, true, (28163/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [56, 74, 8, 49, 29, 75, 27], ⟨579, true, (154313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 6, 81, 9, 41, 38, 95], ⟨17, true, (181041/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [57, 7, 82, 10, 37, 90, 55], ⟨127, true, (234813/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [35, 21, 77, 6, 104, 103, 102], ⟨27, true, (135779/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (135779/1000000)⟩, ⟨127, true, (234813/1000000)⟩, ⟨17, true, (181041/1000000)⟩, ⟨579, true, (154313/1000000)⟩, ⟨157, true, (28163/200000)⟩, ⟨479, true, (5789/40000)⟩, ⟨147, true, (113353/1000000)⟩, ⟨167, true, (128313/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [27, 7], ⟨128, true, (740841/1000000)⟩⟩, ⟨.polynomial 60, [28, 17], ⟨289, true, (718847/1000000)⟩⟩, ⟨.polynomial 61, [103, 17, 88], ⟨13, true, (177483/500000)⟩⟩, ⟨.polynomial 62, [104, 23, 88], ⟨37, true, (308339/1000000)⟩⟩, ⟨.polynomial 63, [105, 101, 34], ⟨38, true, (283981/1000000)⟩⟩, ⟨.polynomial 64, [106, 19, 54], ⟨39, true, (385627/1000000)⟩⟩, ⟨.polynomial 65, [105, 8, 10], ⟨15, true, (51857/125000)⟩⟩, ⟨.polynomial 66, [9, 58, 85], ⟨18, true, (446251/1000000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (446251/1000000)⟩, ⟨15, true, (51857/125000)⟩, ⟨39, true, (385627/1000000)⟩, ⟨38, true, (283981/1000000)⟩, ⟨37, true, (308339/1000000)⟩, ⟨13, true, (177483/500000)⟩, ⟨289, true, (718847/1000000)⟩, ⟨128, true, (740841/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [104, 35, 93], ⟨237, true, (145839/500000)⟩⟩, ⟨.polynomial 68, [105, 17, 58], ⟨239, true, (90347/250000)⟩⟩, ⟨.polynomial 69, [36, 55, 15], ⟨249, true, (283249/500000)⟩⟩, ⟨.polynomial 70, [58, 12, 15], ⟨125, true, (261523/500000)⟩⟩, ⟨.polynomial 71, [64, 103, 29], ⟨258, true, (358969/1000000)⟩⟩, ⟨.polynomial 72, [60, 58, 16], ⟨259, true, (30553/62500)⟩⟩, ⟨.polynomial 73, [78, 15, 92], ⟨278, false, (249927/500000)⟩⟩, ⟨.polynomial 0, [40, 99, 20], ⟨349, true, (18607/40000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (18607/40000)⟩, ⟨278, false, (249927/500000)⟩, ⟨259, true, (30553/62500)⟩, ⟨258, true, (358969/1000000)⟩, ⟨125, true, (261523/500000)⟩, ⟨249, true, (283249/500000)⟩, ⟨239, true, (90347/250000)⟩, ⟨237, true, (145839/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨349, true, (18607/40000)⟩, ⟨278, false, (249927/500000)⟩, ⟨259, true, (30553/62500)⟩, ⟨258, true, (358969/1000000)⟩, ⟨125, true, (261523/500000)⟩, ⟨249, true, (283249/500000)⟩, ⟨239, true, (90347/250000)⟩, ⟨237, true, (145839/500000)⟩, ⟨18, true, (446251/1000000)⟩, ⟨15, true, (51857/125000)⟩, ⟨39, true, (385627/1000000)⟩, ⟨38, true, (283981/1000000)⟩, ⟨37, true, (308339/1000000)⟩, ⟨13, true, (177483/500000)⟩, ⟨289, true, (718847/1000000)⟩, ⟨128, true, (740841/1000000)⟩, ⟨27, true, (135779/1000000)⟩, ⟨127, true, (234813/1000000)⟩, ⟨17, true, (181041/1000000)⟩, ⟨579, true, (154313/1000000)⟩, ⟨147, true, (113353/1000000)⟩, ⟨167, true, (128313/1000000)⟩, ⟨789, true, (63341/500000)⟩, ⟨457, true, (58129/500000)⟩, ⟨378, true, (37233/200000)⟩, ⟨689, false, (152013/250000)⟩, ⟨16, true, (84483/500000)⟩, ⟨679, true, (106319/1000000)⟩, ⟨456, true, (831/6250)⟩, ⟨567, true, (2077/15625)⟩, ⟨56, true, (57567/250000)⟩, ⟨678, true, (140619/1000000)⟩, ⟨467, true, (39957/250000)⟩, ⟨278, true, (175917/500000)⟩, ⟨247, true, (7333/31250)⟩, ⟨267, true, (52839/500000)⟩, ⟨169, true, (50899/500000)⟩, ⟨589, true, (157751/1000000)⟩, ⟨248, true, (340317/1000000)⟩, ⟨137, true, (134857/1000000)⟩, ⟨189, true, (114567/1000000)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨138, false, (40901181299/62500000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨134, false, (218693876937/250000000000)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (54824151869/100000000000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40, 42, 43, 44, 47, 54, 69, 72, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [39, 24, 59], ⟨138, true, (207011/500000)⟩⟩, ⟨.polynomial 75, [25, 66, 23], ⟨389, true, (405847/1000000)⟩⟩, ⟨.polynomial 76, [22, 34, 23], ⟨146, true, (200747/500000)⟩⟩, ⟨.polynomial 77, [32, 22, 30], ⟨569, true, (9839/25000)⟩⟩, ⟨.polynomial 78, [25, 63, 35], ⟨168, true, (90483/250000)⟩⟩, ⟨.polynomial 79, [36, 32, 27], ⟨689, true, (18681/50000)⟩⟩, ⟨.polynomial 80, [90, 9, 88, 10, 52], ⟨25, true, (216649/1000000)⟩⟩, ⟨.polynomial 81, [24, 78, 22, 42, 8], ⟨126, true, (100157/500000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (100157/500000)⟩, ⟨25, true, (216649/1000000)⟩, ⟨689, true, (18681/50000)⟩, ⟨168, true, (90483/250000)⟩, ⟨569, true, (9839/25000)⟩, ⟨146, true, (200747/500000)⟩, ⟨389, true, (405847/1000000)⟩, ⟨138, true, (207011/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [88, 7, 19, 75, 65], ⟨368, true, (98779/1000000)⟩⟩, ⟨.polynomial 8, [93, 49, 86, 24, 61], ⟨129, true, (5289/50000)⟩⟩, ⟨.polynomial 9, [23, 70, 87, 78, 64], ⟨139, true, (127819/1000000)⟩⟩, ⟨.polynomial 83, [15, 70, 28, 72, 57], ⟨157, true, (145373/1000000)⟩⟩, ⟨.polynomial 10, [27, 72, 2, 73, 60], ⟨189, true, (123001/1000000)⟩⟩, ⟨.polynomial 12, [51, 74, 28, 76, 60], ⟨148, true, (211067/1000000)⟩⟩, ⟨.polynomial 13, [52, 51, 28, 77, 61], ⟨489, true, (147247/1000000)⟩⟩, ⟨.polynomial 14, [18, 74, 48, 76, 61], ⟨578, true, (10631/62500)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (10631/62500)⟩, ⟨489, true, (147247/1000000)⟩, ⟨148, true, (211067/1000000)⟩, ⟨189, true, (123001/1000000)⟩, ⟨157, true, (145373/1000000)⟩, ⟨139, true, (127819/1000000)⟩, ⟨129, true, (5289/50000)⟩, ⟨368, true, (98779/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 15, [49, 3, 30, 75, 62], ⟨789, true, (133059/1000000)⟩⟩, ⟨.polynomial 84, [3, 10, 32, 96, 55, 26, 66], ⟨58, true, (363827/1000000)⟩⟩, ⟨.polynomial 17, [76, 99, 83, 27, 7, 96, 71], ⟨137, true, (38901/250000)⟩⟩, ⟨.polynomial 18, [2, 100, 17, 97, 84, 1, 72], ⟨378, true, (221673/1000000)⟩⟩, ⟨.polynomial 19, [3, 50, 14, 98, 47, 2, 73], ⟨678, true, (79179/500000)⟩⟩, ⟨.polynomial 85, [82, 37, 36, 99, 24, 39, 69], ⟨78, true, (213131/1000000)⟩⟩, ⟨.polynomial 86, [92, 14, 86, 97, 90, 94, 66], ⟨256, true, (12561/125000)⟩⟩, ⟨.polynomial 87, [92, 94, 20, 97, 90, 61, 69], ⟨346, true, (7159/50000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (7159/50000)⟩, ⟨256, true, (12561/125000)⟩, ⟨78, true, (213131/1000000)⟩, ⟨678, true, (79179/500000)⟩, ⟨378, true, (221673/1000000)⟩, ⟨137, true, (38901/250000)⟩, ⟨58, true, (363827/1000000)⟩, ⟨789, true, (133059/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [96, 23, 95, 93, 62, 91, 74], ⟨468, true, (91051/500000)⟩⟩, ⟨.polynomial 29, [12, 100, 39, 92, 15, 16, 71], ⟨369, true, (107217/1000000)⟩⟩, ⟨.polynomial 88, [105, 91, 49, 36, 104, 26, 69], ⟨47, true, (69737/500000)⟩⟩, ⟨.polynomial 89, [111, 2, 35, 99, 109, 24, 73], ⟨46, true, (25743/125000)⟩⟩, ⟨.polynomial 32, [112, 12, 43, 106, 110, 16, 80], ⟨257, true, (166577/1000000)⟩⟩, ⟨.polynomial 90, [15, 0, 44, 52, 67, 17, 78], ⟨578, true, (97493/500000)⟩⟩, ⟨.polynomial 91, [68, 88, 15, 47, 35, 89, 75], ⟨147, true, (135687/1000000)⟩⟩, ⟨.polynomial 92, [24, 90, 109, 46, 47, 92, 83], ⟨257, true, (34703/200000)⟩⟩]
def state17 : List Endpoint := [⟨257, true, (34703/200000)⟩, ⟨147, true, (135687/1000000)⟩, ⟨578, true, (97493/500000)⟩, ⟨257, true, (166577/1000000)⟩, ⟨46, true, (25743/125000)⟩, ⟨47, true, (69737/500000)⟩, ⟨369, true, (107217/1000000)⟩, ⟨468, true, (91051/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [44, 19, 97, 40, 42, 91, 74], ⟨79, true, (44043/250000)⟩⟩, ⟨.polynomial 34, [40, 20, 98, 48, 39, 92, 75], ⟨279, true, (10573/50000)⟩⟩, ⟨.polynomial 94, [68, 21, 0, 20, 39, 93, 80], ⟨479, true, (38113/250000)⟩⟩, ⟨.polynomial 95, [3, 22, 1, 96, 37, 94, 81], ⟨579, true, (9919/62500)⟩⟩, ⟨.polynomial 96, [109, 31, 100, 107, 40, 11, 85], ⟨568, true, (48931/250000)⟩⟩, ⟨.polynomial 97, [96, 33, 7, 73, 98, 64, 62], ⟨157, true, (36553/250000)⟩⟩, ⟨.polynomial 38, [118, 10, 14], ⟨34, true, (110531/250000)⟩⟩, ⟨.polynomial 98, [119, 115, 30], ⟨38, true, (284779/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (284779/1000000)⟩, ⟨34, true, (110531/250000)⟩, ⟨157, true, (36553/250000)⟩, ⟨568, true, (48931/250000)⟩, ⟨579, true, (9919/62500)⟩, ⟨479, true, (38113/250000)⟩, ⟨279, true, (10573/50000)⟩, ⟨79, true, (44043/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨38, true, (284779/1000000)⟩, ⟨34, true, (110531/250000)⟩, ⟨157, true, (36553/250000)⟩, ⟨568, true, (48931/250000)⟩, ⟨579, true, (9919/62500)⟩, ⟨479, true, (38113/250000)⟩, ⟨279, true, (10573/50000)⟩, ⟨79, true, (44043/250000)⟩, ⟨257, true, (34703/200000)⟩, ⟨147, true, (135687/1000000)⟩, ⟨46, true, (25743/125000)⟩, ⟨47, true, (69737/500000)⟩, ⟨369, true, (107217/1000000)⟩, ⟨468, true, (91051/500000)⟩, ⟨346, true, (7159/50000)⟩, ⟨256, true, (12561/125000)⟩, ⟨78, true, (213131/1000000)⟩, ⟨678, true, (79179/500000)⟩, ⟨378, true, (221673/1000000)⟩, ⟨137, true, (38901/250000)⟩, ⟨489, true, (147247/1000000)⟩, ⟨148, true, (211067/1000000)⟩, ⟨189, true, (123001/1000000)⟩, ⟨139, true, (127819/1000000)⟩, ⟨129, true, (5289/50000)⟩, ⟨126, true, (100157/500000)⟩, ⟨278, false, (249927/500000)⟩, ⟨37, true, (308339/1000000)⟩, ⟨289, true, (718847/1000000)⟩, ⟨128, true, (740841/1000000)⟩, ⟨27, true, (135779/1000000)⟩, ⟨127, true, (234813/1000000)⟩, ⟨17, true, (181041/1000000)⟩, ⟨167, true, (128313/1000000)⟩, ⟨16, true, (84483/500000)⟩, ⟨679, true, (106319/1000000)⟩, ⟨456, true, (831/6250)⟩, ⟨567, true, (2077/15625)⟩, ⟨467, true, (39957/250000)⟩, ⟨247, true, (7333/31250)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨138, false, (40901181299/62500000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨123, false, (821453331/1250000000)⟩, ⟨234, false, (1024221579/1562500000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨15, false, (4107262881/6250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (66555943619/125000000000)⟩, ⟨345, true, (15773/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 30, 32, 41, 52, 54, 55, 56, 57, 58, 61, 66, 67, 68, 69, 72, 74, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [75, 32, 2], ⟨15, true, (420253/1000000)⟩⟩, ⟨.polynomial 44, [33, 17, 58], ⟨18, true, (121793/250000)⟩⟩, ⟨.polynomial 46, [74, 27, 67], ⟨123, true, (193157/500000)⟩⟩, ⟨.polynomial 47, [72, 71, 16], ⟨248, true, (184051/500000)⟩⟩, ⟨.polynomial 99, [43, 10, 9], ⟨249, true, (74821/125000)⟩⟩, ⟨.polynomial 48, [20, 73, 8], ⟨258, true, (97303/250000)⟩⟩, ⟨.polynomial 54, [25, 24, 63], ⟨138, true, (470277/1000000)⟩⟩, ⟨.polynomial 55, [45, 12, 42], ⟨469, true, (418599/1000000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (418599/1000000)⟩, ⟨138, true, (470277/1000000)⟩, ⟨258, true, (97303/250000)⟩, ⟨249, true, (74821/125000)⟩, ⟨248, true, (184051/500000)⟩, ⟨123, true, (193157/500000)⟩, ⟨18, true, (121793/250000)⟩, ⟨15, true, (420253/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [10, 45, 41], ⟨156, true, (407453/1000000)⟩⟩, ⟨.polynomial 101, [42, 66, 26], ⟨168, true, (379671/1000000)⟩⟩, ⟨.polynomial 102, [6, 36], ⟨478, true, (188241/1000000)⟩⟩, ⟨.polynomial 103, [10], ⟨13, true, (420253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [67, 77, 46, 89, 12, 5], ⟨368, true, (106853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 0, 86, 90, 87, 36, 35], ⟨169, true, (13187/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [67, 23, 46, 25, 94, 83, 39], ⟨267, true, (56451/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [68, 24, 47, 26, 94, 11, 44], ⟨278, true, (3861/10000)⟩⟩]
def state20 : List Endpoint := [⟨278, true, (3861/10000)⟩, ⟨267, true, (56451/500000)⟩, ⟨169, true, (13187/125000)⟩, ⟨368, true, (106853/1000000)⟩, ⟨13, true, (420253/1000000)⟩, ⟨478, true, (188241/1000000)⟩, ⟨168, true, (379671/1000000)⟩, ⟨156, true, (407453/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [69, 25, 48, 27, 89, 29, 6], ⟨678, true, (83807/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 19, 49, 92, 18, 84, 83], ⟨347, true, (25397/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 22, 25, 93, 28, 54, 10], ⟨467, true, (5969/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 33, 88, 91, 49, 46, 30], ⟨67, true, (32157/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 85, 45, 92, 26, 83, 76], ⟨679, true, (27441/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [65, 11, 89, 46, 17, 42], ⟨468, true, (192573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,8, true⟩, [66, 12, 90, 47, 16, 81], ⟨568, true, (5321/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [67, 80, 7, 54, 67], ⟨127, false, (348567/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, false, (348567/1000000)⟩, ⟨568, true, (5321/25000)⟩, ⟨468, true, (192573/1000000)⟩, ⟨679, true, (27441/250000)⟩, ⟨67, true, (32157/200000)⟩, ⟨467, true, (5969/31250)⟩, ⟨347, true, (25397/100000)⟩, ⟨678, true, (83807/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨127, false, (348567/1000000)⟩, ⟨568, true, (5321/25000)⟩, ⟨468, true, (192573/1000000)⟩, ⟨679, true, (27441/250000)⟩, ⟨67, true, (32157/200000)⟩, ⟨467, true, (5969/31250)⟩, ⟨347, true, (25397/100000)⟩, ⟨678, true, (83807/500000)⟩, ⟨278, true, (3861/10000)⟩, ⟨267, true, (56451/500000)⟩, ⟨169, true, (13187/125000)⟩, ⟨13, true, (420253/1000000)⟩, ⟨478, true, (188241/1000000)⟩, ⟨168, true, (379671/1000000)⟩, ⟨156, true, (407453/1000000)⟩, ⟨138, true, (470277/1000000)⟩, ⟨249, true, (74821/125000)⟩, ⟨123, true, (193157/500000)⟩, ⟨18, true, (121793/250000)⟩, ⟨279, true, (10573/50000)⟩, ⟨257, true, (34703/200000)⟩, ⟨369, true, (107217/1000000)⟩, ⟨256, true, (12561/125000)⟩, ⟨78, true, (213131/1000000)⟩, ⟨137, true, (38901/250000)⟩, ⟨489, true, (147247/1000000)⟩, ⟨189, true, (123001/1000000)⟩, ⟨129, true, (5289/50000)⟩, ⟨278, false, (249927/500000)⟩, ⟨289, true, (718847/1000000)⟩, ⟨128, true, (740841/1000000)⟩, ⟨127, true, (234813/1000000)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨138, false, (40901181299/62500000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨38, false, (60298075479/125000000000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62589024587/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11141211231/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 21, 22, 30, 32, 36, 39, 40, 43, 44, 46, 48, 50, 52, 53, 55, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [36, 46, 8, 31, 27, 35], ⟨279, false, (159861/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,1, false⟩, [37, 47, 9, 32, 18, 34], ⟨137, false, (232197/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [38, 48, 10, 33, 60, 17], ⟨378, true, (22983/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [39, 49, 11, 34, 60, 54, 53], ⟨457, true, (11759/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [40, 50, 12, 35, 20, 53, 29], ⟨479, true, (165197/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 1,8, false⟩, [41, 51, 13, 36, 41], ⟨178, false, (103377/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, false⟩, [42, 52, 14, 37, 35, 32], ⟨789, true, (138151/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [35, 14, 62, 16, 38, 37], ⟨126, true, (211021/1000000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (211021/1000000)⟩, ⟨789, true, (138151/1000000)⟩, ⟨178, false, (103377/500000)⟩, ⟨479, true, (165197/1000000)⟩, ⟨457, true, (11759/100000)⟩, ⟨378, true, (22983/100000)⟩, ⟨137, false, (232197/1000000)⟩, ⟨279, false, (159861/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [36, 15, 63, 17, 27, 37], ⟨269, true, (50427/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,7, false⟩, [37, 16, 64, 18, 9, 55], ⟨167, false, (91989/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,8, false⟩, [38, 17, 65, 19, 46, 4], ⟨168, false, (525199/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, true⟩, [44, 57, 8, 35, 55, 54], ⟨37, false, (104443/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [44, 5, 64, 9, 23, 30, 73], ⟨17, true, (27413/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [45, 6, 65, 10, 30, 43, 40], ⟨127, true, (256689/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [46, 7, 66, 11, 68, 27, 24], ⟨167, true, (138561/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,1, false⟩, [4, 22, 61, 0, 29, 63], ⟨157, true, (38171/250000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (38171/250000)⟩, ⟨167, true, (138561/1000000)⟩, ⟨127, true, (256689/1000000)⟩, ⟨17, true, (27413/125000)⟩, ⟨37, false, (104443/200000)⟩, ⟨168, false, (525199/1000000)⟩, ⟨167, false, (91989/500000)⟩, ⟨269, true, (50427/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [25, 1], ⟨128, true, (758313/1000000)⟩⟩, ⟨.polynomial 62, [81, 21, 70], ⟨37, true, (69357/200000)⟩⟩, ⟨.polynomial 65, [80, 5, 2], ⟨15, true, (116247/250000)⟩⟩, ⟨.polynomial 66, [6, 42, 65], ⟨18, true, (105087/200000)⟩⟩, ⟨.polynomial 104, [79, 12, 74], ⟨123, true, (397021/1000000)⟩⟩, ⟨.polynomial 67, [80, 30, 74], ⟨237, true, (149451/500000)⟩⟩, ⟨.polynomial 68, [81, 13, 43], ⟨239, true, (16077/40000)⟩⟩, ⟨.polynomial 105, [79, 78, 25], ⟨248, true, (378573/1000000)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (378573/1000000)⟩, ⟨239, true, (16077/40000)⟩, ⟨237, true, (149451/500000)⟩, ⟨123, true, (397021/1000000)⟩, ⟨18, true, (105087/200000)⟩, ⟨15, true, (116247/250000)⟩, ⟨37, true, (69357/200000)⟩, ⟨128, true, (758313/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [44, 10, 8], ⟨125, true, (72861/125000)⟩⟩, ⟨.polynomial 71, [47, 80, 26], ⟨258, true, (50791/125000)⟩⟩, ⟨.polynomial 106, [62, 18, 81], ⟨168, false, (261823/500000)⟩⟩, ⟨.polynomial 73, [63, 13, 73], ⟨278, false, (238989/500000)⟩⟩, ⟨.polynomial 107, [0, 37, 83], ⟨678, false, (68019/250000)⟩⟩, ⟨.polynomial 108, [37, 48, 22], ⟨289, true, (735711/1000000)⟩⟩, ⟨.polynomial 0, [36, 82, 25], ⟨349, true, (512167/1000000)⟩⟩, ⟨.polynomial 75, [28, 83, 24], ⟨389, true, (460981/1000000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (460981/1000000)⟩, ⟨349, true, (512167/1000000)⟩, ⟨289, true, (735711/1000000)⟩, ⟨678, false, (68019/250000)⟩, ⟨278, false, (238989/500000)⟩, ⟨168, false, (261823/500000)⟩, ⟨258, true, (50791/125000)⟩, ⟨125, true, (72861/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨389, true, (460981/1000000)⟩, ⟨349, true, (512167/1000000)⟩, ⟨289, true, (735711/1000000)⟩, ⟨678, false, (68019/250000)⟩, ⟨278, false, (238989/500000)⟩, ⟨168, false, (261823/500000)⟩, ⟨258, true, (50791/125000)⟩, ⟨125, true, (72861/125000)⟩, ⟨248, true, (378573/1000000)⟩, ⟨239, true, (16077/40000)⟩, ⟨237, true, (149451/500000)⟩, ⟨123, true, (397021/1000000)⟩, ⟨18, true, (105087/200000)⟩, ⟨15, true, (116247/250000)⟩, ⟨37, true, (69357/200000)⟩, ⟨128, true, (758313/1000000)⟩, ⟨167, true, (138561/1000000)⟩, ⟨127, true, (256689/1000000)⟩, ⟨17, true, (27413/125000)⟩, ⟨37, false, (104443/200000)⟩, ⟨167, false, (91989/500000)⟩, ⟨457, true, (11759/100000)⟩, ⟨137, false, (232197/1000000)⟩, ⟨279, false, (159861/500000)⟩, ⟨127, false, (348567/1000000)⟩, ⟨679, true, (27441/250000)⟩, ⟨67, true, (32157/200000)⟩, ⟨467, true, (5969/31250)⟩, ⟨278, true, (3861/10000)⟩, ⟨267, true, (56451/500000)⟩, ⟨13, true, (420253/1000000)⟩, ⟨478, true, (188241/1000000)⟩, ⟨279, true, (10573/50000)⟩, ⟨137, true, (38901/250000)⟩, ⟨189, true, (123001/1000000)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨359, false, (9377/12500)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨258, false, (81860885627/100000000000)⟩, ⟨125, false, (41132716241/50000000000)⟩, ⟨124, false, (54734764101/62500000000)⟩, ⟨18, false, (37603/50000)⟩, ⟨59, false, (821453331/1250000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (152627252091/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (888950507/5000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (556867030343/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 28, 30, 31, 32, 35, 36, 37, 40, 41, 43, 44, 51, 56, 58, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 80, [64, 6, 63, 7, 38], ⟨25, true, (242143/1000000)⟩⟩, ⟨.polynomial 81, [18, 55, 16, 30, 5], ⟨126, true, (229063/1000000)⟩⟩, ⟨.polynomial 109, [31, 4, 56, 34, 6], ⟨269, true, (53731/250000)⟩⟩, ⟨.polynomial 8, [67, 37, 61, 18, 45], ⟨129, true, (108983/1000000)⟩⟩, ⟨.polynomial 110, [15, 50, 0, 37, 28], ⟨139, true, (154579/1000000)⟩⟩, ⟨.polynomial 10, [20, 53, 1, 54, 45], ⟨189, true, (25233/200000)⟩⟩, ⟨.polynomial 111, [32, 60, 63, 35, 9], ⟨26, true, (1871/20000)⟩⟩, ⟨.polynomial 112, [21, 53, 25, 58, 29], ⟨79, true, (226731/1000000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (226731/1000000)⟩, ⟨26, true, (1871/20000)⟩, ⟨189, true, (25233/200000)⟩, ⟨139, true, (154579/1000000)⟩, ⟨129, true, (108983/1000000)⟩, ⟨269, true, (53731/250000)⟩, ⟨126, true, (229063/1000000)⟩, ⟨25, true, (242143/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 113, [18, 54, 25, 59, 30], ⟨279, true, (111263/500000)⟩⟩, ⟨.polynomial 114, [37, 55, 0, 56, 33], ⟨789, true, (32477/200000)⟩⟩, ⟨.polynomial 115, [39, 0, 38, 35, 33], ⟨678, true, (94947/500000)⟩⟩, ⟨.polynomial 116, [38, 58, 42, 27, 14], ⟨147, true, (32231/200000)⟩⟩, ⟨.polynomial 117, [0, 37, 39, 58, 32], ⟨479, true, (192701/1000000)⟩⟩, ⟨.polynomial 12, [21, 62, 28, 63, 52], ⟨148, true, (227317/1000000)⟩⟩, ⟨.polynomial 84, [0, 13, 29, 74, 22, 27, 55], ⟨58, true, (83561/200000)⟩⟩, ⟨.polynomial 17, [61, 77, 66, 28, 10, 74, 58], ⟨137, true, (33297/200000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (33297/200000)⟩, ⟨58, true, (83561/200000)⟩, ⟨148, true, (227317/1000000)⟩, ⟨479, true, (192701/1000000)⟩, ⟨147, true, (32231/200000)⟩, ⟨678, true, (94947/500000)⟩, ⟨789, true, (32477/200000)⟩, ⟨279, true, (111263/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [6, 78, 16, 75, 67, 1, 59], ⟨378, true, (52393/200000)⟩⟩, ⟨.polynomial 118, [46, 29, 6, 81, 71, 35, 21], ⟨16, true, (203729/1000000)⟩⟩, ⟨.polynomial 119, [48, 20, 13, 81, 76, 74, 56], ⟨39, true, (436119/1000000)⟩⟩, ⟨.polynomial 88, [79, 70, 40, 0, 78, 20, 55], ⟨47, true, (153899/1000000)⟩⟩, ⟨.polynomial 30, [67, 29, 48, 15, 35, 71, 55], ⟨127, true, (129273/500000)⟩⟩, ⟨.polynomial 120, [50, 15, 46, 36, 18, 68, 26], ⟨279, true, (112163/500000)⟩⟩, ⟨.polynomial 121, [77, 12, 76, 9, 30, 47, 45], ⟨468, true, (116627/500000)⟩⟩, ⟨.polynomial 122, [16, 80, 77], ⟨28, true, (5591/20000)⟩⟩]
def state28 : List Endpoint := [⟨28, true, (5591/20000)⟩, ⟨468, true, (116627/500000)⟩, ⟨279, true, (112163/500000)⟩, ⟨127, true, (129273/500000)⟩, ⟨47, true, (153899/1000000)⟩, ⟨39, true, (436119/1000000)⟩, ⟨16, true, (203729/1000000)⟩, ⟨378, true, (52393/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨28, true, (5591/20000)⟩, ⟨468, true, (116627/500000)⟩, ⟨279, true, (112163/500000)⟩, ⟨127, true, (129273/500000)⟩, ⟨47, true, (153899/1000000)⟩, ⟨16, true, (203729/1000000)⟩, ⟨378, true, (52393/200000)⟩, ⟨137, true, (33297/200000)⟩, ⟨147, true, (32231/200000)⟩, ⟨678, true, (94947/500000)⟩, ⟨789, true, (32477/200000)⟩, ⟨79, true, (226731/1000000)⟩, ⟨26, true, (1871/20000)⟩, ⟨189, true, (25233/200000)⟩, ⟨139, true, (154579/1000000)⟩, ⟨129, true, (108983/1000000)⟩, ⟨126, true, (229063/1000000)⟩, ⟨128, true, (758313/1000000)⟩, ⟨167, true, (138561/1000000)⟩, ⟨17, true, (27413/125000)⟩, ⟨37, false, (104443/200000)⟩, ⟨67, true, (32157/200000)⟩, ⟨267, true, (56451/500000)⟩, ⟨389, false, (162045561779/250000000000)⟩, ⟨289, false, (109543/125000)⟩, ⟨128, false, (12932291477/15625000000)⟩, ⟨18, false, (37603/50000)⟩, ⟨14, false, (37603/50000)⟩, ⟨13, false, (4107262881/6250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 16, 17, 18, 19, 20, 22, 39, 40, 42, 43, 50, 53, 59, 61, 62, 66, 68, 69, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 85, 88] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [35, 34, 1], ⟨248, true, (209627/500000)⟩⟩, ⟨.polynomial 51, [4, 26, 31], ⟨278, false, (476121/1000000)⟩⟩, ⟨.polynomial 123, [24, 36, 11], ⟨278, true, (98949/250000)⟩⟩, ⟨.polynomial 124, [0, 5, 27], ⟨789, false, (128111/500000)⟩⟩, ⟨.polynomial 54, [11, 10, 34], ⟨138, true, (10429/20000)⟩⟩, ⟨.polynomial 101, [23, 35, 14], ⟨168, true, (84291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [34, 39, 11, 45, 17, 37, 35], ⟨679, true, (4477/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [27, 39, 28, 46, 45, 21, 36], ⟨169, true, (111959/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (111959/1000000)⟩, ⟨679, true, (4477/40000)⟩, ⟨168, true, (84291/200000)⟩, ⟨138, true, (10429/20000)⟩, ⟨789, false, (128111/500000)⟩, ⟨278, true, (98949/250000)⟩, ⟨278, false, (476121/1000000)⟩, ⟨248, true, (209627/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [35, 16, 27, 12, 20, 43, 24], ⟨267, true, (120961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [36, 17, 28, 13, 9, 8, 26], ⟨278, true, (20913/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [37, 18, 29, 14, 47, 11, 4], ⟨678, true, (25139/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,9, false⟩, [36, 5, 45, 27, 26, 35], ⟨269, false, (319387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [37, 42, 2, 15, 37], ⟨127, false, (316407/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [38, 43, 3, 16, 49, 8], ⟨378, true, (273963/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 1,8, false⟩, [39, 44, 4, 17, 39], ⟨178, false, (150861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [13, 4, 49, 6, 18, 32], ⟨126, true, (121577/500000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (121577/500000)⟩, ⟨178, false, (150861/1000000)⟩, ⟨378, true, (273963/1000000)⟩, ⟨127, false, (316407/1000000)⟩, ⟨269, false, (319387/1000000)⟩, ⟨678, true, (25139/125000)⟩, ⟨278, true, (20913/50000)⟩, ⟨267, true, (120961/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [14, 5, 50, 7, 14], ⟨268, false, (2407/15625)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,7, false⟩, [15, 6, 51, 8, 4, 47], ⟨167, false, (2353/15625)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,8, false⟩, [16, 7, 52, 9, 43, 3], ⟨168, false, (97039/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, true⟩, [17, 8, 53, 10, 43, 15], ⟨689, false, (532577/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [43, 30, 51, 6, 53, 14, 12], ⟨167, true, (148139/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, true⟩, [2, 10, 51, 0, 46, 4], ⟨278, false, (445849/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [2, 32, 15, 11, 6, 39, 37], ⟨127, true, (286353/1000000)⟩⟩, ⟨.polynomial 73, [0, 13, 53], ⟨128, true, (797613/1000000)⟩⟩]
def state31 : List Endpoint := [⟨128, true, (797613/1000000)⟩, ⟨127, true, (286353/1000000)⟩, ⟨278, false, (445849/1000000)⟩, ⟨167, true, (148139/1000000)⟩, ⟨689, false, (532577/1000000)⟩, ⟨168, false, (97039/200000)⟩, ⟨167, false, (2353/15625)⟩, ⟨268, false, (2407/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨128, true, (797613/1000000)⟩, ⟨127, true, (286353/1000000)⟩, ⟨278, false, (445849/1000000)⟩, ⟨167, true, (148139/1000000)⟩, ⟨167, false, (2353/15625)⟩, ⟨127, false, (316407/1000000)⟩, ⟨269, false, (319387/1000000)⟩, ⟨267, true, (120961/1000000)⟩, ⟨679, true, (4477/40000)⟩, ⟨189, true, (25233/200000)⟩, ⟨18, false, (37603/50000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 6, 11, 12, 15, 17, 37, 50, 53, 54, 58, 62, 64] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 107, [2, 7, 13], ⟨678, false, (14493/62500)⟩⟩, ⟨.polynomial 81, [2, 14, 1, 8, 3], ⟨126, true, (138063/500000)⟩⟩, ⟨.polynomial 8, [17, 11, 16, 2, 12], ⟨129, true, (57117/500000)⟩⟩, ⟨.polynomial 125, [1, 15, 3, 6, 8], ⟨168, true, (90919/200000)⟩⟩, ⟨.polynomial 126, [2, 15, 1, 7, 9], ⟨169, true, (134643/1000000)⟩⟩, ⟨.polynomial 127, [12, 1, 18, 8, 4], ⟨126, true, (9267/31250)⟩⟩, ⟨.polynomial 128, [0, 14, 13, 1, 10], ⟨269, true, (328551/1000000)⟩⟩]
def state32 : List Endpoint := [⟨269, true, (328551/1000000)⟩, ⟨126, true, (9267/31250)⟩, ⟨169, true, (134643/1000000)⟩, ⟨168, true, (90919/200000)⟩, ⟨129, true, (57117/500000)⟩, ⟨126, true, (138063/500000)⟩, ⟨678, false, (14493/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact false_of_endpoints (index := areaIndex (2,6,9))
    (l := 0) (u := 13) (low := (328551/1000000)) (high := (319387/1000000))
    hstate32 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmppmpmmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmpp
