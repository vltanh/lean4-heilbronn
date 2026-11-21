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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmpmmpm

/-! The scalar contradiction of the BC/FS route Rpmppmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmpmp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-127247551527/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5838146821/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-4278264691/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-50015958897/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-38951269879/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-46480324111/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-40177/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9337843153/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5178537049/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-38704774707/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((5753934171/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (128554669/200000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨237, false, (146696821767/250000000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨39, false, (164253350563/200000000000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨37, false, (160867636087/250000000000)⟩, ⟨13, false, (65697579813/100000000000)⟩, ⟨35, false, (174729/200000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62341897299/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨249, true, (20980989651/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨34, true, (22405693783/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (128554669/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((128554669/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (40589017141/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((40589017141/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (46036884937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((46036884937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (160771848511/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((160771848511/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (374989/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((374989/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174729/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174729/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (41017659311/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((41017659311/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (54666507159/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((54666507159/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876333/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876333/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (206556247461/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((206556247461/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (374989/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((374989/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (818185663093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((818185663093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (411228156797/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((411228156797/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876333/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876333/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (322482657003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((322482657003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54731633451/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54731633451/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (146696821767/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((146696821767/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (328489239033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((328489239033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (65521452981/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65521452981/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (43715385439/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((43715385439/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (375997/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375997/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (328489239033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((328489239033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65697579813/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65697579813/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51551660213/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51551660213/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375997/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375997/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (164253350563/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((164253350563/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (94460443861/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((94460443861/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (160867636087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((160867636087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65697579813/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65697579813/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174729/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174729/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6574892497/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6574892497/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (468294324687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((468294324687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (62341897299/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-62341897299/200000000000))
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
    floor_seed hs (4,5,1) true (1957614433/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1957614433/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (548616289941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-548616289941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (537779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-537779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25271/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25271/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (20980989651/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-20980989651/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (537779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-537779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (17851459671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-17851459671/100000000000))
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
    floor_seed hs (0,5,8) false (344127937443/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-344127937443/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1425107503/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1425107503/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (27856325423/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-27856325423/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (22405693783/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-22405693783/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (-1,[578, 29]), (1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (-1,[289, 47]), (1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (-1,[289, 57]), (1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (8,3,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 6 0 2 8 9
def clause : Clause := [[(-1,[28, 469]), (1,[289, 46]), (-1,[89, 246]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 2 4 5 8
def clause : Clause := [[(-1,[245, 789]), (-1,[458, 279]), (1,[258, 479]), (-1,[248, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 3 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 73, 77, 75, 29], ⟨18, true, (49749/250000)⟩⟩, ⟨.polynomial 1, [86, 64, 84, 66, 10], ⟨24, true, (213001/1000000)⟩⟩, ⟨.polynomial 2, [87, 60, 85, 62, 11], ⟨29, true, (109521/1000000)⟩⟩, ⟨.polynomial 3, [67, 61, 65, 62, 17], ⟨269, true, (5939/40000)⟩⟩, ⟨.polynomial 4, [85, 59, 81, 61, 34], ⟨358, true, (105937/1000000)⟩⟩, ⟨.polynomial 5, [87, 58, 84, 61, 33], ⟨346, true, (126873/1000000)⟩⟩, ⟨.polynomial 6, [86, 61, 83, 62, 36], ⟨138, true, (53533/250000)⟩⟩, ⟨.polynomial 7, [88, 60, 86, 61, 35], ⟨356, true, (78263/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (78263/500000)⟩, ⟨138, true, (53533/250000)⟩, ⟨346, true, (126873/1000000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨269, true, (5939/40000)⟩, ⟨29, true, (109521/1000000)⟩, ⟨24, true, (213001/1000000)⟩, ⟨18, true, (49749/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 41, 80, 1, 28], ⟨139, true, (64997/500000)⟩⟩, ⟨.polynomial 9, [72, 45, 67, 56, 20], ⟨489, true, (110597/1000000)⟩⟩, ⟨.polynomial 10, [7, 43, 82, 68, 29], ⟨129, true, (108769/1000000)⟩⟩, ⟨.polynomial 11, [78, 43, 69, 62, 14], ⟨279, true, (14071/100000)⟩⟩, ⟨.polynomial 12, [77, 91, 57, 98, 76, 92, 42], ⟨126, true, (24799/200000)⟩⟩, ⟨.polynomial 13, [78, 90, 56, 99, 76, 93, 43], ⟨128, true, (61769/200000)⟩⟩, ⟨.polynomial 14, [48, 95, 65, 89, 5, 88, 35], ⟨137, true, (136761/1000000)⟩⟩, ⟨.polynomial 15, [47, 96, 65, 89, 66, 88, 36], ⟨378, true, (167073/1000000)⟩⟩]
def state1 : List Endpoint := [⟨378, true, (167073/1000000)⟩, ⟨137, true, (136761/1000000)⟩, ⟨128, true, (61769/200000)⟩, ⟨126, true, (24799/200000)⟩, ⟨279, true, (14071/100000)⟩, ⟨129, true, (108769/1000000)⟩, ⟨489, true, (110597/1000000)⟩, ⟨139, true, (64997/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 89, 51, 92, 59, 90, 38], ⟨478, true, (4537/40000)⟩⟩, ⟨.polynomial 17, [1, 89, 49, 97, 68, 16, 20], ⟨17, true, (46643/500000)⟩⟩, ⟨.polynomial 18, [98, 82, 71, 16, 97, 83, 36], ⟨16, true, (29233/200000)⟩⟩, ⟨.polynomial 19, [76, 103, 95, 89, 100, 83, 49], ⟨256, true, (48749/500000)⟩⟩, ⟨.polynomial 20, [94, 78, 58, 17, 93, 8, 30], ⟨78, true, (41051/250000)⟩⟩, ⟨.polynomial 21, [19, 74, 85, 101, 105, 77, 38], ⟨46, true, (36443/250000)⟩⟩, ⟨.polynomial 22, [98, 7, 70, 102, 96, 78, 27], ⟨47, true, (7177/62500)⟩⟩, ⟨.polynomial 23, [87, 16, 82, 79, 86, 76, 40], ⟨468, true, (36483/250000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (36483/250000)⟩, ⟨47, true, (7177/62500)⟩, ⟨46, true, (36443/250000)⟩, ⟨78, true, (41051/250000)⟩, ⟨256, true, (48749/500000)⟩, ⟨16, true, (29233/200000)⟩, ⟨17, true, (46643/500000)⟩, ⟨478, true, (4537/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [4, 17, 83, 78, 85, 77, 41], ⟨568, true, (37233/250000)⟩⟩, ⟨.polynomial 25, [58, 95, 83, 78, 14, 77, 34], ⟨369, true, (30441/250000)⟩⟩, ⟨.polynomial 26, [12, 77, 59, 95, 15, 10, 34], ⟨137, true, (71169/500000)⟩⟩, ⟨.polynomial 27, [108, 71, 101, 83, 105, 76, 51], ⟨357, true, (181891/1000000)⟩⟩, ⟨.polynomial 28, [102, 71, 7, 77, 101, 72, 52], ⟨578, true, (5221/50000)⟩⟩, ⟨.polynomial 29, [112, 71, 87, 6, 26, 12, 48], ⟨247, true, (27007/200000)⟩⟩, ⟨.polynomial 30, [113, 67, 88, 104, 27, 1, 49], ⟨257, true, (58289/500000)⟩⟩, ⟨.polynomial 31, [94, 68, 21, 0, 89, 79, 44], ⟨578, true, (117971/1000000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (117971/1000000)⟩, ⟨257, true, (58289/500000)⟩, ⟨247, true, (27007/200000)⟩, ⟨578, true, (5221/50000)⟩, ⟨357, true, (181891/1000000)⟩, ⟨137, true, (71169/500000)⟩, ⟨369, true, (30441/250000)⟩, ⟨568, true, (37233/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [113, 66, 107, 83, 112, 69, 37], ⟨79, true, (23741/200000)⟩⟩, ⟨.polynomial 33, [112, 11, 27], ⟨34, true, (73129/200000)⟩⟩, ⟨.polynomial 34, [113, 15, 87], ⟨13, true, (66433/200000)⟩⟩, ⟨.polynomial 35, [12, 17, 79], ⟨14, true, (150559/500000)⟩⟩, ⟨.polynomial 36, [110, 18, 77], ⟨15, true, (139643/500000)⟩⟩, ⟨.polynomial 37, [111, 4, 74], ⟨59, true, (60941/200000)⟩⟩, ⟨.polynomial 38, [108, 102, 32], ⟨234, true, (312873/1000000)⟩⟩, ⟨.polynomial 39, [109, 26, 92], ⟨123, true, (61999/200000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (61999/200000)⟩, ⟨234, true, (312873/1000000)⟩, ⟨59, true, (60941/200000)⟩, ⟨15, true, (139643/500000)⟩, ⟨14, true, (150559/500000)⟩, ⟨13, true, (66433/200000)⟩, ⟨34, true, (73129/200000)⟩, ⟨79, true, (23741/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [110, 36, 14], ⟨239, true, (363239/1000000)⟩⟩, ⟨.polynomial 41, [105, 100, 17], ⟨248, true, (82983/250000)⟩⟩, ⟨.polynomial 42, [12, 30, 84], ⟨249, true, (73749/200000)⟩⟩, ⟨.polynomial 43, [23, 102, 18], ⟨258, true, (33943/100000)⟩⟩, ⟨.polynomial 44, [32, 52, 76], ⟨278, false, (642623/1000000)⟩⟩, ⟨.polynomial 45, [17, 96, 82], ⟨359, true, (367891/1000000)⟩⟩, ⟨.polynomial 46, [30, 97, 78], ⟨389, true, (353073/1000000)⟩⟩, ⟨.polynomial 47, [91, 30, 82], ⟨148, true, (11977/40000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (11977/40000)⟩, ⟨389, true, (353073/1000000)⟩, ⟨359, true, (367891/1000000)⟩, ⟨278, false, (642623/1000000)⟩, ⟨258, true, (33943/100000)⟩, ⟨249, true, (73749/200000)⟩, ⟨248, true, (82983/250000)⟩, ⟨239, true, (363239/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨148, true, (11977/40000)⟩, ⟨389, true, (353073/1000000)⟩, ⟨359, true, (367891/1000000)⟩, ⟨278, false, (642623/1000000)⟩, ⟨258, true, (33943/100000)⟩, ⟨249, true, (73749/200000)⟩, ⟨248, true, (82983/250000)⟩, ⟨239, true, (363239/1000000)⟩, ⟨123, true, (61999/200000)⟩, ⟨234, true, (312873/1000000)⟩, ⟨59, true, (60941/200000)⟩, ⟨15, true, (139643/500000)⟩, ⟨14, true, (150559/500000)⟩, ⟨13, true, (66433/200000)⟩, ⟨34, true, (73129/200000)⟩, ⟨79, true, (23741/200000)⟩, ⟨578, true, (117971/1000000)⟩, ⟨257, true, (58289/500000)⟩, ⟨357, true, (181891/1000000)⟩, ⟨137, true, (71169/500000)⟩, ⟨369, true, (30441/250000)⟩, ⟨47, true, (7177/62500)⟩, ⟨46, true, (36443/250000)⟩, ⟨256, true, (48749/500000)⟩, ⟨16, true, (29233/200000)⟩, ⟨126, true, (24799/200000)⟩, ⟨279, true, (14071/100000)⟩, ⟨129, true, (108769/1000000)⟩, ⟨139, true, (64997/500000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨269, true, (5939/40000)⟩, ⟨24, true, (213001/1000000)⟩, ⟨189, false, (128554669/200000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨237, false, (146696821767/250000000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨39, false, (164253350563/200000000000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨37, false, (160867636087/250000000000)⟩, ⟨13, false, (65697579813/100000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62341897299/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 25, 26, 28, 29, 35, 36, 37, 39, 40, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 87, 88, 89, 90, 92, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 112, 113, 114, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 129, 131, 132, 133, 134] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [97, 3], ⟨27, true, (103739/1000000)⟩⟩, ⟨.polynomial 49, [14, 59], ⟨17, true, (3851/31250)⟩⟩, ⟨.polynomial 50, [10, 50], ⟨127, true, (132183/1000000)⟩⟩, ⟨.polynomial 51, [5, 39], ⟨589, true, (8539/62500)⟩⟩, ⟨.polynomial 52, [13], ⟨123, true, (312873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 87, 93, 103, 17, 89, 5], ⟨146, true, (43387/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [65, 82, 30, 101, 20, 85], ⟨346, true, (63943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [66, 83, 31, 102, 99, 87, 80], ⟨456, true, (66503/500000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (66503/500000)⟩, ⟨346, true, (63943/500000)⟩, ⟨146, true, (43387/125000)⟩, ⟨123, true, (312873/1000000)⟩, ⟨589, true, (8539/62500)⟩, ⟨127, true, (132183/1000000)⟩, ⟨17, true, (3851/31250)⟩, ⟨27, true, (103739/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 84, 32, 103, 98, 38, 75], ⟨568, true, (168783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 84, 97, 104, 20, 86, 76], ⟨156, true, (338703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 85, 98, 105, 99, 38, 73], ⟨169, true, (136909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 81, 9, 32, 21, 82, 77], ⟨579, true, (119181/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 80, 10, 103, 44, 97, 96], ⟨247, true, (234253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [66, 81, 11, 104, 27, 93, 92], ⟨347, true, (54617/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 82, 12, 105, 36, 6, 8], ⟨467, true, (165119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [67, 3, 30, 106, 113, 38, 46], ⟨267, true, (20333/200000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (20333/200000)⟩, ⟨467, true, (165119/1000000)⟩, ⟨347, true, (54617/250000)⟩, ⟨247, true, (234253/1000000)⟩, ⟨579, true, (119181/1000000)⟩, ⟨169, true, (136909/1000000)⟩, ⟨156, true, (338703/1000000)⟩, ⟨568, true, (168783/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [68, 4, 31, 107, 113, 20, 97], ⟨278, true, (43583/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,8, false⟩, [69, 5, 32, 108, 110, 47, 18], ⟨378, true, (34463/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 11, 101, 105, 117, 31, 30], ⟨16, true, (78243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 12, 102, 106, 18, 113, 40], ⟨67, true, (130189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [69, 96, 45, 107, 105, 100, 93], ⟨456, true, (133023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [70, 97, 46, 108, 27, 99, 21], ⟨468, true, (156043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 98, 47, 109, 48, 96, 86], ⟨679, true, (99753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 99, 48, 110, 104, 24, 86], ⟨689, true, (175863/500000)⟩⟩]
def state8 : List Endpoint := [⟨689, true, (175863/500000)⟩, ⟨679, true, (99753/1000000)⟩, ⟨468, true, (156043/1000000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨67, true, (130189/1000000)⟩, ⟨16, true, (78243/500000)⟩, ⟨378, true, (34463/200000)⟩, ⟨278, true, (43583/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [70, 2, 106, 107, 29, 105], ⟨269, true, (153241/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [69, 93, 22, 42, 31, 97, 25], ⟨478, true, (37319/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 88, 52, 9, 111, 98, 97], ⟨457, true, (4083/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 97, 46, 13, 29, 98, 93], ⟨579, true, (30557/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 97, 102, 14, 23, 112, 55], ⟨127, true, (90271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 1, 103, 47, 42, 40, 118], ⟨17, true, (77539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [67, 2, 104, 48, 106, 20, 19], ⟨167, true, (134117/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [67, 93, 105, 13, 38, 112], ⟨279, true, (38223/250000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (38223/250000)⟩, ⟨167, true, (134117/1000000)⟩, ⟨17, true, (77539/500000)⟩, ⟨127, true, (90271/500000)⟩, ⟨579, true, (30557/250000)⟩, ⟨457, true, (4083/40000)⟩, ⟨478, true, (37319/250000)⟩, ⟨269, true, (153241/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨279, true, (38223/250000)⟩, ⟨167, true, (134117/1000000)⟩, ⟨17, true, (77539/500000)⟩, ⟨127, true, (90271/500000)⟩, ⟨579, true, (30557/250000)⟩, ⟨457, true, (4083/40000)⟩, ⟨478, true, (37319/250000)⟩, ⟨269, true, (153241/1000000)⟩, ⟨689, true, (175863/500000)⟩, ⟨679, true, (99753/1000000)⟩, ⟨468, true, (156043/1000000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨67, true, (130189/1000000)⟩, ⟨16, true, (78243/500000)⟩, ⟨378, true, (34463/200000)⟩, ⟨278, true, (43583/125000)⟩, ⟨267, true, (20333/200000)⟩, ⟨467, true, (165119/1000000)⟩, ⟨247, true, (234253/1000000)⟩, ⟨568, true, (168783/1000000)⟩, ⟨589, true, (8539/62500)⟩, ⟨389, true, (353073/1000000)⟩, ⟨578, true, (117971/1000000)⟩, ⟨257, true, (58289/500000)⟩, ⟨369, true, (30441/250000)⟩, ⟨256, true, (48749/500000)⟩, ⟨129, true, (108769/1000000)⟩, ⟨356, true, (78263/500000)⟩, ⟨24, true, (213001/1000000)⟩, ⟨189, false, (128554669/200000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨39, false, (164253350563/200000000000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 28, 33, 48, 49, 52, 55, 59, 61, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [31, 57, 6, 61, 28, 89, 87], ⟨27, true, (65817/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 58, 23, 60, 28, 68, 67], ⟨367, true, (100277/1000000)⟩⟩, ⟨.polynomial 53, [74, 55], ⟨89, true, (442161/1000000)⟩⟩, ⟨.polynomial 54, [58, 35], ⟨139, true, (90997/500000)⟩⟩, ⟨.polynomial 55, [25, 33], ⟨138, true, (230373/1000000)⟩⟩, ⟨.polynomial 56, [21, 14], ⟨289, true, (177067/250000)⟩⟩, ⟨.polynomial 57, [91, 19, 73], ⟨13, true, (171243/500000)⟩⟩, ⟨.polynomial 58, [92, 19, 5], ⟨37, true, (161733/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (161733/500000)⟩, ⟨13, true, (171243/500000)⟩, ⟨289, true, (177067/250000)⟩, ⟨138, true, (230373/1000000)⟩, ⟨139, true, (90997/500000)⟩, ⟨89, true, (442161/1000000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨27, true, (65817/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [90, 10, 67], ⟨15, true, (170539/500000)⟩⟩, ⟨.polynomial 60, [87, 16, 33], ⟨239, true, (73601/200000)⟩⟩, ⟨.polynomial 61, [84, 83, 20], ⟨248, true, (342043/1000000)⟩⟩, ⟨.polynomial 62, [29, 11, 71], ⟨249, true, (96029/200000)⟩⟩, ⟨.polynomial 63, [37, 85, 31], ⟨258, true, (359281/1000000)⟩⟩, ⟨.polynomial 64, [27, 78, 67], ⟨389, true, (71663/200000)⟩⟩, ⟨.polynomial 65, [75, 31, 15], ⟨146, true, (98059/250000)⟩⟩, ⟨.polynomial 66, [76, 21, 72], ⟨148, true, (83819/250000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (83819/250000)⟩, ⟨146, true, (98059/250000)⟩, ⟨389, true, (71663/200000)⟩, ⟨258, true, (359281/1000000)⟩, ⟨249, true, (96029/200000)⟩, ⟨248, true, (342043/1000000)⟩, ⟨239, true, (73601/200000)⟩, ⟨15, true, (170539/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [33, 76, 25], ⟨469, true, (22367/62500)⟩⟩, ⟨.polynomial 1, [106, 6, 104, 92, 54], ⟨24, true, (220097/1000000)⟩⟩, ⟨.polynomial 2, [107, 12, 105, 44, 55], ⟨29, true, (116451/1000000)⟩⟩, ⟨.polynomial 3, [93, 13, 7, 92, 60], ⟨269, true, (171361/1000000)⟩⟩, ⟨.polynomial 9, [9, 40, 14, 83, 58], ⟨489, true, (137621/1000000)⟩⟩, ⟨.polynomial 10, [2, 76, 101, 15, 66], ⟨129, true, (112499/1000000)⟩⟩, ⟨.polynomial 11, [12, 76, 16, 87, 54], ⟨279, true, (31129/200000)⟩⟩, ⟨.polynomial 68, [99, 108, 34, 113, 97, 109, 75], ⟨256, true, (12287/125000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (12287/125000)⟩, ⟨279, true, (31129/200000)⟩, ⟨129, true, (112499/1000000)⟩, ⟨489, true, (137621/1000000)⟩, ⟨269, true, (171361/1000000)⟩, ⟨29, true, (116451/1000000)⟩, ⟨24, true, (220097/1000000)⟩, ⟨469, true, (22367/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [99, 109, 9, 114, 98, 17, 76], ⟨126, true, (143993/1000000)⟩⟩, ⟨.polynomial 14, [81, 111, 90, 16, 21, 107, 71], ⟨137, true, (152909/1000000)⟩⟩, ⟨.polynomial 15, [80, 112, 12, 108, 91, 107, 72], ⟨378, true, (178301/1000000)⟩⟩, ⟨.polynomial 69, [97, 100, 12, 104, 94, 16, 64], ⟨346, true, (143183/1000000)⟩⟩, ⟨.polynomial 22, [111, 2, 33, 21, 110, 98, 62], ⟨47, true, (3211/25000)⟩⟩, ⟨.polynomial 23, [103, 24, 102, 99, 18, 96, 72], ⟨468, true, (39289/250000)⟩⟩, ⟨.polynomial 25, [85, 108, 24, 97, 8, 96, 67], ⟨369, true, (123789/1000000)⟩⟩, ⟨.polynomial 27, [117, 92, 113, 101, 23, 95, 80], ⟨357, true, (189299/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (189299/1000000)⟩, ⟨369, true, (123789/1000000)⟩, ⟨468, true, (39289/250000)⟩, ⟨47, true, (3211/25000)⟩, ⟨346, true, (143183/1000000)⟩, ⟨378, true, (178301/1000000)⟩, ⟨137, true, (152909/1000000)⟩, ⟨126, true, (143993/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [55, 16, 47, 96, 19, 93, 74], ⟨578, true, (2073/15625)⟩⟩, ⟨.polynomial 71, [120, 16, 30, 107, 14, 3, 69], ⟨46, true, (181743/1000000)⟩⟩, ⟨.polynomial 30, [121, 38, 28, 116, 15, 1, 79], ⟨257, true, (132013/1000000)⟩⟩, ⟨.polynomial 31, [24, 39, 14, 0, 29, 40, 75], ⟨578, true, (150937/1000000)⟩⟩, ⟨.polynomial 72, [29, 44, 32, 115, 116, 102, 86], ⟨168, true, (177817/1000000)⟩⟩, ⟨.polynomial 32, [123, 93, 28, 102, 30, 41, 71], ⟨79, true, (14353/100000)⟩⟩, ⟨.polynomial 35, [9, 40, 99], ⟨14, true, (188259/500000)⟩⟩, ⟨.polynomial 37, [121, 1, 43], ⟨59, true, (179379/500000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (179379/500000)⟩, ⟨14, true, (188259/500000)⟩, ⟨79, true, (14353/100000)⟩, ⟨168, true, (177817/1000000)⟩, ⟨578, true, (150937/1000000)⟩, ⟨257, true, (132013/1000000)⟩, ⟨46, true, (181743/1000000)⟩, ⟨578, true, (2073/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨59, true, (179379/500000)⟩, ⟨14, true, (188259/500000)⟩, ⟨79, true, (14353/100000)⟩, ⟨168, true, (177817/1000000)⟩, ⟨578, true, (150937/1000000)⟩, ⟨257, true, (132013/1000000)⟩, ⟨46, true, (181743/1000000)⟩, ⟨357, true, (189299/1000000)⟩, ⟨369, true, (123789/1000000)⟩, ⟨468, true, (39289/250000)⟩, ⟨47, true, (3211/25000)⟩, ⟨346, true, (143183/1000000)⟩, ⟨378, true, (178301/1000000)⟩, ⟨126, true, (143993/1000000)⟩, ⟨256, true, (12287/125000)⟩, ⟨279, true, (31129/200000)⟩, ⟨129, true, (112499/1000000)⟩, ⟨269, true, (171361/1000000)⟩, ⟨24, true, (220097/1000000)⟩, ⟨148, true, (83819/250000)⟩, ⟨146, true, (98059/250000)⟩, ⟨15, true, (170539/500000)⟩, ⟨37, true, (161733/500000)⟩, ⟨13, true, (171243/500000)⟩, ⟨289, true, (177067/250000)⟩, ⟨139, true, (90997/500000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨27, true, (65817/500000)⟩, ⟨17, true, (77539/500000)⟩, ⟨127, true, (90271/500000)⟩, ⟨579, true, (30557/250000)⟩, ⟨457, true, (4083/40000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨247, true, (234253/1000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 24, 25, 31, 32, 33, 34, 36, 38, 39, 42, 43, 44, 45, 51, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [79, 13, 69], ⟨123, true, (329993/1000000)⟩⟩, ⟨.polynomial 40, [80, 18, 9], ⟨239, true, (7763/20000)⟩⟩, ⟨.polynomial 41, [77, 76, 11], ⟨248, true, (85789/250000)⟩⟩, ⟨.polynomial 42, [36, 18, 65], ⟨249, true, (241449/500000)⟩⟩, ⟨.polynomial 73, [9, 19, 34], ⟨259, true, (204943/500000)⟩⟩, ⟨.polynomial 74, [18, 79, 8], ⟨128, true, (41481/100000)⟩⟩, ⟨.polynomial 45, [13, 73, 36], ⟨359, true, (404527/1000000)⟩⟩, ⟨.polynomial 46, [19, 74, 63], ⟨389, true, (364301/1000000)⟩⟩]
def state15 : List Endpoint := [⟨389, true, (364301/1000000)⟩, ⟨359, true, (404527/1000000)⟩, ⟨128, true, (41481/100000)⟩, ⟨259, true, (204943/500000)⟩, ⟨249, true, (241449/500000)⟩, ⟨248, true, (85789/250000)⟩, ⟨239, true, (7763/20000)⟩, ⟨123, true, (329993/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 75, [69, 12, 67], ⟨158, true, (336937/1000000)⟩⟩, ⟨.polynomial 51, [2, 44], ⟨589, true, (150229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [63, 78, 90, 95, 31, 80, 1], ⟨156, true, (379433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 79, 91, 96, 92, 36, 68], ⟨169, true, (36787/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [64, 75, 40, 22, 12, 76, 72], ⟨579, true, (62933/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 74, 41, 96, 31, 90, 89], ⟨247, true, (235257/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 75, 42, 97, 20, 46, 34], ⟨467, true, (176613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 2, 17, 98, 103, 29, 32], ⟨267, true, (105249/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (105249/1000000)⟩, ⟨467, true, (176613/1000000)⟩, ⟨247, true, (235257/1000000)⟩, ⟨579, true, (62933/500000)⟩, ⟨169, true, (36787/250000)⟩, ⟨156, true, (379433/1000000)⟩, ⟨589, true, (150229/1000000)⟩, ⟨158, true, (336937/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 27, 91, 95, 105, 39, 17], ⟨16, true, (168653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 28, 92, 96, 44, 39, 27], ⟨67, true, (156819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [64, 87, 31, 97, 95, 91, 84], ⟨456, true, (2079/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 88, 32, 98, 16, 90, 38], ⟨468, true, (162707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 89, 33, 99, 35, 87, 78], ⟨679, true, (101867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 84, 50, 7, 16, 85, 81], ⟨579, true, (126653/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [66, 2, 96, 97, 18, 46], ⟨269, true, (85879/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [65, 84, 52, 28, 20, 88, 42], ⟨478, true, (80087/500000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (80087/500000)⟩, ⟨269, true, (85879/500000)⟩, ⟨579, true, (126653/1000000)⟩, ⟨679, true, (101867/1000000)⟩, ⟨468, true, (162707/1000000)⟩, ⟨456, true, (2079/15625)⟩, ⟨67, true, (156819/1000000)⟩, ⟨16, true, (168653/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 2, 91, 31, 47, 45, 105], ⟨17, true, (82947/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [61, 3, 92, 32, 94, 14, 13], ⟨167, true, (71093/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [61, 82, 93, 38, 25, 20, 42], ⟨127, true, (18767/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [62, 83, 94, 39, 25, 51], ⟨279, true, (79279/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [62, 87, 4, 91, 46, 117, 115], ⟨27, true, (13253/100000)⟩⟩, ⟨.polynomial 53, [53, 84], ⟨89, true, (112813/250000)⟩⟩, ⟨.polynomial 56, [14, 9], ⟨289, true, (356983/500000)⟩⟩, ⟨.polynomial 57, [116, 14, 100], ⟨13, true, (354653/1000000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (354653/1000000)⟩, ⟨289, true, (356983/500000)⟩, ⟨89, true, (112813/250000)⟩, ⟨27, true, (13253/100000)⟩, ⟨279, true, (79279/500000)⟩, ⟨127, true, (18767/100000)⟩, ⟨167, true, (71093/500000)⟩, ⟨17, true, (82947/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨13, true, (354653/1000000)⟩, ⟨289, true, (356983/500000)⟩, ⟨89, true, (112813/250000)⟩, ⟨27, true, (13253/100000)⟩, ⟨279, true, (79279/500000)⟩, ⟨127, true, (18767/100000)⟩, ⟨167, true, (71093/500000)⟩, ⟨17, true, (82947/500000)⟩, ⟨478, true, (80087/500000)⟩, ⟨269, true, (85879/500000)⟩, ⟨579, true, (126653/1000000)⟩, ⟨679, true, (101867/1000000)⟩, ⟨468, true, (162707/1000000)⟩, ⟨456, true, (2079/15625)⟩, ⟨67, true, (156819/1000000)⟩, ⟨16, true, (168653/1000000)⟩, ⟨467, true, (176613/1000000)⟩, ⟨247, true, (235257/1000000)⟩, ⟨169, true, (36787/250000)⟩, ⟨589, true, (150229/1000000)⟩, ⟨389, true, (364301/1000000)⟩, ⟨578, true, (150937/1000000)⟩, ⟨369, true, (123789/1000000)⟩, ⟨47, true, (3211/25000)⟩, ⟨129, true, (112499/1000000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 24, 36, 40, 42, 48, 58, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [76, 14, 25], ⟨37, true, (21881/62500)⟩⟩, ⟨.polynomial 76, [24, 8, 56], ⟨14, true, (193667/500000)⟩⟩, ⟨.polynomial 59, [76, 9, 55], ⟨15, true, (175947/500000)⟩⟩, ⟨.polynomial 60, [73, 12, 25], ⟨239, true, (388547/1000000)⟩⟩, ⟨.polynomial 61, [70, 69, 16], ⟨248, true, (348707/1000000)⟩⟩, ⟨.polynomial 62, [22, 9, 59], ⟨249, true, (97363/200000)⟩⟩, ⟨.polynomial 65, [61, 22, 12], ⟨146, true, (411799/1000000)⟩⟩, ⟨.polynomial 66, [62, 15, 58], ⟨148, true, (173087/500000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (173087/500000)⟩, ⟨146, true, (411799/1000000)⟩, ⟨249, true, (97363/200000)⟩, ⟨248, true, (348707/1000000)⟩, ⟨239, true, (388547/1000000)⟩, ⟨15, true, (175947/500000)⟩, ⟨14, true, (193667/500000)⟩, ⟨37, true, (21881/62500)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [24, 62, 19], ⟨469, true, (9287/25000)⟩⟩, ⟨.polynomial 1, [89, 4, 87, 76, 42], ⟨24, true, (220847/1000000)⟩⟩, ⟨.polynomial 2, [90, 11, 88, 34, 43], ⟨29, true, (7397/62500)⟩⟩, ⟨.polynomial 3, [77, 12, 5, 76, 48], ⟨269, true, (34629/200000)⟩⟩, ⟨.polynomial 77, [2, 4, 10, 7, 50], ⟨48, true, (241539/1000000)⟩⟩, ⟨.polynomial 9, [8, 32, 14, 70, 47], ⟨489, true, (7259/50000)⟩⟩, ⟨.polynomial 10, [3, 63, 86, 15, 55], ⟨129, true, (113711/1000000)⟩⟩, ⟨.polynomial 11, [11, 63, 16, 74, 43], ⟨279, true, (159439/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (159439/1000000)⟩, ⟨129, true, (113711/1000000)⟩, ⟨489, true, (7259/50000)⟩, ⟨48, true, (241539/1000000)⟩, ⟨269, true, (34629/200000)⟩, ⟨29, true, (7397/62500)⟩, ⟨24, true, (220847/1000000)⟩, ⟨469, true, (9287/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 12, [83, 92, 9, 97, 82, 16, 62], ⟨126, true, (147583/1000000)⟩⟩, ⟨.polynomial 15, [65, 94, 37, 91, 76, 90, 59], ⟨378, true, (44787/250000)⟩⟩, ⟨.polynomial 78, [82, 25, 76, 17, 81, 92, 48], ⟨47, true, (65723/500000)⟩⟩, ⟨.polynomial 69, [82, 84, 12, 88, 80, 14, 52], ⟨346, true, (29227/200000)⟩⟩, ⟨.polynomial 25, [69, 90, 21, 81, 5, 80, 53], ⟨369, true, (124567/1000000)⟩⟩, ⟨.polynomial 27, [98, 76, 95, 84, 20, 79, 66], ⟨357, true, (24217/125000)⟩⟩, ⟨.polynomial 71, [100, 13, 24, 88, 11, 34, 54], ⟨46, true, (188131/1000000)⟩⟩, ⟨.polynomial 30, [101, 33, 24, 97, 12, 44, 64], ⟨257, true, (17099/125000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (17099/125000)⟩, ⟨46, true, (188131/1000000)⟩, ⟨357, true, (24217/125000)⟩, ⟨369, true, (124567/1000000)⟩, ⟨346, true, (29227/200000)⟩, ⟨47, true, (65723/500000)⟩, ⟨378, true, (44787/250000)⟩, ⟨126, true, (147583/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [19, 34, 10, 0, 25, 50, 60], ⟨578, true, (156221/1000000)⟩⟩, ⟨.polynomial 79, [87, 40, 12, 86, 100, 18, 71], ⟨168, true, (186211/1000000)⟩⟩, ⟨.polynomial 32, [103, 76, 23, 85, 26, 36, 56], ⟨79, true, (7409/50000)⟩⟩, ⟨.polynomial 33, [103, 4, 7], ⟨34, true, (213633/500000)⟩⟩, ⟨.polynomial 35, [9, 35, 83], ⟨14, true, (19517/50000)⟩⟩, ⟨.polynomial 39, [99, 12, 90], ⟨123, true, (333583/1000000)⟩⟩, ⟨.polynomial 40, [100, 18, 9], ⟨239, true, (48839/125000)⟩⟩, ⟨.polynomial 42, [48, 15, 85], ⟨249, true, (30481/62500)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (30481/62500)⟩, ⟨239, true, (48839/125000)⟩, ⟨123, true, (333583/1000000)⟩, ⟨14, true, (19517/50000)⟩, ⟨34, true, (213633/500000)⟩, ⟨79, true, (7409/50000)⟩, ⟨168, true, (186211/1000000)⟩, ⟨578, true, (156221/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [8, 16, 42], ⟨259, true, (105721/250000)⟩⟩, ⟨.polynomial 74, [16, 98, 7], ⟨128, true, (213397/500000)⟩⟩, ⟨.polynomial 45, [12, 93, 44], ⟨359, true, (413389/1000000)⟩⟩, ⟨.polynomial 46, [17, 94, 83], ⟨389, true, (91287/250000)⟩⟩, ⟨.polynomial 51, [1, 64], ⟨589, true, (1919/12500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [81, 91, 10, 18, 116, 103, 25], ⟨267, true, (26443/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [81, 91, 45, 112, 28, 106, 105], ⟨247, true, (235363/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [82, 92, 46, 113, 11, 103, 102], ⟨347, true, (227191/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (227191/1000000)⟩, ⟨247, true, (235363/1000000)⟩, ⟨267, true, (26443/250000)⟩, ⟨589, true, (1919/12500)⟩, ⟨389, true, (91287/250000)⟩, ⟨359, true, (413389/1000000)⟩, ⟨128, true, (213397/500000)⟩, ⟨259, true, (105721/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [83, 93, 47, 114, 17, 53, 33], ⟨467, true, (18031/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [81, 21, 107, 111, 121, 41, 12], ⟨16, true, (86171/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [82, 22, 108, 112, 45, 41, 23], ⟨67, true, (81361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [82, 104, 26, 113, 111, 107, 101], ⟨456, true, (133061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [83, 105, 27, 114, 39, 106, 36], ⟨468, true, (33007/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 106, 28, 115, 29, 104, 95], ⟨679, true, (25601/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 101, 51, 7, 13, 102, 98], ⟨579, true, (128033/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [84, 2, 112, 113, 15, 48], ⟨269, true, (21659/125000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (21659/125000)⟩, ⟨579, true, (128033/1000000)⟩, ⟨679, true, (25601/250000)⟩, ⟨468, true, (33007/200000)⟩, ⟨456, true, (133061/1000000)⟩, ⟨67, true, (81361/500000)⟩, ⟨16, true, (86171/500000)⟩, ⟨467, true, (18031/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨269, true, (21659/125000)⟩, ⟨579, true, (128033/1000000)⟩, ⟨679, true, (25601/250000)⟩, ⟨468, true, (33007/200000)⟩, ⟨456, true, (133061/1000000)⟩, ⟨67, true, (81361/500000)⟩, ⟨16, true, (86171/500000)⟩, ⟨467, true, (18031/100000)⟩, ⟨347, true, (227191/1000000)⟩, ⟨247, true, (235363/1000000)⟩, ⟨267, true, (26443/250000)⟩, ⟨589, true, (1919/12500)⟩, ⟨389, true, (91287/250000)⟩, ⟨128, true, (213397/500000)⟩, ⟨239, true, (48839/125000)⟩, ⟨123, true, (333583/1000000)⟩, ⟨578, true, (156221/1000000)⟩, ⟨257, true, (17099/125000)⟩, ⟨357, true, (24217/125000)⟩, ⟨369, true, (124567/1000000)⟩, ⟨47, true, (65723/500000)⟩, ⟨378, true, (44787/250000)⟩, ⟨129, true, (113711/1000000)⟩, ⟨24, true, (220847/1000000)⟩, ⟨148, true, (173087/500000)⟩, ⟨146, true, (411799/1000000)⟩, ⟨248, true, (348707/1000000)⟩, ⟨15, true, (175947/500000)⟩, ⟨13, true, (354653/1000000)⟩, ⟨289, true, (356983/500000)⟩, ⟨127, true, (18767/100000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 23, 24, 26, 27, 29, 30, 33, 38, 40, 41, 43, 45, 48, 49, 53, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [42, 60, 30, 17, 26, 64, 24], ⟨478, true, (82011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 62, 67, 9, 69, 26, 32], ⟨167, true, (18017/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 3, 68, 20, 30, 29, 81], ⟨17, true, (42443/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [38, 58, 69, 24, 18, 16, 25], ⟨127, true, (2981/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [39, 59, 70, 25, 18, 33], ⟨279, true, (19969/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [39, 63, 4, 67, 28, 92, 90], ⟨27, true, (1061/8000)⟩⟩, ⟨.polynomial 53, [35, 60], ⟨89, true, (227441/500000)⟩⟩, ⟨.polynomial 56, [17, 9], ⟨289, true, (357513/500000)⟩⟩]
def state25 : List Endpoint := [⟨289, true, (357513/500000)⟩, ⟨89, true, (227441/500000)⟩, ⟨27, true, (1061/8000)⟩, ⟨279, true, (19969/125000)⟩, ⟨127, true, (2981/15625)⟩, ⟨17, true, (42443/250000)⟩, ⟨167, true, (18017/125000)⟩, ⟨478, true, (82011/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [91, 14, 76], ⟨13, true, (179171/500000)⟩⟩, ⟨.polynomial 58, [92, 14, 41], ⟨37, true, (355999/1000000)⟩⟩, ⟨.polynomial 76, [30, 7, 72], ⟨14, true, (197109/500000)⟩⟩, ⟨.polynomial 59, [92, 8, 71], ⟨15, true, (88943/250000)⟩⟩, ⟨.polynomial 60, [89, 12, 31], ⟨239, true, (390839/1000000)⟩⟩, ⟨.polynomial 61, [86, 85, 16], ⟨248, true, (70207/200000)⟩⟩, ⟨.polynomial 62, [23, 9, 75], ⟨249, true, (97623/200000)⟩⟩, ⟨.polynomial 65, [77, 22, 13], ⟨146, true, (208723/500000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (208723/500000)⟩, ⟨249, true, (97623/200000)⟩, ⟨248, true, (70207/200000)⟩, ⟨239, true, (390839/1000000)⟩, ⟨15, true, (88943/250000)⟩, ⟨14, true, (197109/500000)⟩, ⟨37, true, (355999/1000000)⟩, ⟨13, true, (179171/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [78, 15, 74], ⟨148, true, (175011/500000)⟩⟩, ⟨.polynomial 67, [24, 78, 19], ⟨469, true, (187857/500000)⟩⟩, ⟨.polynomial 1, [105, 4, 103, 92, 58], ⟨24, true, (221109/1000000)⟩⟩, ⟨.polynomial 2, [106, 11, 104, 41, 59], ⟨29, true, (118881/1000000)⟩⟩, ⟨.polynomial 3, [93, 12, 5, 92, 64], ⟨269, true, (34697/200000)⟩⟩, ⟨.polynomial 77, [2, 4, 10, 7, 66], ⟨48, true, (246403/1000000)⟩⟩, ⟨.polynomial 9, [8, 33, 14, 86, 63], ⟨489, true, (7357/50000)⟩⟩, ⟨.polynomial 10, [3, 79, 102, 15, 71], ⟨129, true, (113993/1000000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (113993/1000000)⟩, ⟨489, true, (7357/50000)⟩, ⟨48, true, (246403/1000000)⟩, ⟨269, true, (34697/200000)⟩, ⟨29, true, (118881/1000000)⟩, ⟨24, true, (221109/1000000)⟩, ⟨469, true, (187857/500000)⟩, ⟨148, true, (175011/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 11, [11, 79, 16, 90, 59], ⟨279, true, (39981/250000)⟩⟩, ⟨.polynomial 12, [99, 108, 9, 113, 98, 16, 78], ⟨126, true, (929/6250)⟩⟩, ⟨.polynomial 15, [81, 110, 38, 107, 92, 106, 75], ⟨378, true, (44817/250000)⟩⟩, ⟨.polynomial 78, [98, 24, 92, 17, 97, 108, 64], ⟨47, true, (132853/1000000)⟩⟩, ⟨.polynomial 69, [98, 100, 12, 104, 96, 14, 68], ⟨346, true, (18379/125000)⟩⟩, ⟨.polynomial 25, [85, 106, 21, 97, 5, 96, 69], ⟨369, true, (62359/500000)⟩⟩, ⟨.polynomial 27, [114, 92, 111, 100, 20, 95, 82], ⟨357, true, (1217/6250)⟩⟩, ⟨.polynomial 71, [116, 13, 24, 104, 11, 34, 70], ⟨46, true, (95139/500000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (95139/500000)⟩, ⟨357, true, (1217/6250)⟩, ⟨369, true, (62359/500000)⟩, ⟨346, true, (18379/125000)⟩, ⟨47, true, (132853/1000000)⟩, ⟨378, true, (44817/250000)⟩, ⟨126, true, (929/6250)⟩, ⟨279, true, (39981/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨46, true, (95139/500000)⟩, ⟨357, true, (1217/6250)⟩, ⟨369, true, (62359/500000)⟩, ⟨346, true, (18379/125000)⟩, ⟨47, true, (132853/1000000)⟩, ⟨378, true, (44817/250000)⟩, ⟨126, true, (929/6250)⟩, ⟨279, true, (39981/250000)⟩, ⟨129, true, (113993/1000000)⟩, ⟨489, true, (7357/50000)⟩, ⟨48, true, (246403/1000000)⟩, ⟨269, true, (34697/200000)⟩, ⟨29, true, (118881/1000000)⟩, ⟨24, true, (221109/1000000)⟩, ⟨148, true, (175011/500000)⟩, ⟨146, true, (208723/500000)⟩, ⟨248, true, (70207/200000)⟩, ⟨15, true, (88943/250000)⟩, ⟨37, true, (355999/1000000)⟩, ⟨13, true, (179171/500000)⟩, ⟨289, true, (357513/500000)⟩, ⟨27, true, (1061/8000)⟩, ⟨127, true, (2981/15625)⟩, ⟨17, true, (42443/250000)⟩, ⟨579, true, (128033/1000000)⟩, ⟨456, true, (133061/1000000)⟩, ⟨16, true, (86171/500000)⟩, ⟨247, true, (235363/1000000)⟩, ⟨578, true, (156221/1000000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 23, 24, 26, 28, 29, 33, 36, 38, 41, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [82, 24, 20, 78, 12, 28, 46], ⟨257, true, (27631/200000)⟩⟩, ⟨.polynomial 31, [17, 25, 10, 0, 21, 32, 42], ⟨578, true, (157769/1000000)⟩⟩, ⟨.polynomial 79, [68, 28, 12, 67, 81, 17, 53], ⟨168, true, (37819/200000)⟩⟩, ⟨.polynomial 32, [84, 58, 20, 66, 22, 27, 38], ⟨79, true, (149693/1000000)⟩⟩, ⟨.polynomial 80, [76, 57, 65, 11, 20, 28, 43], ⟨479, true, (467/5000)⟩⟩, ⟨.polynomial 33, [85, 5, 8], ⟨34, true, (43031/100000)⟩⟩, ⟨.polynomial 35, [10, 29, 65], ⟨14, true, (633/1600)⟩⟩, ⟨.polynomial 39, [81, 13, 72], ⟨123, true, (4183/12500)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (4183/12500)⟩, ⟨14, true, (633/1600)⟩, ⟨34, true, (43031/100000)⟩, ⟨479, true, (467/5000)⟩, ⟨79, true, (149693/1000000)⟩, ⟨168, true, (37819/200000)⟩, ⟨578, true, (157769/1000000)⟩, ⟨257, true, (27631/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [82, 19, 10], ⟨239, true, (391203/1000000)⟩⟩, ⟨.polynomial 42, [36, 16, 4], ⟨249, true, (488687/1000000)⟩⟩, ⟨.polynomial 73, [9, 17, 34], ⟨259, true, (6658/15625)⟩⟩, ⟨.polynomial 74, [17, 80, 8], ⟨128, true, (86147/200000)⟩⟩, ⟨.polynomial 45, [13, 75, 36], ⟨359, true, (415753/1000000)⟩⟩, ⟨.polynomial 46, [18, 76, 66], ⟨389, true, (91317/250000)⟩⟩, ⟨.polynomial 51, [1, 47], ⟨589, true, (77199/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [64, 10, 11, 19, 98, 85, 26], ⟨267, true, (105963/1000000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (105963/1000000)⟩, ⟨589, true, (77199/500000)⟩, ⟨389, true, (91317/250000)⟩, ⟨359, true, (415753/1000000)⟩, ⟨128, true, (86147/200000)⟩, ⟨259, true, (6658/15625)⟩, ⟨249, true, (488687/1000000)⟩, ⟨239, true, (391203/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 74, 39, 94, 29, 88, 87], ⟨247, true, (1177/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 75, 40, 95, 11, 85, 84], ⟨347, true, (113811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 76, 41, 96, 18, 43, 33], ⟨467, true, (181417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [64, 22, 89, 93, 103, 38, 12], ⟨16, true, (10851/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 23, 90, 94, 41, 38, 24], ⟨67, true, (82181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [65, 86, 27, 95, 93, 89, 83], ⟨456, true, (133063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [66, 87, 28, 96, 38, 88, 36], ⟨468, true, (16591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 88, 29, 97, 30, 86, 78], ⟨679, true, (102473/1000000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (102473/1000000)⟩, ⟨468, true, (16591/100000)⟩, ⟨456, true, (133063/1000000)⟩, ⟨67, true, (82181/500000)⟩, ⟨16, true, (10851/62500)⟩, ⟨467, true, (181417/1000000)⟩, ⟨347, true, (113811/500000)⟩, ⟨247, true, (1177/5000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [67, 83, 46, 7, 13, 84, 81], ⟨579, true, (16047/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [67, 2, 94, 95, 15, 45], ⟨269, true, (173567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [66, 84, 48, 25, 42, 87, 40], ⟨478, true, (165351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 22, 90, 9, 92, 42, 56], ⟨167, true, (28961/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [62, 3, 91, 29, 47, 45, 104], ⟨17, true, (42751/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [62, 82, 92, 34, 21, 17, 37], ⟨127, true, (191707/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 83, 93, 35, 21, 50], ⟨279, true, (159977/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [63, 87, 4, 90, 44, 115, 113], ⟨27, true, (66329/500000)⟩⟩]
def state32 : List Endpoint := [⟨27, true, (66329/500000)⟩, ⟨279, true, (159977/1000000)⟩, ⟨127, true, (191707/1000000)⟩, ⟨17, true, (42751/250000)⟩, ⟨167, true, (28961/200000)⟩, ⟨478, true, (165351/1000000)⟩, ⟨269, true, (173567/1000000)⟩, ⟨579, true, (16047/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨27, true, (66329/500000)⟩, ⟨279, true, (159977/1000000)⟩, ⟨127, true, (191707/1000000)⟩, ⟨17, true, (42751/250000)⟩, ⟨167, true, (28961/200000)⟩, ⟨478, true, (165351/1000000)⟩, ⟨269, true, (173567/1000000)⟩, ⟨579, true, (16047/125000)⟩, ⟨679, true, (102473/1000000)⟩, ⟨468, true, (16591/100000)⟩, ⟨456, true, (133063/1000000)⟩, ⟨67, true, (82181/500000)⟩, ⟨16, true, (10851/62500)⟩, ⟨467, true, (181417/1000000)⟩, ⟨247, true, (1177/5000)⟩, ⟨267, true, (105963/1000000)⟩, ⟨589, true, (77199/500000)⟩, ⟨389, true, (91317/250000)⟩, ⟨479, true, (467/5000)⟩, ⟨578, true, (157769/1000000)⟩, ⟨369, true, (62359/500000)⟩, ⟨47, true, (132853/1000000)⟩, ⟨129, true, (113993/1000000)⟩, ⟨289, true, (357513/500000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 27, 30, 34, 36, 40, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [23, 47], ⟨89, true, (455557/1000000)⟩⟩, ⟨.polynomial 56, [16, 9], ⟨289, true, (357643/500000)⟩⟩, ⟨.polynomial 57, [77, 14, 62], ⟨13, true, (5619/15625)⟩⟩, ⟨.polynomial 58, [78, 14, 28], ⟨37, true, (357639/1000000)⟩⟩, ⟨.polynomial 76, [25, 7, 58], ⟨14, true, (396857/1000000)⟩⟩, ⟨.polynomial 59, [78, 8, 58], ⟨15, true, (89251/250000)⟩⟩, ⟨.polynomial 60, [75, 12, 26], ⟨239, true, (78257/200000)⟩⟩, ⟨.polynomial 61, [72, 71, 16], ⟨248, true, (35191/100000)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (35191/100000)⟩, ⟨239, true, (78257/200000)⟩, ⟨15, true, (89251/250000)⟩, ⟨14, true, (396857/1000000)⟩, ⟨37, true, (357639/1000000)⟩, ⟨13, true, (5619/15625)⟩, ⟨289, true, (357643/500000)⟩, ⟨89, true, (455557/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [22, 9, 26], ⟨249, true, (488777/1000000)⟩⟩, ⟨.polynomial 65, [63, 22, 13], ⟨146, true, (209611/500000)⟩⟩, ⟨.polynomial 66, [64, 15, 61], ⟨148, true, (351351/1000000)⟩⟩, ⟨.polynomial 67, [24, 29, 19], ⟨469, true, (37729/100000)⟩⟩, ⟨.polynomial 1, [91, 4, 89, 78, 45], ⟨24, true, (27651/125000)⟩⟩, ⟨.polynomial 2, [92, 11, 90, 35, 46], ⟨29, true, (23801/200000)⟩⟩, ⟨.polynomial 3, [79, 12, 5, 78, 51], ⟨269, true, (86809/500000)⟩⟩, ⟨.polynomial 77, [2, 4, 10, 7, 53], ⟨48, true, (248233/1000000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (248233/1000000)⟩, ⟨269, true, (86809/500000)⟩, ⟨29, true, (23801/200000)⟩, ⟨24, true, (27651/125000)⟩, ⟨469, true, (37729/100000)⟩, ⟨148, true, (351351/1000000)⟩, ⟨146, true, (209611/500000)⟩, ⟨249, true, (488777/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [8, 32, 14, 72, 50], ⟨489, true, (147711/1000000)⟩⟩, ⟨.polynomial 10, [3, 66, 88, 15, 58], ⟨129, true, (5703/50000)⟩⟩, ⟨.polynomial 11, [11, 66, 16, 76, 46], ⟨279, true, (80013/500000)⟩⟩, ⟨.polynomial 12, [85, 94, 9, 99, 84, 16, 65], ⟨126, true, (29797/200000)⟩⟩, ⟨.polynomial 15, [68, 96, 37, 93, 78, 92, 62], ⟨378, true, (35857/200000)⟩⟩, ⟨.polynomial 78, [84, 24, 78, 17, 83, 94, 51], ⟨47, true, (133267/1000000)⟩⟩, ⟨.polynomial 69, [84, 86, 12, 90, 82, 14, 55], ⟨346, true, (147331/1000000)⟩⟩, ⟨.polynomial 25, [72, 92, 21, 83, 5, 82, 56], ⟨369, true, (24951/200000)⟩⟩]
def state35 : List Endpoint := [⟨369, true, (24951/200000)⟩, ⟨346, true, (147331/1000000)⟩, ⟨47, true, (133267/1000000)⟩, ⟨378, true, (35857/200000)⟩, ⟨126, true, (29797/200000)⟩, ⟨279, true, (80013/500000)⟩, ⟨129, true, (5703/50000)⟩, ⟨489, true, (147711/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [100, 78, 97, 86, 20, 81, 69], ⟨357, true, (194993/1000000)⟩⟩, ⟨.polynomial 71, [102, 13, 24, 90, 11, 34, 57], ⟨46, true, (95497/500000)⟩⟩, ⟨.polynomial 30, [103, 33, 24, 99, 12, 45, 67], ⟨257, true, (5541/40000)⟩⟩, ⟨.polynomial 31, [19, 34, 10, 0, 25, 53, 63], ⟨578, true, (158217/1000000)⟩⟩, ⟨.polynomial 79, [89, 40, 12, 88, 102, 18, 74], ⟨168, true, (3801/20000)⟩⟩, ⟨.polynomial 32, [105, 79, 23, 87, 26, 36, 59], ⟨79, true, (18769/125000)⟩⟩, ⟨.polynomial 80, [97, 78, 86, 11, 22, 37, 64], ⟨479, true, (1464/15625)⟩⟩, ⟨.polynomial 33, [106, 5, 8], ⟨34, true, (17253/40000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (17253/40000)⟩, ⟨479, true, (1464/15625)⟩, ⟨79, true, (18769/125000)⟩, ⟨168, true, (3801/20000)⟩, ⟨578, true, (158217/1000000)⟩, ⟨257, true, (5541/40000)⟩, ⟨46, true, (95497/500000)⟩, ⟨357, true, (194993/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [10, 35, 86], ⟨14, true, (397271/1000000)⟩⟩, ⟨.polynomial 39, [102, 13, 93], ⟨123, true, (66997/200000)⟩⟩, ⟨.polynomial 40, [103, 19, 10], ⟨239, true, (391373/1000000)⟩⟩, ⟨.polynomial 42, [49, 16, 4], ⟨249, true, (244561/500000)⟩⟩, ⟨.polynomial 73, [9, 17, 43], ⟨259, true, (426927/1000000)⟩⟩, ⟨.polynomial 74, [17, 101, 8], ⟨128, true, (86407/200000)⟩⟩, ⟨.polynomial 45, [13, 96, 45], ⟨359, true, (416369/1000000)⟩⟩, ⟨.polynomial 46, [18, 97, 87], ⟨389, true, (73057/200000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (73057/200000)⟩, ⟨359, true, (416369/1000000)⟩, ⟨128, true, (86407/200000)⟩, ⟨259, true, (426927/1000000)⟩, ⟨249, true, (244561/500000)⟩, ⟨239, true, (391373/1000000)⟩, ⟨123, true, (66997/200000)⟩, ⟨14, true, (397271/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [1, 68], ⟨589, true, (154627/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [85, 10, 11, 19, 119, 106, 26], ⟨267, true, (4241/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [85, 95, 45, 115, 29, 109, 108], ⟨247, true, (117707/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 96, 46, 116, 11, 106, 105], ⟨347, true, (113883/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [87, 97, 47, 117, 18, 54, 34], ⟨467, true, (181771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [85, 22, 110, 114, 124, 42, 12], ⟨16, true, (17403/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [86, 23, 111, 115, 46, 42, 24], ⟨67, true, (164677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [86, 107, 27, 116, 114, 110, 104], ⟨456, true, (16633/125000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (16633/125000)⟩, ⟨67, true, (164677/1000000)⟩, ⟨16, true, (17403/100000)⟩, ⟨467, true, (181771/1000000)⟩, ⟨347, true, (113883/500000)⟩, ⟨247, true, (117707/500000)⟩, ⟨267, true, (4241/40000)⟩, ⟨589, true, (154627/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨456, true, (16633/125000)⟩, ⟨67, true, (164677/1000000)⟩, ⟨16, true, (17403/100000)⟩, ⟨467, true, (181771/1000000)⟩, ⟨347, true, (113883/500000)⟩, ⟨247, true, (117707/500000)⟩, ⟨267, true, (4241/40000)⟩, ⟨589, true, (154627/1000000)⟩, ⟨389, true, (73057/200000)⟩, ⟨128, true, (86407/200000)⟩, ⟨259, true, (426927/1000000)⟩, ⟨249, true, (244561/500000)⟩, ⟨239, true, (391373/1000000)⟩, ⟨123, true, (66997/200000)⟩, ⟨479, true, (1464/15625)⟩, ⟨578, true, (158217/1000000)⟩, ⟨257, true, (5541/40000)⟩, ⟨357, true, (194993/1000000)⟩, ⟨369, true, (24951/200000)⟩, ⟨47, true, (133267/1000000)⟩, ⟨378, true, (35857/200000)⟩, ⟨126, true, (29797/200000)⟩, ⟨279, true, (80013/500000)⟩, ⟨129, true, (5703/50000)⟩, ⟨24, true, (27651/125000)⟩, ⟨148, true, (351351/1000000)⟩, ⟨146, true, (209611/500000)⟩, ⟨248, true, (35191/100000)⟩, ⟨15, true, (89251/250000)⟩, ⟨13, true, (5619/15625)⟩, ⟨289, true, (357643/500000)⟩, ⟨127, true, (191707/1000000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 20, 21, 23, 24, 26, 27, 28, 29, 30, 35, 37, 38, 40, 42, 45, 46, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [47, 68, 21, 77, 27, 69, 25], ⟨468, true, (166221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 69, 22, 78, 23, 67, 59], ⟨679, true, (12811/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 64, 33, 7, 12, 65, 62], ⟨579, true, (128463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [48, 2, 75, 76, 14, 33], ⟨269, true, (43417/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [47, 65, 35, 20, 31, 68, 29], ⟨478, true, (16579/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 19, 71, 9, 73, 31, 37], ⟨167, true, (18127/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 3, 72, 23, 35, 34, 85], ⟨17, true, (34281/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [43, 63, 73, 27, 20, 16, 30], ⟨127, true, (23999/125000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (23999/125000)⟩, ⟨17, true, (34281/200000)⟩, ⟨167, true, (18127/125000)⟩, ⟨478, true, (16579/100000)⟩, ⟨269, true, (43417/250000)⟩, ⟨579, true, (128463/1000000)⟩, ⟨679, true, (12811/125000)⟩, ⟨468, true, (166221/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 64, 74, 28, 20, 38], ⟨279, true, (160039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [44, 68, 4, 71, 33, 96, 94], ⟨27, true, (132671/1000000)⟩⟩, ⟨.polynomial 53, [40, 65], ⟨89, true, (455723/1000000)⟩⟩, ⟨.polynomial 56, [17, 9], ⟨289, true, (715363/1000000)⟩⟩, ⟨.polynomial 57, [95, 14, 80], ⟨13, true, (36003/100000)⟩⟩, ⟨.polynomial 58, [96, 14, 46], ⟨37, true, (178977/500000)⟩⟩, ⟨.polynomial 76, [33, 7, 76], ⟨14, true, (49709/125000)⟩⟩, ⟨.polynomial 59, [96, 8, 76], ⟨15, true, (71481/200000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (71481/200000)⟩, ⟨14, true, (49709/125000)⟩, ⟨37, true, (178977/500000)⟩, ⟨13, true, (36003/100000)⟩, ⟨289, true, (715363/1000000)⟩, ⟨89, true, (455723/1000000)⟩, ⟨27, true, (132671/1000000)⟩, ⟨279, true, (160039/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [93, 12, 34], ⟨239, true, (391423/1000000)⟩⟩, ⟨.polynomial 61, [90, 89, 16], ⟨248, true, (352221/1000000)⟩⟩, ⟨.polynomial 62, [23, 9, 32], ⟨249, true, (489149/1000000)⟩⟩, ⟨.polynomial 65, [81, 22, 13], ⟨146, true, (419787/1000000)⟩⟩, ⟨.polynomial 66, [82, 15, 79], ⟨148, true, (35179/100000)⟩⟩, ⟨.polynomial 67, [24, 35, 19], ⟨469, true, (75591/200000)⟩⟩, ⟨.polynomial 1, [109, 4, 107, 96, 63], ⟨24, true, (221243/1000000)⟩⟩, ⟨.polynomial 2, [110, 11, 108, 46, 64], ⟨29, true, (119037/1000000)⟩⟩]
def state41 : List Endpoint := [⟨29, true, (119037/1000000)⟩, ⟨24, true, (221243/1000000)⟩, ⟨469, true, (75591/200000)⟩, ⟨148, true, (35179/100000)⟩, ⟨146, true, (419787/1000000)⟩, ⟨249, true, (489149/1000000)⟩, ⟨248, true, (352221/1000000)⟩, ⟨239, true, (391423/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [97, 12, 5, 96, 69], ⟨269, true, (173683/1000000)⟩⟩, ⟨.polynomial 77, [2, 4, 10, 7, 71], ⟨48, true, (248827/1000000)⟩⟩, ⟨.polynomial 9, [8, 33, 14, 90, 68], ⟨489, true, (147877/1000000)⟩⟩, ⟨.polynomial 10, [3, 84, 106, 15, 76], ⟨129, true, (57039/500000)⟩⟩, ⟨.polynomial 11, [11, 84, 16, 94, 64], ⟨279, true, (160057/1000000)⟩⟩, ⟨.polynomial 12, [103, 112, 9, 117, 102, 16, 83], ⟨126, true, (18637/125000)⟩⟩, ⟨.polynomial 15, [86, 114, 38, 111, 96, 110, 80], ⟨378, true, (179287/1000000)⟩⟩, ⟨.polynomial 78, [102, 24, 96, 17, 101, 112, 69], ⟨47, true, (13337/100000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (13337/100000)⟩, ⟨378, true, (179287/1000000)⟩, ⟨126, true, (18637/125000)⟩, ⟨279, true, (160057/1000000)⟩, ⟨129, true, (57039/500000)⟩, ⟨489, true, (147877/1000000)⟩, ⟨48, true, (248827/1000000)⟩, ⟨269, true, (173683/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨47, true, (13337/100000)⟩, ⟨378, true, (179287/1000000)⟩, ⟨126, true, (18637/125000)⟩, ⟨279, true, (160057/1000000)⟩, ⟨129, true, (57039/500000)⟩, ⟨489, true, (147877/1000000)⟩, ⟨48, true, (248827/1000000)⟩, ⟨269, true, (173683/1000000)⟩, ⟨29, true, (119037/1000000)⟩, ⟨24, true, (221243/1000000)⟩, ⟨469, true, (75591/200000)⟩, ⟨148, true, (35179/100000)⟩, ⟨146, true, (419787/1000000)⟩, ⟨248, true, (352221/1000000)⟩, ⟨15, true, (71481/200000)⟩, ⟨37, true, (178977/500000)⟩, ⟨13, true, (36003/100000)⟩, ⟨289, true, (715363/1000000)⟩, ⟨89, true, (455723/1000000)⟩, ⟨27, true, (132671/1000000)⟩, ⟨127, true, (23999/125000)⟩, ⟨17, true, (34281/200000)⟩, ⟨579, true, (128463/1000000)⟩, ⟨468, true, (166221/1000000)⟩, ⟨456, true, (16633/125000)⟩, ⟨16, true, (17403/100000)⟩, ⟨247, true, (117707/500000)⟩, ⟨578, true, (158217/1000000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 24, 25, 29, 31, 32, 34, 37, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [65, 67, 12, 71, 63, 13, 37], ⟨346, true, (147429/1000000)⟩⟩, ⟨.polynomial 25, [53, 73, 18, 64, 5, 63, 38], ⟨369, true, (62383/500000)⟩⟩, ⟨.polynomial 27, [80, 59, 77, 67, 17, 62, 50], ⟨357, true, (39009/200000)⟩⟩, ⟨.polynomial 71, [82, 13, 21, 71, 11, 26, 39], ⟨46, true, (23909/125000)⟩⟩, ⟨.polynomial 30, [83, 26, 21, 79, 12, 31, 49], ⟨257, true, (34657/250000)⟩⟩, ⟨.polynomial 31, [18, 27, 10, 0, 22, 35, 45], ⟨578, true, (3167/20000)⟩⟩, ⟨.polynomial 79, [70, 31, 12, 69, 82, 18, 55], ⟨168, true, (38071/200000)⟩⟩, ⟨.polynomial 32, [85, 60, 21, 68, 23, 29, 41], ⟨79, true, (37573/250000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (37573/250000)⟩, ⟨168, true, (38071/200000)⟩, ⟨578, true, (3167/20000)⟩, ⟨257, true, (34657/250000)⟩, ⟨46, true, (23909/125000)⟩, ⟨357, true, (39009/200000)⟩, ⟨369, true, (62383/500000)⟩, ⟨346, true, (147429/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 80, [78, 59, 67, 11, 21, 30, 46], ⟨479, true, (46893/500000)⟩⟩, ⟨.polynomial 33, [86, 5, 8], ⟨34, true, (431701/1000000)⟩⟩, ⟨.polynomial 35, [10, 31, 67], ⟨14, true, (15911/40000)⟩⟩, ⟨.polynomial 39, [83, 13, 74], ⟨123, true, (41887/125000)⟩⟩, ⟨.polynomial 40, [84, 19, 10], ⟨239, true, (391449/1000000)⟩⟩, ⟨.polynomial 42, [39, 16, 4], ⟨249, true, (489257/1000000)⟩⟩, ⟨.polynomial 73, [9, 17, 36], ⟨259, true, (106787/250000)⟩⟩, ⟨.polynomial 74, [17, 82, 8], ⟨128, true, (432451/1000000)⟩⟩]
def state44 : List Endpoint := [⟨128, true, (432451/1000000)⟩, ⟨259, true, (106787/250000)⟩, ⟨249, true, (489257/1000000)⟩, ⟨239, true, (391449/1000000)⟩, ⟨123, true, (41887/125000)⟩, ⟨14, true, (15911/40000)⟩, ⟨34, true, (431701/1000000)⟩, ⟨479, true, (46893/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [13, 77, 38], ⟨359, true, (104127/250000)⟩⟩, ⟨.polynomial 51, [0, 49], ⟨589, true, (154679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 9, 10, 18, 98, 86, 25], ⟨267, true, (53023/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 75, 40, 94, 28, 89, 88], ⟨247, true, (235419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [66, 76, 41, 95, 10, 86, 85], ⟨347, true, (227819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 77, 42, 96, 17, 45, 33], ⟨467, true, (181891/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 21, 90, 94, 103, 38, 11], ⟨16, true, (2177/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 22, 91, 95, 42, 38, 23], ⟨67, true, (82373/500000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (82373/500000)⟩, ⟨16, true, (2177/12500)⟩, ⟨467, true, (181891/1000000)⟩, ⟨347, true, (227819/1000000)⟩, ⟨247, true, (235419/1000000)⟩, ⟨267, true, (53023/500000)⟩, ⟨589, true, (154679/1000000)⟩, ⟨359, true, (104127/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 87, 26, 96, 37, 88, 35], ⟨468, true, (20791/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 88, 27, 97, 28, 86, 78], ⟨679, true, (25623/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 83, 46, 6, 11, 84, 81], ⟨579, true, (64243/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [68, 2, 94, 95, 13, 44], ⟨269, true, (86849/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [67, 84, 48, 23, 41, 87, 39], ⟨478, true, (165931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 20, 90, 8, 92, 41, 57], ⟨167, true, (145083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 3, 91, 27, 46, 44, 104], ⟨17, true, (85767/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [63, 82, 92, 32, 19, 15, 35], ⟨127, true, (192081/1000000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (192081/1000000)⟩, ⟨17, true, (85767/500000)⟩, ⟨167, true, (145083/1000000)⟩, ⟨478, true, (165931/1000000)⟩, ⟨269, true, (86849/500000)⟩, ⟨579, true, (64243/500000)⟩, ⟨679, true, (25623/250000)⟩, ⟨468, true, (20791/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨127, true, (192081/1000000)⟩, ⟨17, true, (85767/500000)⟩, ⟨167, true, (145083/1000000)⟩, ⟨478, true, (165931/1000000)⟩, ⟨269, true, (86849/500000)⟩, ⟨579, true, (64243/500000)⟩, ⟨679, true, (25623/250000)⟩, ⟨468, true, (20791/125000)⟩, ⟨67, true, (82373/500000)⟩, ⟨16, true, (2177/12500)⟩, ⟨467, true, (181891/1000000)⟩, ⟨247, true, (235419/1000000)⟩, ⟨267, true, (53023/500000)⟩, ⟨589, true, (154679/1000000)⟩, ⟨239, true, (391449/1000000)⟩, ⟨479, true, (46893/500000)⟩, ⟨578, true, (3167/20000)⟩, ⟨369, true, (62383/500000)⟩, ⟨47, true, (13337/100000)⟩, ⟨378, true, (179287/1000000)⟩, ⟨129, true, (57039/500000)⟩, ⟨24, true, (221243/1000000)⟩, ⟨289, true, (715363/1000000)⟩, ⟨456, true, (16633/125000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 19, 23, 26, 30, 32, 33, 36, 41, 49, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [28, 47, 57, 19, 14, 22], ⟨279, true, (160061/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [28, 51, 4, 54, 22, 78, 76], ⟨27, true, (5307/40000)⟩⟩, ⟨.polynomial 53, [24, 48], ⟨89, true, (113943/250000)⟩⟩, ⟨.polynomial 56, [15, 9], ⟨289, true, (178847/250000)⟩⟩, ⟨.polynomial 57, [77, 13, 63], ⟨13, true, (2251/6250)⟩⟩, ⟨.polynomial 58, [78, 13, 30], ⟨37, true, (358023/1000000)⟩⟩, ⟨.polynomial 76, [24, 7, 59], ⟨14, true, (24869/62500)⟩⟩, ⟨.polynomial 59, [78, 8, 59], ⟨15, true, (178767/500000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (178767/500000)⟩, ⟨14, true, (24869/62500)⟩, ⟨37, true, (358023/1000000)⟩, ⟨13, true, (2251/6250)⟩, ⟨289, true, (178847/250000)⟩, ⟨89, true, (113943/250000)⟩, ⟨27, true, (5307/40000)⟩, ⟨279, true, (160061/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [76, 12, 25], ⟨239, true, (48933/125000)⟩⟩, ⟨.polynomial 61, [73, 72, 16], ⟨248, true, (44041/125000)⟩⟩, ⟨.polynomial 62, [21, 9, 25], ⟨249, true, (244633/500000)⟩⟩, ⟨.polynomial 65, [64, 21, 13], ⟨146, true, (209987/500000)⟩⟩, ⟨.polynomial 66, [65, 15, 62], ⟨148, true, (351931/1000000)⟩⟩, ⟨.polynomial 67, [23, 28, 19], ⟨469, true, (378169/1000000)⟩⟩, ⟨.polynomial 1, [91, 4, 89, 79, 47], ⟨24, true, (44251/200000)⟩⟩, ⟨.polynomial 2, [92, 11, 90, 35, 48], ⟨29, true, (59523/500000)⟩⟩]
def state48 : List Endpoint := [⟨29, true, (59523/500000)⟩, ⟨24, true, (44251/200000)⟩, ⟨469, true, (378169/1000000)⟩, ⟨148, true, (351931/1000000)⟩, ⟨146, true, (209987/500000)⟩, ⟨249, true, (244633/500000)⟩, ⟨248, true, (44041/125000)⟩, ⟨239, true, (48933/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 3, [80, 12, 5, 79, 53], ⟨269, true, (173703/1000000)⟩⟩, ⟨.polynomial 77, [2, 4, 10, 7, 55], ⟨48, true, (249009/1000000)⟩⟩, ⟨.polynomial 9, [8, 31, 14, 73, 52], ⟨489, true, (147923/1000000)⟩⟩, ⟨.polynomial 10, [3, 67, 89, 15, 60], ⟨129, true, (28521/250000)⟩⟩, ⟨.polynomial 11, [11, 67, 16, 77, 48], ⟨279, true, (160067/1000000)⟩⟩, ⟨.polynomial 12, [86, 94, 9, 99, 85, 16, 66], ⟨126, true, (37283/250000)⟩⟩, ⟨.polynomial 78, [84, 23, 78, 16, 83, 93, 52], ⟨47, true, (66699/500000)⟩⟩, ⟨.polynomial 69, [84, 86, 11, 90, 82, 13, 56], ⟨346, true, (73731/500000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (73731/500000)⟩, ⟨47, true, (66699/500000)⟩, ⟨126, true, (37283/250000)⟩, ⟨279, true, (160067/1000000)⟩, ⟨129, true, (28521/250000)⟩, ⟨489, true, (147923/1000000)⟩, ⟨48, true, (249009/1000000)⟩, ⟨269, true, (173703/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 25, [72, 92, 20, 83, 4, 82, 57], ⟨369, true, (124769/1000000)⟩⟩, ⟨.polynomial 27, [99, 78, 96, 86, 19, 81, 69], ⟨357, true, (195057/1000000)⟩⟩, ⟨.polynomial 71, [101, 12, 23, 90, 10, 33, 58], ⟨46, true, (191361/1000000)⟩⟩, ⟨.polynomial 30, [102, 32, 23, 98, 11, 43, 68], ⟨257, true, (138657/1000000)⟩⟩, ⟨.polynomial 31, [18, 33, 9, 0, 24, 54, 64], ⟨578, true, (15839/100000)⟩⟩, ⟨.polynomial 79, [89, 38, 11, 88, 101, 17, 74], ⟨168, true, (95227/500000)⟩⟩, ⟨.polynomial 32, [104, 79, 22, 87, 25, 35, 60], ⟨79, true, (75167/500000)⟩⟩, ⟨.polynomial 80, [97, 78, 86, 10, 21, 36, 65], ⟨479, true, (46907/500000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (46907/500000)⟩, ⟨79, true, (75167/500000)⟩, ⟨168, true, (95227/500000)⟩, ⟨578, true, (15839/100000)⟩, ⟨257, true, (138657/1000000)⟩, ⟨46, true, (191361/1000000)⟩, ⟨357, true, (195057/1000000)⟩, ⟨369, true, (124769/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [105, 5, 8], ⟨34, true, (431823/1000000)⟩⟩, ⟨.polynomial 35, [10, 34, 86], ⟨14, true, (99483/250000)⟩⟩, ⟨.polynomial 39, [102, 12, 93], ⟨123, true, (83783/250000)⟩⟩, ⟨.polynomial 40, [103, 18, 10], ⟨239, true, (24467/62500)⟩⟩, ⟨.polynomial 42, [47, 15, 4], ⟨249, true, (4893/10000)⟩⟩, ⟨.polynomial 73, [9, 16, 42], ⟨259, true, (42721/100000)⟩⟩, ⟨.polynomial 74, [16, 101, 8], ⟨128, true, (216293/500000)⟩⟩, ⟨.polynomial 45, [13, 96, 44], ⟨359, true, (416543/1000000)⟩⟩]
def state51 : List Endpoint := [⟨359, true, (416543/1000000)⟩, ⟨128, true, (216293/500000)⟩, ⟨259, true, (42721/100000)⟩, ⟨249, true, (4893/10000)⟩, ⟨239, true, (24467/62500)⟩, ⟨123, true, (83783/250000)⟩, ⟨14, true, (99483/250000)⟩, ⟨34, true, (431823/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [0, 68], ⟨589, true, (38673/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [84, 9, 10, 18, 117, 105, 24], ⟨267, true, (106051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [84, 94, 43, 113, 27, 108, 107], ⟨247, true, (235421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [85, 95, 44, 114, 10, 105, 104], ⟨347, true, (56959/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [86, 96, 45, 115, 17, 67, 32], ⟨467, true, (18193/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [85, 21, 109, 113, 122, 40, 11], ⟨16, true, (174201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [86, 22, 110, 114, 44, 40, 23], ⟨67, true, (164763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [86, 106, 25, 115, 37, 107, 34], ⟨468, true, (166363/1000000)⟩⟩]
def state52 : List Endpoint := [⟨468, true, (166363/1000000)⟩, ⟨67, true, (164763/1000000)⟩, ⟨16, true, (174201/1000000)⟩, ⟨467, true, (18193/100000)⟩, ⟨347, true, (56959/250000)⟩, ⟨247, true, (235421/1000000)⟩, ⟨267, true, (106051/1000000)⟩, ⟨589, true, (38673/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨468, true, (166363/1000000)⟩, ⟨67, true, (164763/1000000)⟩, ⟨16, true, (174201/1000000)⟩, ⟨467, true, (18193/100000)⟩, ⟨347, true, (56959/250000)⟩, ⟨247, true, (235421/1000000)⟩, ⟨267, true, (106051/1000000)⟩, ⟨589, true, (38673/250000)⟩, ⟨128, true, (216293/500000)⟩, ⟨259, true, (42721/100000)⟩, ⟨249, true, (4893/10000)⟩, ⟨239, true, (24467/62500)⟩, ⟨123, true, (83783/250000)⟩, ⟨479, true, (46907/500000)⟩, ⟨578, true, (15839/100000)⟩, ⟨257, true, (138657/1000000)⟩, ⟨357, true, (195057/1000000)⟩, ⟨369, true, (124769/1000000)⟩, ⟨126, true, (37283/250000)⟩, ⟨279, true, (160067/1000000)⟩, ⟨129, true, (28521/250000)⟩, ⟨24, true, (44251/200000)⟩, ⟨148, true, (351931/1000000)⟩, ⟨146, true, (209987/500000)⟩, ⟨248, true, (44041/125000)⟩, ⟨15, true, (178767/500000)⟩, ⟨13, true, (2251/6250)⟩, ⟨289, true, (178847/250000)⟩, ⟨127, true, (192081/1000000)⟩, ⟨378, true, (179287/1000000)⟩, ⟨456, true, (16633/125000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 19, 20, 22, 23, 26, 27, 28, 33, 35, 36, 38, 40, 43, 44, 48, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 66, 18, 75, 19, 64, 56], ⟨679, true, (102493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 61, 29, 6, 10, 62, 59], ⟨579, true, (128493/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [46, 2, 72, 73, 12, 29], ⟨269, true, (43427/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [45, 62, 31, 18, 27, 65, 25], ⟨478, true, (20747/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 17, 68, 8, 70, 27, 35], ⟨167, true, (72553/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 3, 69, 21, 31, 30, 82], ⟨17, true, (6863/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [41, 60, 70, 35, 18, 14, 26], ⟨127, true, (19211/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [42, 61, 71, 36, 18, 34], ⟨279, true, (40017/250000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (40017/250000)⟩, ⟨127, true, (19211/100000)⟩, ⟨17, true, (6863/40000)⟩, ⟨167, true, (72553/500000)⟩, ⟨478, true, (20747/125000)⟩, ⟨269, true, (43427/250000)⟩, ⟨579, true, (128493/1000000)⟩, ⟨679, true, (102493/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [42, 65, 4, 68, 29, 92, 90], ⟨27, true, (132677/1000000)⟩⟩, ⟨.polynomial 53, [36, 62], ⟨89, true, (113947/250000)⟩⟩, ⟨.polynomial 56, [16, 9], ⟨289, true, (357697/500000)⟩⟩, ⟨.polynomial 57, [91, 13, 77], ⟨13, true, (360201/1000000)⟩⟩, ⟨.polynomial 58, [92, 13, 44], ⟨37, true, (8951/25000)⟩⟩, ⟨.polynomial 59, [91, 7, 72], ⟨15, true, (14303/40000)⟩⟩, ⟨.polynomial 60, [89, 11, 31], ⟨239, true, (391477/1000000)⟩⟩, ⟨.polynomial 61, [86, 85, 15], ⟨248, true, (352363/1000000)⟩⟩]
def state54 : List Endpoint := [⟨248, true, (352363/1000000)⟩, ⟨239, true, (391477/1000000)⟩, ⟨15, true, (14303/40000)⟩, ⟨37, true, (8951/25000)⟩, ⟨13, true, (360201/1000000)⟩, ⟨289, true, (357697/500000)⟩, ⟨89, true, (113947/250000)⟩, ⟨27, true, (132677/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [21, 8, 29], ⟨249, true, (489303/1000000)⟩⟩, ⟨.polynomial 65, [77, 20, 12], ⟨146, true, (105009/250000)⟩⟩, ⟨.polynomial 66, [78, 14, 75], ⟨148, true, (43997/125000)⟩⟩, ⟨.polynomial 67, [22, 32, 18], ⟨469, true, (378237/1000000)⟩⟩, ⟨.polynomial 1, [104, 4, 102, 92, 60], ⟨24, true, (221259/1000000)⟩⟩, ⟨.polynomial 2, [105, 10, 103, 41, 61], ⟨29, true, (14881/125000)⟩⟩, ⟨.polynomial 3, [93, 11, 5, 92, 66], ⟨269, true, (173709/1000000)⟩⟩, ⟨.polynomial 9, [7, 30, 12, 85, 64], ⟨489, true, (4623/31250)⟩⟩]
def state55 : List Endpoint := [⟨489, true, (4623/31250)⟩, ⟨269, true, (173709/1000000)⟩, ⟨29, true, (14881/125000)⟩, ⟨24, true, (221259/1000000)⟩, ⟨469, true, (378237/1000000)⟩, ⟨148, true, (43997/125000)⟩, ⟨146, true, (105009/250000)⟩, ⟨249, true, (489303/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨489, true, (4623/31250)⟩, ⟨269, true, (173709/1000000)⟩, ⟨29, true, (14881/125000)⟩, ⟨24, true, (221259/1000000)⟩, ⟨469, true, (378237/1000000)⟩, ⟨148, true, (43997/125000)⟩, ⟨146, true, (105009/250000)⟩, ⟨248, true, (352363/1000000)⟩, ⟨239, true, (391477/1000000)⟩, ⟨15, true, (14303/40000)⟩, ⟨37, true, (8951/25000)⟩, ⟨13, true, (360201/1000000)⟩, ⟨289, true, (357697/500000)⟩, ⟨89, true, (113947/250000)⟩, ⟨27, true, (132677/1000000)⟩, ⟨127, true, (19211/100000)⟩, ⟨17, true, (6863/40000)⟩, ⟨579, true, (128493/1000000)⟩, ⟨468, true, (166363/1000000)⟩, ⟨247, true, (235421/1000000)⟩, ⟨578, true, (15839/100000)⟩, ⟨456, true, (16633/125000)⟩, ⟨169, true, (36787/250000)⟩, ⟨367, true, (100277/1000000)⟩, ⟨457, true, (4083/40000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨349, false, (41017659311/50000000000)⟩, ⟨289, false, (876333/1000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨125, false, (411228156797/500000000000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 24, 29, 38, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 10, [2, 44, 66, 12, 38], ⟨129, true, (22817/200000)⟩⟩, ⟨.polynomial 11, [9, 44, 13, 54, 26], ⟨279, true, (16007/100000)⟩⟩, ⟨.polynomial 12, [63, 71, 8, 76, 62, 13, 44], ⟨126, true, (149143/1000000)⟩⟩, ⟨.polynomial 78, [61, 19, 55, 13, 60, 70, 30], ⟨47, true, (133407/1000000)⟩⟩, ⟨.polynomial 69, [61, 63, 10, 67, 59, 11, 34], ⟨346, true, (147473/1000000)⟩⟩, ⟨.polynomial 25, [49, 69, 17, 60, 4, 59, 35], ⟨369, true, (12477/100000)⟩⟩, ⟨.polynomial 27, [76, 55, 73, 63, 16, 58, 47], ⟨357, true, (9753/50000)⟩⟩, ⟨.polynomial 71, [78, 11, 20, 67, 9, 25, 36], ⟨46, true, (19139/100000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (19139/100000)⟩, ⟨357, true, (9753/50000)⟩, ⟨369, true, (12477/100000)⟩, ⟨346, true, (147473/1000000)⟩, ⟨47, true, (133407/1000000)⟩, ⟨126, true, (149143/1000000)⟩, ⟨279, true, (16007/100000)⟩, ⟨129, true, (22817/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [79, 25, 20, 75, 10, 28, 46], ⟨257, true, (69333/500000)⟩⟩, ⟨.polynomial 31, [16, 26, 9, 0, 21, 33, 42], ⟨578, true, (79201/500000)⟩⟩, ⟨.polynomial 32, [80, 55, 19, 63, 21, 27, 37], ⟨79, true, (150347/1000000)⟩⟩, ⟨.polynomial 80, [73, 54, 62, 9, 18, 28, 42], ⟨479, true, (46911/500000)⟩⟩, ⟨.polynomial 33, [81, 4, 7], ⟨34, true, (431863/1000000)⟩⟩, ⟨.polynomial 35, [9, 29, 62], ⟨14, true, (198991/500000)⟩⟩, ⟨.polynomial 42, [33, 12, 2], ⟨249, true, (489313/1000000)⟩⟩, ⟨.polynomial 73, [6, 13, 32], ⟨259, true, (427229/1000000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (427229/1000000)⟩, ⟨249, true, (489313/1000000)⟩, ⟨14, true, (198991/500000)⟩, ⟨34, true, (431863/1000000)⟩, ⟨479, true, (46911/500000)⟩, ⟨79, true, (150347/1000000)⟩, ⟨578, true, (79201/500000)⟩, ⟨257, true, (69333/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [56, 4, 5, 12, 88, 76, 17], ⟨267, true, (106053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 65, 33, 84, 20, 79, 78], ⟨247, true, (117711/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [57, 66, 34, 85, 5, 76, 75], ⟨347, true, (113921/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 67, 35, 86, 11, 40, 25], ⟨467, true, (181943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 15, 80, 84, 93, 31, 6], ⟨16, true, (87107/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 16, 81, 85, 35, 31, 17], ⟨67, true, (5149/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [58, 77, 19, 86, 29, 78, 27], ⟨468, true, (83187/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 78, 20, 87, 21, 76, 68], ⟨679, true, (51247/500000)⟩⟩]
def state58 : List Endpoint := [⟨679, true, (51247/500000)⟩, ⟨468, true, (83187/500000)⟩, ⟨67, true, (5149/31250)⟩, ⟨16, true, (87107/500000)⟩, ⟨467, true, (181943/1000000)⟩, ⟨347, true, (113921/500000)⟩, ⟨247, true, (117711/500000)⟩, ⟨267, true, (106053/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 73, 39, 6, 8, 74, 71], ⟨579, true, (25699/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [59, 2, 84, 85, 10, 37], ⟨269, true, (173711/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [58, 74, 41, 17, 33, 77, 31], ⟨478, true, (165991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 15, 80, 8, 82, 33, 49], ⟨167, true, (145113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 3, 81, 21, 39, 37, 94], ⟨17, true, (42897/250000)⟩⟩, ⟨.polynomial 56, [12, 5], ⟨289, true, (715397/1000000)⟩⟩, ⟨.polynomial 57, [99, 9, 85], ⟨13, true, (180107/500000)⟩⟩, ⟨.polynomial 58, [100, 9, 54], ⟨37, true, (71609/200000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (71609/200000)⟩, ⟨13, true, (180107/500000)⟩, ⟨289, true, (715397/1000000)⟩, ⟨17, true, (42897/250000)⟩, ⟨167, true, (145113/1000000)⟩, ⟨478, true, (165991/1000000)⟩, ⟨269, true, (173711/1000000)⟩, ⟨579, true, (25699/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨37, true, (71609/200000)⟩, ⟨13, true, (180107/500000)⟩, ⟨289, true, (715397/1000000)⟩, ⟨17, true, (42897/250000)⟩, ⟨167, true, (145113/1000000)⟩, ⟨478, true, (165991/1000000)⟩, ⟨269, true, (173711/1000000)⟩, ⟨579, true, (25699/200000)⟩, ⟨679, true, (51247/500000)⟩, ⟨468, true, (83187/500000)⟩, ⟨467, true, (181943/1000000)⟩, ⟨578, true, (79201/500000)⟩, ⟨369, true, (12477/100000)⟩, ⟨129, true, (22817/200000)⟩, ⟨389, false, (160771848511/250000000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨258, false, (818185663093/1000000000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨89, false, (43715385439/50000000000)⟩, ⟨49, false, (51551660213/62500000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 22, 26, 31, 57, 58, 59, 62, 63, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 59, [46, 3, 29], ⟨15, true, (89397/250000)⟩⟩, ⟨.polynomial 60, [44, 7, 13], ⟨239, true, (391481/1000000)⟩⟩, ⟨.polynomial 61, [41, 40, 11], ⟨248, true, (176187/500000)⟩⟩, ⟨.polynomial 65, [33, 13, 7], ⟨146, true, (52507/125000)⟩⟩, ⟨.polynomial 66, [34, 9, 31], ⟨148, true, (351991/1000000)⟩⟩, ⟨.polynomial 2, [57, 7, 55, 18, 22], ⟨29, true, (119049/1000000)⟩⟩, ⟨.polynomial 11, [4, 31, 8, 39, 20], ⟨279, true, (160071/1000000)⟩⟩, ⟨.polynomial 12, [47, 55, 3, 60, 46, 8, 31], ⟨126, true, (149147/1000000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (149147/1000000)⟩, ⟨279, true, (160071/1000000)⟩, ⟨29, true, (119049/1000000)⟩, ⟨148, true, (351991/1000000)⟩, ⟨146, true, (52507/125000)⟩, ⟨248, true, (176187/500000)⟩, ⟨239, true, (391481/1000000)⟩, ⟨15, true, (89397/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 78, [45, 11, 40, 8, 44, 54, 24], ⟨47, true, (133409/1000000)⟩⟩, ⟨.polynomial 69, [45, 47, 5, 51, 43, 6, 26], ⟨346, true, (147477/1000000)⟩⟩, ⟨.polynomial 27, [59, 40, 56, 46, 10, 42, 33], ⟨357, true, (195061/1000000)⟩⟩, ⟨.polynomial 30, [61, 18, 13, 57, 5, 22, 32], ⟨257, true, (138669/1000000)⟩⟩, ⟨.polynomial 32, [61, 38, 11, 45, 13, 19, 28], ⟨79, true, (150351/1000000)⟩⟩, ⟨.polynomial 80, [54, 38, 44, 6, 10, 20, 31], ⟨479, true, (3753/40000)⟩⟩, ⟨.polynomial 35, [5, 17, 44], ⟨14, true, (397997/1000000)⟩⟩, ⟨.polynomial 73, [3, 8, 22], ⟨259, true, (85447/200000)⟩⟩]
def state61 : List Endpoint := [⟨259, true, (85447/200000)⟩, ⟨14, true, (397997/1000000)⟩, ⟨479, true, (3753/40000)⟩, ⟨79, true, (150351/1000000)⟩, ⟨257, true, (138669/1000000)⟩, ⟨357, true, (195061/1000000)⟩, ⟨346, true, (147477/1000000)⟩, ⟨47, true, (133409/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [38, 2, 3, 7, 67, 55, 22], ⟨267, true, (53027/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 7, 56, 60, 69, 18, 2], ⟨16, true, (87109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [37, 52, 10, 61, 15, 53, 13], ⟨468, true, (83189/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 26, 52, 8, 20, 18, 64], ⟨17, true, (21449/125000)⟩⟩, ⟨.polynomial 56, [3, 28], ⟨289, true, (357699/500000)⟩⟩, ⟨.polynomial 57, [69, 3, 55], ⟨13, true, (180109/500000)⟩⟩, ⟨.polynomial 59, [68, 2, 51], ⟨15, true, (44699/125000)⟩⟩, ⟨.polynomial 61, [62, 61, 4], ⟨248, true, (176189/500000)⟩⟩]
def state62 : List Endpoint := [⟨248, true, (176189/500000)⟩, ⟨15, true, (44699/125000)⟩, ⟨13, true, (180109/500000)⟩, ⟨289, true, (357699/500000)⟩, ⟨17, true, (21449/125000)⟩, ⟨468, true, (83189/500000)⟩, ⟨16, true, (87109/500000)⟩, ⟨267, true, (53027/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨248, true, (176189/500000)⟩, ⟨15, true, (44699/125000)⟩, ⟨13, true, (180109/500000)⟩, ⟨289, true, (357699/500000)⟩, ⟨259, true, (85447/200000)⟩, ⟨279, true, (160071/1000000)⟩, ⟨579, true, (25699/200000)⟩, ⟨135, false, (174729/200000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 8, 17, 31, 40, 50, 52, 54, 57, 58, 59, 63, 67, 68, 69, 70, 71, 73, 74, 76] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 32, [20, 8, 1, 11, 2, 6, 7], ⟨79, true, (9397/62500)⟩⟩, ⟨.polynomial 37, [19, 0, 7], ⟨59, true, (371847/1000000)⟩⟩]
def state63 : List Endpoint := [⟨59, true, (371847/1000000)⟩, ⟨79, true, (9397/62500)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-180109/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-371847/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-176189/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-357699/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-85447/200000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-160071/1000000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
def factor16 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (180109/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((180109/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (371847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((371847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (176189/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((176189/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (357699/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((357699/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (85447/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((85447/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (160071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((160071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((68331/500000),(231683/500000)), ((3933/31250),(425681/1000000)), ((568979/1000000),(873427/1000000)), ((541967/1000000),(873427/1000000)), ((556233/1000000),(873427/1000000)), ((8578/15625),(2189/2500)), ((35677/100000),(160783/250000)), ((311/2500),(187481/500000)), ((28591/100000),(136339/250000)), ((262831/500000),(97757/125000)), ((841237/1000000),1), ((138863/1000000),(470511/1000000)), ((3933/31250),(425361/1000000)), ((409191/500000),1)]

def box0 : Box := [((124003/1000000),(463681/1000000)), ((123667/1000000),(428203/1000000)), ((566703/1000000),(174729/200000)), ((33737/62500),(174729/200000)), ((548151/1000000),(174729/200000)), ((537779/1000000),(875997/1000000)), ((177247/500000),(321907/500000)), ((124003/1000000),(377071/1000000)), ((251439/1000000),(550471/1000000)), ((482569/1000000),(391203/500000)), ((167813/200000),1), ((137687/1000000),(23577/50000)), ((123667/1000000),(449161/1000000)), ((709647/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(137687/1000000)⟩, ⟨1,0,false,(463681/1000000)⟩, ⟨2,4,true,(548151/1000000)⟩, ⟨2,12,false,(449161/1000000)⟩, ⟨3,3,true,(33737/62500)⟩, ⟨3,11,false,(23577/50000)⟩, ⟨4,1,false,(428203/1000000)⟩, ⟨4,10,true,(167813/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124003/1000000),(463681/1000000)), ((123667/1000000),(428203/1000000)), ((566703/1000000),(174727/200000)), ((33737/62500),(174729/200000)), ((275451/500000),(174729/200000)), ((537779/1000000),(875997/1000000)), ((177247/500000),(321901/500000)), ((124003/1000000),(377071/1000000)), ((141869/500000),(110079/200000)), ((482569/1000000),(78233/100000)), ((167813/200000),1), ((137687/1000000),(23577/50000)), ((123667/1000000),(44641/100000)), ((408177/500000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(408177/500000)⟩, ⟨5,4,true,(275451/500000)⟩, ⟨5,12,false,(44641/100000)⟩, ⟨6,2,false,(174727/200000)⟩, ⟨7,6,false,(321901/500000)⟩, ⟨8,8,true,(141869/500000)⟩, ⟨9,9,false,(78233/100000)⟩, ⟨10,8,false,(110079/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((33703/250000),(463681/1000000)), ((62737/500000),(428203/1000000)), ((566703/1000000),(174727/200000)), ((33737/62500),(174727/200000)), ((275451/500000),(174727/200000)), ((33737/62500),(875997/1000000)), ((177247/500000),(321901/500000)), ((124003/1000000),(375741/1000000)), ((141869/500000),(110079/200000)), ((102991/200000),(78233/100000)), ((167813/200000),1), ((137687/1000000),(23577/50000)), ((123667/1000000),(430811/1000000)), ((408177/500000),1)]
def cutGroup2 : List Cut := [⟨10,9,true,(102991/200000)⟩, ⟨11,7,false,(375741/1000000)⟩, ⟨12,12,false,(430811/1000000)⟩, ⟨13,5,true,(33737/62500)⟩, ⟨14,4,false,(174727/200000)⟩, ⟨15,3,false,(174727/200000)⟩, ⟨16,0,true,(33703/250000)⟩, ⟨17,1,true,(62737/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((33703/250000),(463681/1000000)), ((62737/500000),(426113/1000000)), ((566703/1000000),(174727/200000)), ((540729/1000000),(174727/200000)), ((276727/500000),(174727/200000)), ((136783/250000),(875997/1000000)), ((177247/500000),(321901/500000)), ((124003/1000000),(375741/1000000)), ((141869/500000),(110079/200000)), ((102991/200000),(78233/100000)), ((105109/125000),1), ((68897/500000),(4707/10000)), ((62737/500000),(430811/1000000)), ((408177/500000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(68897/500000)⟩, ⟨1,5,true,(136783/250000)⟩, ⟨2,4,true,(276727/500000)⟩, ⟨18,12,true,(62737/500000)⟩, ⟨3,3,true,(540729/1000000)⟩, ⟨3,11,false,(4707/10000)⟩, ⟨4,1,false,(426113/1000000)⟩, ⟨4,10,true,(105109/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((33703/250000),(463681/1000000)), ((62737/500000),(426113/1000000)), ((566703/1000000),(174723/200000)), ((540729/1000000),(174727/200000)), ((276727/500000),(174727/200000)), ((136783/250000),(54731/62500)), ((177247/500000),(321701/500000)), ((31077/250000),(375741/1000000)), ((57109/200000),(4369/8000)), ((102991/200000),(195527/250000)), ((105109/125000),1), ((68897/500000),(4707/10000)), ((62737/500000),(430811/1000000)), ((20451/25000),1)]
def cutGroup4 : List Cut := [⟨4,13,true,(20451/25000)⟩, ⟨6,2,false,(174723/200000)⟩, ⟨19,5,false,(54731/62500)⟩, ⟨20,7,true,(31077/250000)⟩, ⟨7,6,false,(321701/500000)⟩, ⟨8,8,true,(57109/200000)⟩, ⟨9,9,false,(195527/250000)⟩, ⟨10,8,false,(4369/8000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((33703/250000),(463681/1000000)), ((5021/40000),(426113/1000000)), ((568569/1000000),(174723/200000)), ((540729/1000000),(174727/200000)), ((276727/500000),(174723/200000)), ((136783/250000),(54731/62500)), ((8909/25000),(321701/500000)), ((31077/250000),(187599/500000)), ((57109/200000),(4369/8000)), ((524047/1000000),(195527/250000)), ((105109/125000),1), ((68897/500000),(4707/10000)), ((5021/40000),(426271/1000000)), ((20451/25000),1)]
def cutGroup5 : List Cut := [⟨10,9,true,(524047/1000000)⟩, ⟨11,7,false,(187599/500000)⟩, ⟨21,6,true,(8909/25000)⟩, ⟨12,12,false,(426271/1000000)⟩, ⟨14,4,false,(174723/200000)⟩, ⟨22,12,true,(5021/40000)⟩, ⟨23,1,true,(5021/40000)⟩, ⟨24,2,true,(568569/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((68331/500000),(231683/500000)), ((125839/1000000),(426113/1000000)), ((568569/1000000),(174723/200000)), ((540729/1000000),(174723/200000)), ((556233/1000000),(174723/200000)), ((8578/15625),(54731/62500)), ((8909/25000),(321701/500000)), ((31077/250000),(187599/500000)), ((57109/200000),(4369/8000)), ((524047/1000000),(195527/250000)), ((105109/125000),1), ((138863/1000000),(4707/10000)), ((125839/1000000),(426271/1000000)), ((20451/25000),1)]
def cutGroup6 : List Cut := [⟨15,3,false,(174723/200000)⟩, ⟨16,0,true,(68331/500000)⟩, ⟨17,1,true,(125839/1000000)⟩, ⟨0,11,true,(138863/1000000)⟩, ⟨1,0,false,(231683/500000)⟩, ⟨1,5,true,(8578/15625)⟩, ⟨2,4,true,(556233/1000000)⟩, ⟨18,12,true,(125839/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((68331/500000),(231683/500000)), ((125839/1000000),(425681/1000000)), ((568569/1000000),(873427/1000000)), ((541967/1000000),(174723/200000)), ((556233/1000000),(174723/200000)), ((8578/15625),(54727/62500)), ((8909/25000),(321701/500000)), ((311/2500),(187599/500000)), ((57109/200000),(4369/8000)), ((524047/1000000),(195527/250000)), ((841237/1000000),1), ((138863/1000000),(470511/1000000)), ((125839/1000000),(426271/1000000)), ((409191/500000),1)]
def cutGroup7 : List Cut := [⟨3,3,true,(541967/1000000)⟩, ⟨3,11,false,(470511/1000000)⟩, ⟨4,1,false,(425681/1000000)⟩, ⟨4,10,true,(841237/1000000)⟩, ⟨4,13,true,(409191/500000)⟩, ⟨6,2,false,(873427/1000000)⟩, ⟨19,5,false,(54727/62500)⟩, ⟨20,7,true,(311/2500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((68331/500000),(231683/500000)), ((125839/1000000),(425681/1000000)), ((568569/1000000),(873427/1000000)), ((541967/1000000),(174723/200000)), ((556233/1000000),(174723/200000)), ((8578/15625),(54727/62500)), ((35677/100000),(160783/250000)), ((311/2500),(187481/500000)), ((28591/100000),(136339/250000)), ((262831/500000),(97757/125000)), ((841237/1000000),1), ((138863/1000000),(470511/1000000)), ((125839/1000000),(425361/1000000)), ((409191/500000),1)]
def cutGroup8 : List Cut := [⟨7,6,false,(160783/250000)⟩, ⟨8,8,true,(28591/100000)⟩, ⟨9,9,false,(97757/125000)⟩, ⟨10,8,false,(136339/250000)⟩, ⟨10,9,true,(262831/500000)⟩, ⟨11,7,false,(187481/500000)⟩, ⟨21,6,true,(35677/100000)⟩, ⟨12,12,false,(425361/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,4,false,(873427/1000000)⟩, ⟨25,5,false,(2189/2500)⟩, ⟨22,12,true,(3933/31250)⟩, ⟨23,1,true,(3933/31250)⟩, ⟨24,2,true,(568979/1000000)⟩, ⟨15,3,false,(873427/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  exact coordinate_bounds p hbox hs hstate63


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-41981522211/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8611577009/62500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12127282883/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((39807436017/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-23275414207/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-50690419111/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-162133594147/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1695119977/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-38922250883/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((21050484389/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-18750621051/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-67874163629/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4285578403/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (625460881569/1000000000000)⟩, ⟨158, false, (809225742083/1000000000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨134, false, (874363608633/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨259, false, (747571/1000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨237, false, (73080298247/125000000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨38, false, (93921327183/200000000000)⟩, ⟨37, false, (63823398691/100000000000)⟩, ⟨13, false, (322704200263/500000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨28, false, (93281498149/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (18750621051/200000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (329973752537/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (697273253/1250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (453787961373/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (8611577009/62500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨34, true, (73454406719/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (625460881569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((625460881569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (809225742083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((809225742083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (734908991999/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((734908991999/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (639515245853/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((639515245853/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (747571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((747571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (873427/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((873427/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (818056592521/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((818056592521/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874363608633/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874363608633/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (27317/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((27317/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25769284963/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25769284963/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (747571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((747571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (814380558649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((814380558649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1022159247/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1022159247/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (27317/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((27317/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (5016521197/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((5016521197/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27353953591/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27353953591/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (73080298247/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((73080298247/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (1636432919/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((1636432919/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (652948695817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((652948695817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (26970655967/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((26970655967/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (322703225999/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((322703225999/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (322704200263/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((322704200263/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (5077049587/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((5077049587/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (369469/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((369469/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (203048351077/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((203048351077/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (93921327183/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((93921327183/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (63823398691/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((63823398691/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (322704200263/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((322704200263/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873427/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873427/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (821524349047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((821524349047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (93281498149/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((93281498149/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (18750621051/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-18750621051/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (329973752537/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-329973752537/1000000000000))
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
    floor_seed hs (4,5,1) true (125608694309/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125608694309/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (697273253/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-697273253/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (239374247343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-239374247343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (21714247013/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21714247013/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (126573/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-126573/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (453787961373/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-453787961373/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (21840063639/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-21840063639/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (91622777229/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-91622777229/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (8611577009/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8611577009/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (434679138583/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-434679138583/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (178475650953/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-178475650953/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (140768234241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-140768234241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (73454406719/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-73454406719/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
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
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (-1,[578, 29]), (1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (-1,[289, 57]), (1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (8,3,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (-1,[268, 469]), (1,[269, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 2 4 5 8
def clause : Clause := [[(-1,[245, 789]), (-1,[458, 279]), (1,[258, 479]), (-1,[248, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 7 0 1 8 9
def clause : Clause := [[(-1,[18, 379]), (-1,[189, 37]), (1,[89, 137]), (-1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 3 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 71, 50], ⟨39, true, (64757/200000)⟩⟩, ⟨.polynomial 1, [62, 60, 37], ⟨258, true, (279753/1000000)⟩⟩, ⟨.polynomial 2, [83, 76, 80, 78, 30], ⟨18, true, (227971/1000000)⟩⟩, ⟨.polynomial 3, [89, 66, 87, 68, 12], ⟨24, true, (216199/1000000)⟩⟩, ⟨.polynomial 4, [90, 62, 88, 64, 13], ⟨29, true, (54867/500000)⟩⟩, ⟨.polynomial 5, [69, 63, 67, 64, 19], ⟨269, true, (83119/500000)⟩⟩, ⟨.polynomial 6, [88, 60, 84, 63, 35], ⟨358, true, (106727/1000000)⟩⟩, ⟨.polynomial 7, [90, 59, 87, 63, 34], ⟨346, true, (16393/125000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (16393/125000)⟩, ⟨358, true, (106727/1000000)⟩, ⟨269, true, (83119/500000)⟩, ⟨29, true, (54867/500000)⟩, ⟨24, true, (216199/1000000)⟩, ⟨18, true, (227971/1000000)⟩, ⟨258, true, (279753/1000000)⟩, ⟨39, true, (64757/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 62, 86, 64, 37], ⟨138, true, (26993/125000)⟩⟩, ⟨.polynomial 9, [91, 61, 89, 62, 36], ⟨356, true, (80757/500000)⟩⟩, ⟨.polynomial 10, [85, 48, 84, 49, 31], ⟨578, true, (55091/500000)⟩⟩, ⟨.polynomial 11, [6, 43, 84, 69, 30], ⟨129, true, (6891/62500)⟩⟩, ⟨.polynomial 12, [11, 44, 85, 60, 31], ⟨139, true, (134733/1000000)⟩⟩, ⟨.polynomial 13, [80, 44, 71, 62, 16], ⟨279, true, (17687/125000)⟩⟩, ⟨.polynomial 14, [79, 94, 57, 101, 78, 95, 43], ⟨126, true, (124977/1000000)⟩⟩, ⟨.polynomial 15, [80, 93, 56, 102, 78, 96, 44], ⟨128, true, (77941/250000)⟩⟩]
def state1 : List Endpoint := [⟨128, true, (77941/250000)⟩, ⟨126, true, (124977/1000000)⟩, ⟨279, true, (17687/125000)⟩, ⟨139, true, (134733/1000000)⟩, ⟨129, true, (6891/62500)⟩, ⟨578, true, (55091/500000)⟩, ⟨356, true, (80757/500000)⟩, ⟨138, true, (26993/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49, 98, 65, 92, 3, 91, 36], ⟨137, true, (140753/1000000)⟩⟩, ⟨.polynomial 17, [48, 99, 65, 92, 66, 91, 37], ⟨378, true, (183973/1000000)⟩⟩, ⟨.polynomial 18, [60, 92, 52, 95, 59, 93, 39], ⟨478, true, (64277/500000)⟩⟩, ⟨.polynomial 19, [1, 92, 50, 100, 68, 16, 22], ⟨17, true, (50239/500000)⟩⟩, ⟨.polynomial 20, [101, 84, 72, 16, 100, 85, 38], ⟨16, true, (148299/1000000)⟩⟩, ⟨.polynomial 21, [78, 106, 98, 91, 103, 85, 50], ⟨256, true, (3931/40000)⟩⟩, ⟨.polynomial 22, [97, 80, 11, 17, 96, 8, 32], ⟨78, true, (92391/500000)⟩⟩, ⟨.polynomial 23, [19, 75, 87, 104, 108, 79, 40], ⟨46, true, (36871/250000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (36871/250000)⟩, ⟨78, true, (92391/500000)⟩, ⟨256, true, (3931/40000)⟩, ⟨16, true, (148299/1000000)⟩, ⟨17, true, (50239/500000)⟩, ⟨478, true, (64277/500000)⟩, ⟨378, true, (183973/1000000)⟩, ⟨137, true, (140753/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 7, 70, 105, 99, 80, 29], ⟨47, true, (11627/100000)⟩⟩, ⟨.polynomial 25, [89, 16, 84, 81, 88, 77, 42], ⟨468, true, (147447/1000000)⟩⟩, ⟨.polynomial 26, [4, 17, 85, 79, 24, 78, 43], ⟨568, true, (7571/50000)⟩⟩, ⟨.polynomial 27, [59, 97, 85, 79, 15, 78, 36], ⟨369, true, (122169/1000000)⟩⟩, ⟨.polynomial 28, [12, 77, 60, 97, 16, 10, 36], ⟨137, true, (145421/1000000)⟩⟩, ⟨.polynomial 29, [111, 71, 104, 85, 108, 76, 52], ⟨357, true, (93307/500000)⟩⟩, ⟨.polynomial 30, [105, 71, 7, 77, 104, 72, 53], ⟨578, true, (121231/1000000)⟩⟩, ⟨.polynomial 31, [115, 66, 89, 106, 26, 0, 50], ⟨257, true, (6013/50000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (6013/50000)⟩, ⟨578, true, (121231/1000000)⟩, ⟨357, true, (93307/500000)⟩, ⟨137, true, (145421/1000000)⟩, ⟨369, true, (122169/1000000)⟩, ⟨568, true, (7571/50000)⟩, ⟨468, true, (147447/1000000)⟩, ⟨47, true, (11627/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [114, 65, 108, 81, 113, 67, 37], ⟨79, true, (14921/125000)⟩⟩, ⟨.polynomial 33, [113, 9, 25], ⟨34, true, (92907/250000)⟩⟩, ⟨.polynomial 34, [114, 13, 86], ⟨13, true, (334299/1000000)⟩⟩, ⟨.polynomial 35, [10, 15, 77], ⟨14, true, (77437/250000)⟩⟩, ⟨.polynomial 36, [111, 16, 75], ⟨15, true, (143239/500000)⟩⟩, ⟨.polynomial 37, [112, 4, 72], ⟨59, true, (38171/125000)⟩⟩, ⟨.polynomial 38, [108, 102, 30], ⟨234, true, (39643/125000)⟩⟩, ⟨.polynomial 39, [109, 24, 91], ⟨123, true, (310977/1000000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (310977/1000000)⟩, ⟨234, true, (39643/125000)⟩, ⟨59, true, (38171/125000)⟩, ⟨15, true, (143239/500000)⟩, ⟨14, true, (77437/250000)⟩, ⟨13, true, (334299/1000000)⟩, ⟨34, true, (92907/250000)⟩, ⟨79, true, (14921/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [110, 34, 12], ⟨239, true, (381407/1000000)⟩⟩, ⟨.polynomial 41, [105, 100, 15], ⟨248, true, (333447/1000000)⟩⟩, ⟨.polynomial 42, [20, 101, 15], ⟨258, true, (68539/200000)⟩⟩, ⟨.polynomial 43, [29, 51, 74], ⟨278, false, (19989/31250)⟩⟩, ⟨.polynomial 44, [14, 93, 79], ⟨359, true, (186307/500000)⟩⟩, ⟨.polynomial 45, [27, 94, 76], ⟨389, true, (369973/1000000)⟩⟩, ⟨.polynomial 46, [88, 27, 80], ⟨148, true, (157277/500000)⟩⟩, ⟨.polynomial 47, [131, 3], ⟨27, true, (2091/20000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (2091/20000)⟩, ⟨148, true, (157277/500000)⟩, ⟨389, true, (369973/1000000)⟩, ⟨359, true, (186307/500000)⟩, ⟨278, false, (19989/31250)⟩, ⟨258, true, (68539/200000)⟩, ⟨248, true, (333447/1000000)⟩, ⟨239, true, (381407/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨27, true, (2091/20000)⟩, ⟨148, true, (157277/500000)⟩, ⟨389, true, (369973/1000000)⟩, ⟨359, true, (186307/500000)⟩, ⟨258, true, (68539/200000)⟩, ⟨248, true, (333447/1000000)⟩, ⟨239, true, (381407/1000000)⟩, ⟨123, true, (310977/1000000)⟩, ⟨234, true, (39643/125000)⟩, ⟨59, true, (38171/125000)⟩, ⟨15, true, (143239/500000)⟩, ⟨14, true, (77437/250000)⟩, ⟨13, true, (334299/1000000)⟩, ⟨34, true, (92907/250000)⟩, ⟨79, true, (14921/125000)⟩, ⟨257, true, (6013/50000)⟩, ⟨578, true, (121231/1000000)⟩, ⟨357, true, (93307/500000)⟩, ⟨137, true, (145421/1000000)⟩, ⟨47, true, (11627/100000)⟩, ⟨46, true, (36871/250000)⟩, ⟨256, true, (3931/40000)⟩, ⟨16, true, (148299/1000000)⟩, ⟨378, true, (183973/1000000)⟩, ⟨126, true, (124977/1000000)⟩, ⟨279, true, (17687/125000)⟩, ⟨139, true, (134733/1000000)⟩, ⟨129, true, (6891/62500)⟩, ⟨356, true, (80757/500000)⟩, ⟨358, true, (106727/1000000)⟩, ⟨269, true, (83119/500000)⟩, ⟨24, true, (216199/1000000)⟩, ⟨189, false, (625460881569/1000000000000)⟩, ⟨158, false, (809225742083/1000000000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨134, false, (874363608633/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨237, false, (73080298247/125000000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨38, false, (93921327183/200000000000)⟩, ⟨37, false, (63823398691/100000000000)⟩, ⟨13, false, (322704200263/500000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨28, false, (93281498149/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (329973752537/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 27, 30, 33, 34, 35, 36, 38, 41, 42, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 90, 92, 93, 95, 97, 99, 100, 102, 103, 104, 105, 106, 107, 112, 113, 114, 116, 118, 120, 121, 122, 123, 125, 126, 127, 128, 130, 132, 133, 134, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [12, 57], ⟨17, true, (62867/500000)⟩⟩, ⟨.polynomial 49, [8, 48], ⟨127, true, (66627/500000)⟩⟩, ⟨.polynomial 50, [5, 37], ⟨589, true, (139679/1000000)⟩⟩, ⟨.polynomial 51, [11], ⟨123, true, (39643/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 86, 92, 102, 15, 88, 5], ⟨146, true, (178907/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 81, 27, 100, 18, 84], ⟨346, true, (32943/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 82, 28, 101, 98, 86, 79], ⟨456, true, (16681/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 83, 29, 102, 97, 36, 74], ⟨568, true, (186151/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (186151/1000000)⟩, ⟨456, true, (16681/125000)⟩, ⟨346, true, (32943/250000)⟩, ⟨146, true, (178907/500000)⟩, ⟨123, true, (39643/125000)⟩, ⟨589, true, (139679/1000000)⟩, ⟨127, true, (66627/500000)⟩, ⟨17, true, (62867/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 83, 96, 103, 97, 34, 71], ⟨169, true, (138099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [63, 79, 8, 28, 18, 80, 75], ⟨579, true, (119727/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 78, 9, 101, 41, 95, 94], ⟨247, true, (48053/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 79, 10, 102, 31, 4, 6], ⟨467, true, (839/5000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [63, 2, 26, 103, 110, 33, 42], ⟨267, true, (6533/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [64, 3, 27, 104, 110, 17, 94], ⟨278, true, (350579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 8, 97, 101, 113, 26, 25], ⟨16, true, (158239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 9, 98, 102, 15, 109, 34], ⟨67, true, (65533/500000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (65533/500000)⟩, ⟨16, true, (158239/1000000)⟩, ⟨278, true, (350579/1000000)⟩, ⟨267, true, (6533/62500)⟩, ⟨467, true, (839/5000)⟩, ⟨247, true, (48053/200000)⟩, ⟨579, true, (119727/1000000)⟩, ⟨169, true, (138099/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [64, 92, 40, 103, 101, 96, 89], ⟨456, true, (133981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 93, 41, 104, 22, 94, 18], ⟨468, true, (158639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 94, 42, 105, 43, 92, 82], ⟨679, true, (9989/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 95, 43, 106, 100, 21, 82], ⟨689, true, (355331/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [63, 88, 18, 35, 25, 92, 21], ⟨478, true, (152929/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [61, 83, 46, 7, 106, 93, 92], ⟨457, true, (102601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 92, 40, 100, 25, 93, 88], ⟨579, true, (6137/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 92, 97, 101, 19, 107, 50], ⟨127, true, (183313/1000000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (183313/1000000)⟩, ⟨579, true, (6137/50000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨478, true, (152929/1000000)⟩, ⟨689, true, (355331/1000000)⟩, ⟨679, true, (9989/100000)⟩, ⟨468, true, (158639/1000000)⟩, ⟨456, true, (133981/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (183313/1000000)⟩, ⟨579, true, (6137/50000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨478, true, (152929/1000000)⟩, ⟨689, true, (355331/1000000)⟩, ⟨679, true, (9989/100000)⟩, ⟨468, true, (158639/1000000)⟩, ⟨456, true, (133981/1000000)⟩, ⟨67, true, (65533/500000)⟩, ⟨16, true, (158239/1000000)⟩, ⟨278, true, (350579/1000000)⟩, ⟨267, true, (6533/62500)⟩, ⟨467, true, (839/5000)⟩, ⟨247, true, (48053/200000)⟩, ⟨169, true, (138099/1000000)⟩, ⟨568, true, (186151/1000000)⟩, ⟨146, true, (178907/500000)⟩, ⟨589, true, (139679/1000000)⟩, ⟨389, true, (369973/1000000)⟩, ⟨239, true, (381407/1000000)⟩, ⟨15, true, (143239/500000)⟩, ⟨13, true, (334299/1000000)⟩, ⟨257, true, (6013/50000)⟩, ⟨578, true, (121231/1000000)⟩, ⟨357, true, (93307/500000)⟩, ⟨256, true, (3931/40000)⟩, ⟨378, true, (183973/1000000)⟩, ⟨129, true, (6891/62500)⟩, ⟨356, true, (80757/500000)⟩, ⟨24, true, (216199/1000000)⟩, ⟨189, false, (625460881569/1000000000000)⟩, ⟨158, false, (809225742083/1000000000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨38, false, (93921327183/200000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 26, 30, 34, 36, 39, 40, 41, 45, 47, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 61, 66, 70, 68, 16, 14], ⟨167, true, (136301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 2, 67, 25, 22, 21, 82], ⟨17, true, (78343/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [35, 57, 68, 28, 21, 75], ⟨279, true, (39097/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [35, 61, 6, 65, 32, 93, 91], ⟨27, true, (132127/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 62, 27, 64, 32, 72, 71], ⟨367, true, (100873/1000000)⟩⟩, ⟨.polynomial 52, [61, 38], ⟨139, true, (182533/1000000)⟩⟩, ⟨.polynomial 53, [24, 36], ⟨138, true, (122431/500000)⟩⟩, ⟨.polynomial 54, [18, 12], ⟨289, true, (177817/250000)⟩⟩]
def state9 : List Endpoint := [⟨289, true, (177817/250000)⟩, ⟨138, true, (122431/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨27, true, (132127/1000000)⟩, ⟨279, true, (39097/250000)⟩, ⟨17, true, (78343/500000)⟩, ⟨167, true, (136301/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [94, 17, 76], ⟨13, true, (344239/1000000)⟩⟩, ⟨.polynomial 56, [95, 17, 4], ⟨37, true, (324939/1000000)⟩⟩, ⟨.polynomial 57, [93, 8, 70], ⟨15, true, (171343/500000)⟩⟩, ⟨.polynomial 58, [86, 85, 17], ⟨248, true, (344639/1000000)⟩⟩, ⟨.polynomial 59, [25, 9, 73], ⟨249, true, (489653/1000000)⟩⟩, ⟨.polynomial 1, [38, 87, 28], ⟨258, true, (188713/500000)⟩⟩, ⟨.polynomial 60, [76, 26, 13], ⟨146, true, (397101/1000000)⟩⟩, ⟨.polynomial 61, [77, 18, 73], ⟨148, true, (338929/1000000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (338929/1000000)⟩, ⟨146, true, (397101/1000000)⟩, ⟨258, true, (188713/500000)⟩, ⟨249, true, (489653/1000000)⟩, ⟨248, true, (344639/1000000)⟩, ⟨15, true, (171343/500000)⟩, ⟨37, true, (324939/1000000)⟩, ⟨13, true, (344239/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [7, 98, 101, 5, 69], ⟨18, true, (140391/500000)⟩⟩, ⟨.polynomial 3, [107, 5, 105, 93, 55], ⟨24, true, (223601/1000000)⟩⟩, ⟨.polynomial 4, [108, 10, 106, 45, 56], ⟨29, true, (1469/12500)⟩⟩, ⟨.polynomial 5, [94, 11, 6, 93, 61], ⟨269, true, (86967/500000)⟩⟩, ⟨.polynomial 62, [8, 37, 12, 84, 59], ⟨489, true, (28067/200000)⟩⟩, ⟨.polynomial 11, [2, 77, 102, 13, 67], ⟨129, true, (114633/1000000)⟩⟩, ⟨.polynomial 13, [41, 77, 14, 88, 55], ⟨279, true, (158899/1000000)⟩⟩, ⟨.polynomial 63, [100, 109, 30, 114, 98, 110, 77], ⟨256, true, (99653/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (99653/1000000)⟩, ⟨279, true, (158899/1000000)⟩, ⟨129, true, (114633/1000000)⟩, ⟨489, true, (28067/200000)⟩, ⟨269, true, (86967/500000)⟩, ⟨29, true, (1469/12500)⟩, ⟨24, true, (223601/1000000)⟩, ⟨18, true, (140391/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [100, 110, 9, 115, 99, 15, 78], ⟨126, true, (36433/250000)⟩⟩, ⟨.polynomial 16, [82, 112, 91, 14, 19, 108, 72], ⟨137, true, (156817/1000000)⟩⟩, ⟨.polynomial 17, [81, 113, 44, 109, 92, 108, 73], ⟨378, true, (98541/500000)⟩⟩, ⟨.polynomial 20, [18, 102, 95, 9, 113, 103, 72], ⟨16, true, (31729/200000)⟩⟩, ⟨.polynomial 64, [99, 102, 13, 106, 96, 16, 66], ⟨346, true, (36219/250000)⟩⟩, ⟨.polynomial 24, [113, 3, 31, 20, 112, 100, 64], ⟨47, true, (130283/1000000)⟩⟩, ⟨.polynomial 25, [105, 23, 104, 101, 18, 98, 74], ⟨468, true, (80441/500000)⟩⟩, ⟨.polynomial 27, [87, 110, 23, 99, 9, 98, 69], ⟨369, true, (12461/100000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (12461/100000)⟩, ⟨468, true, (80441/500000)⟩, ⟨47, true, (130283/1000000)⟩, ⟨346, true, (36219/250000)⟩, ⟨16, true, (31729/200000)⟩, ⟨378, true, (98541/500000)⟩, ⟨137, true, (156817/1000000)⟩, ⟨126, true, (36433/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [119, 94, 115, 103, 22, 97, 82], ⟨357, true, (194423/1000000)⟩⟩, ⟨.polynomial 65, [55, 17, 43, 98, 19, 95, 76], ⟨578, true, (34243/250000)⟩⟩, ⟨.polynomial 66, [124, 3, 17, 109, 122, 19, 72], ⟨46, true, (36833/200000)⟩⟩, ⟨.polynomial 31, [123, 36, 27, 118, 16, 1, 81], ⟨257, true, (33743/250000)⟩⟩, ⟨.polynomial 67, [24, 37, 15, 0, 28, 38, 77], ⟨578, true, (153543/1000000)⟩⟩, ⟨.polynomial 68, [28, 41, 31, 117, 118, 104, 88], ⟨168, true, (22769/125000)⟩⟩, ⟨.polynomial 32, [125, 95, 27, 104, 29, 39, 73], ⟨79, true, (144817/1000000)⟩⟩, ⟨.polynomial 34, [125, 11, 107], ⟨13, true, (68929/200000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (68929/200000)⟩, ⟨79, true, (144817/1000000)⟩, ⟨168, true, (22769/125000)⟩, ⟨578, true, (153543/1000000)⟩, ⟨257, true, (33743/250000)⟩, ⟨46, true, (36833/200000)⟩, ⟨578, true, (34243/250000)⟩, ⟨357, true, (194423/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨13, true, (68929/200000)⟩, ⟨79, true, (144817/1000000)⟩, ⟨168, true, (22769/125000)⟩, ⟨578, true, (153543/1000000)⟩, ⟨257, true, (33743/250000)⟩, ⟨46, true, (36833/200000)⟩, ⟨357, true, (194423/1000000)⟩, ⟨369, true, (12461/100000)⟩, ⟨468, true, (80441/500000)⟩, ⟨47, true, (130283/1000000)⟩, ⟨346, true, (36219/250000)⟩, ⟨378, true, (98541/500000)⟩, ⟨126, true, (36433/250000)⟩, ⟨256, true, (99653/1000000)⟩, ⟨279, true, (158899/1000000)⟩, ⟨129, true, (114633/1000000)⟩, ⟨269, true, (86967/500000)⟩, ⟨24, true, (223601/1000000)⟩, ⟨148, true, (338929/1000000)⟩, ⟨146, true, (397101/1000000)⟩, ⟨15, true, (171343/500000)⟩, ⟨37, true, (324939/1000000)⟩, ⟨289, true, (177817/250000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨27, true, (132127/1000000)⟩, ⟨17, true, (78343/500000)⟩, ⟨127, true, (183313/1000000)⟩, ⟨579, true, (6137/50000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨456, true, (133981/1000000)⟩, ⟨247, true, (48053/200000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨38, false, (93921327183/200000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 35, 36, 38, 40, 41, 42, 47, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [9, 26, 62], ⟨14, true, (379969/1000000)⟩⟩, ⟨.polynomial 37, [83, 2, 29], ⟨59, true, (360557/1000000)⟩⟩, ⟨.polynomial 39, [80, 14, 70], ⟨123, true, (82933/250000)⟩⟩, ⟨.polynomial 40, [81, 19, 10], ⟨239, true, (48943/125000)⟩⟩, ⟨.polynomial 41, [78, 77, 12], ⟨248, true, (173441/500000)⟩⟩, ⟨.polynomial 69, [36, 19, 66], ⟨249, true, (123041/250000)⟩⟩, ⟨.polynomial 70, [10, 20, 34], ⟨259, true, (416611/1000000)⟩⟩, ⟨.polynomial 71, [19, 80, 9], ⟨128, true, (105221/250000)⟩⟩]
def state14 : List Endpoint := [⟨128, true, (105221/250000)⟩, ⟨259, true, (416611/1000000)⟩, ⟨249, true, (123041/250000)⟩, ⟨248, true, (173441/500000)⟩, ⟨239, true, (48943/125000)⟩, ⟨123, true, (82933/250000)⟩, ⟨59, true, (360557/1000000)⟩, ⟨14, true, (379969/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [14, 74, 36], ⟨359, true, (410163/1000000)⟩⟩, ⟨.polynomial 45, [20, 75, 64], ⟨389, true, (191541/500000)⟩⟩, ⟨.polynomial 50, [1, 43], ⟨589, true, (76877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [63, 78, 90, 96, 91, 34, 67], ⟨169, true, (73783/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [62, 74, 38, 21, 10, 75, 71], ⟨579, true, (126673/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 73, 39, 95, 30, 89, 88], ⟨247, true, (241331/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 74, 40, 96, 19, 44, 33], ⟨467, true, (89563/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [62, 2, 16, 97, 103, 28, 31], ⟨267, true, (21231/200000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (21231/200000)⟩, ⟨467, true, (89563/500000)⟩, ⟨247, true, (241331/1000000)⟩, ⟨579, true, (126673/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨589, true, (76877/500000)⟩, ⟨389, true, (191541/500000)⟩, ⟨359, true, (410163/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 26, 90, 94, 105, 16, 15], ⟨16, true, (33943/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 27, 91, 95, 42, 38, 26], ⟨67, true, (158417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [62, 86, 30, 96, 94, 90, 83], ⟨456, true, (33503/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [63, 87, 31, 97, 14, 88, 37], ⟨468, true, (164011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 88, 32, 98, 34, 86, 77], ⟨679, true, (51181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 89, 33, 99, 43, 11, 77], ⟨689, true, (363587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 84, 49, 8, 15, 85, 81], ⟨579, true, (63691/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [65, 3, 96, 97, 17, 45], ⟨269, true, (174297/1000000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (174297/1000000)⟩, ⟨579, true, (63691/500000)⟩, ⟨689, true, (363587/1000000)⟩, ⟨679, true, (51181/500000)⟩, ⟨468, true, (164011/1000000)⟩, ⟨456, true, (33503/250000)⟩, ⟨67, true, (158417/1000000)⟩, ⟨16, true, (33943/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [64, 84, 51, 28, 19, 88, 42], ⟨478, true, (81233/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [62, 3, 1, 98, 62], ⟨269, false, (417557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 87, 92, 96, 94, 45, 14], ⟨167, true, (71769/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 4, 93, 33, 27, 47, 107], ⟨17, true, (8347/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [61, 83, 94, 39, 25, 20, 43], ⟨127, true, (190739/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [62, 84, 95, 40, 25, 51], ⟨279, true, (160373/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [62, 88, 5, 92, 47, 119, 117], ⟨27, true, (16633/125000)⟩⟩, ⟨.polynomial 54, [15, 10], ⟨289, true, (715367/1000000)⟩⟩]
def state17 : List Endpoint := [⟨289, true, (715367/1000000)⟩, ⟨27, true, (16633/125000)⟩, ⟨279, true, (160373/1000000)⟩, ⟨127, true, (190739/1000000)⟩, ⟨17, true, (8347/50000)⟩, ⟨167, true, (71769/500000)⟩, ⟨269, false, (417557/1000000)⟩, ⟨478, true, (81233/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨289, true, (715367/1000000)⟩, ⟨27, true, (16633/125000)⟩, ⟨279, true, (160373/1000000)⟩, ⟨127, true, (190739/1000000)⟩, ⟨17, true, (8347/50000)⟩, ⟨167, true, (71769/500000)⟩, ⟨269, false, (417557/1000000)⟩, ⟨478, true, (81233/500000)⟩, ⟨269, true, (174297/1000000)⟩, ⟨579, true, (63691/500000)⟩, ⟨689, true, (363587/1000000)⟩, ⟨679, true, (51181/500000)⟩, ⟨468, true, (164011/1000000)⟩, ⟨456, true, (33503/250000)⟩, ⟨67, true, (158417/1000000)⟩, ⟨16, true, (33943/200000)⟩, ⟨267, true, (21231/200000)⟩, ⟨467, true, (89563/500000)⟩, ⟨247, true, (241331/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨589, true, (76877/500000)⟩, ⟨389, true, (191541/500000)⟩, ⟨128, true, (105221/250000)⟩, ⟨578, true, (153543/1000000)⟩, ⟨369, true, (12461/100000)⟩, ⟨129, true, (114633/1000000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 35, 39, 47, 55, 56, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [81, 15, 64], ⟨13, true, (71143/200000)⟩⟩, ⟨.polynomial 56, [82, 15, 28], ⟨37, true, (35229/100000)⟩⟩, ⟨.polynomial 57, [80, 6, 58], ⟨15, true, (17647/50000)⟩⟩, ⟨.polynomial 72, [77, 19, 30], ⟨237, true, (75007/250000)⟩⟩, ⟨.polynomial 73, [78, 12, 28], ⟨239, true, (391907/1000000)⟩⟩, ⟨.polynomial 58, [75, 74, 17], ⟨248, true, (350011/1000000)⟩⟩, ⟨.polynomial 59, [24, 8, 63], ⟨249, true, (30919/62500)⟩⟩, ⟨.polynomial 60, [65, 24, 12], ⟨146, true, (25979/62500)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (25979/62500)⟩, ⟨249, true, (30919/62500)⟩, ⟨248, true, (350011/1000000)⟩, ⟨239, true, (391907/1000000)⟩, ⟨237, true, (75007/250000)⟩, ⟨15, true, (17647/50000)⟩, ⟨37, true, (35229/100000)⟩, ⟨13, true, (71143/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 61, [66, 15, 62], ⟨148, true, (174233/500000)⟩⟩, ⟨.polynomial 74, [26, 66, 20], ⟨469, true, (46811/125000)⟩⟩, ⟨.polynomial 2, [9, 87, 90, 7, 59], ⟨18, true, (289769/1000000)⟩⟩, ⟨.polynomial 3, [96, 5, 94, 82, 46], ⟨24, true, (224207/1000000)⟩⟩, ⟨.polynomial 4, [97, 12, 95, 37, 47], ⟨29, true, (119463/1000000)⟩⟩, ⟨.polynomial 5, [83, 13, 6, 82, 52], ⟨269, true, (175259/1000000)⟩⟩, ⟨.polynomial 75, [84, 24, 83, 4, 20], ⟨468, true, (164387/1000000)⟩⟩, ⟨.polynomial 62, [9, 35, 15, 75, 51], ⟨489, true, (73887/500000)⟩⟩]
def state19 : List Endpoint := [⟨489, true, (73887/500000)⟩, ⟨468, true, (164387/1000000)⟩, ⟨269, true, (175259/1000000)⟩, ⟨29, true, (119463/1000000)⟩, ⟨24, true, (224207/1000000)⟩, ⟨18, true, (289769/1000000)⟩, ⟨469, true, (46811/125000)⟩, ⟨148, true, (174233/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [3, 68, 92, 16, 59], ⟨129, true, (115703/1000000)⟩⟩, ⟨.polynomial 13, [12, 68, 17, 79, 47], ⟨279, true, (80511/500000)⟩⟩, ⟨.polynomial 14, [89, 99, 10, 104, 88, 17, 68], ⟨126, true, (149133/1000000)⟩⟩, ⟨.polynomial 17, [70, 101, 40, 97, 81, 96, 63], ⟨378, true, (198971/1000000)⟩⟩, ⟨.polynomial 76, [88, 24, 81, 18, 87, 98, 52], ⟨47, true, (132657/1000000)⟩⟩, ⟨.polynomial 64, [88, 90, 13, 94, 85, 15, 56], ⟨346, true, (5903/40000)⟩⟩, ⟨.polynomial 27, [74, 96, 22, 86, 5, 85, 57], ⟨369, true, (125193/1000000)⟩⟩, ⟨.polynomial 28, [45, 85, 75, 19, 6, 3, 57], ⟨137, true, (166873/1000000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (166873/1000000)⟩, ⟨369, true, (125193/1000000)⟩, ⟨346, true, (5903/40000)⟩, ⟨47, true, (132657/1000000)⟩, ⟨378, true, (198971/1000000)⟩, ⟨126, true, (149133/1000000)⟩, ⟨279, true, (80511/500000)⟩, ⟨129, true, (115703/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [106, 82, 102, 91, 22, 85, 71], ⟨357, true, (6221/31250)⟩⟩, ⟨.polynomial 66, [110, 10, 14, 95, 108, 17, 60], ⟨46, true, (95927/500000)⟩⟩, ⟨.polynomial 31, [109, 35, 26, 104, 13, 49, 69], ⟨257, true, (34879/250000)⟩⟩, ⟨.polynomial 67, [21, 36, 11, 0, 27, 55, 65], ⟨578, true, (79277/500000)⟩⟩, ⟨.polynomial 68, [27, 38, 54, 103, 104, 91, 76], ⟨168, true, (190789/1000000)⟩⟩, ⟨.polynomial 32, [111, 82, 26, 91, 28, 38, 61], ⟨79, true, (37353/250000)⟩⟩, ⟨.polynomial 77, [102, 81, 90, 12, 24, 39, 66], ⟨479, true, (94061/1000000)⟩⟩, ⟨.polynomial 35, [10, 35, 89], ⟨14, true, (392597/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (392597/1000000)⟩, ⟨479, true, (94061/1000000)⟩, ⟨79, true, (37353/250000)⟩, ⟨168, true, (190789/1000000)⟩, ⟨578, true, (79277/500000)⟩, ⟨257, true, (34879/250000)⟩, ⟨46, true, (95927/500000)⟩, ⟨357, true, (6221/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [106, 13, 96], ⟨123, true, (335133/1000000)⟩⟩, ⟨.polynomial 40, [107, 19, 10], ⟨239, true, (98363/250000)⟩⟩, ⟨.polynomial 41, [104, 103, 19], ⟨248, true, (350387/1000000)⟩⟩, ⟨.polynomial 69, [53, 17, 4], ⟨249, true, (248207/500000)⟩⟩, ⟨.polynomial 70, [9, 18, 45], ⟨259, true, (5349/12500)⟩⟩, ⟨.polynomial 71, [18, 106, 8], ⟨128, true, (216461/500000)⟩⟩, ⟨.polynomial 44, [13, 100, 47], ⟨359, true, (209727/500000)⟩⟩, ⟨.polynomial 45, [19, 101, 90], ⟨389, true, (384971/1000000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (384971/1000000)⟩, ⟨359, true, (209727/500000)⟩, ⟨128, true, (216461/500000)⟩, ⟨259, true, (5349/12500)⟩, ⟨249, true, (248207/500000)⟩, ⟨248, true, (350387/1000000)⟩, ⟨239, true, (98363/250000)⟩, ⟨123, true, (335133/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [1, 70], ⟨589, true, (157237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [87, 10, 11, 20, 125, 111, 27], ⟨267, true, (106433/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [87, 98, 46, 120, 30, 114, 113], ⟨247, true, (241419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [88, 99, 47, 121, 17, 56, 35], ⟨467, true, (182931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [86, 22, 114, 118, 129, 43, 12], ⟨16, true, (17309/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [87, 23, 115, 119, 46, 43, 24], ⟨67, true, (164031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [87, 110, 27, 120, 118, 114, 107], ⟨456, true, (134017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [88, 111, 28, 121, 12, 112, 38], ⟨468, true, (20733/125000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (20733/125000)⟩, ⟨456, true, (134017/1000000)⟩, ⟨67, true, (164031/1000000)⟩, ⟨16, true, (17309/100000)⟩, ⟨467, true, (182931/1000000)⟩, ⟨247, true, (241419/1000000)⟩, ⟨267, true, (106433/1000000)⟩, ⟨589, true, (157237/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨468, true, (20733/125000)⟩, ⟨456, true, (134017/1000000)⟩, ⟨67, true, (164031/1000000)⟩, ⟨16, true, (17309/100000)⟩, ⟨467, true, (182931/1000000)⟩, ⟨247, true, (241419/1000000)⟩, ⟨267, true, (106433/1000000)⟩, ⟨589, true, (157237/1000000)⟩, ⟨389, true, (384971/1000000)⟩, ⟨128, true, (216461/500000)⟩, ⟨259, true, (5349/12500)⟩, ⟨249, true, (248207/500000)⟩, ⟨248, true, (350387/1000000)⟩, ⟨239, true, (98363/250000)⟩, ⟨123, true, (335133/1000000)⟩, ⟨479, true, (94061/1000000)⟩, ⟨578, true, (79277/500000)⟩, ⟨257, true, (34879/250000)⟩, ⟨357, true, (6221/31250)⟩, ⟨137, true, (166873/1000000)⟩, ⟨369, true, (125193/1000000)⟩, ⟨378, true, (198971/1000000)⟩, ⟨126, true, (149133/1000000)⟩, ⟨279, true, (80511/500000)⟩, ⟨129, true, (115703/1000000)⟩, ⟨24, true, (224207/1000000)⟩, ⟨148, true, (174233/500000)⟩, ⟨146, true, (25979/62500)⟩, ⟨15, true, (17647/50000)⟩, ⟨13, true, (71143/200000)⟩, ⟨289, true, (715367/1000000)⟩, ⟨127, true, (190739/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 20, 21, 23, 24, 25, 28, 29, 30, 31, 36, 39, 40, 45, 47, 48, 51, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 70, 22, 80, 23, 68, 60], ⟨679, true, (12833/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [49, 71, 23, 81, 31, 9, 60], ⟨689, true, (365141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 66, 33, 7, 12, 67, 64], ⟨579, true, (128583/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [49, 3, 78, 79, 14, 33], ⟨269, true, (175507/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 67, 35, 21, 16, 70, 30], ⟨478, true, (82929/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [46, 3, 1, 80, 46], ⟨269, false, (416003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 21, 74, 78, 76, 33, 38], ⟨167, true, (9103/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 4, 75, 25, 36, 35, 89], ⟨17, true, (42631/250000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (42631/250000)⟩, ⟨167, true, (9103/62500)⟩, ⟨269, false, (416003/1000000)⟩, ⟨478, true, (82929/500000)⟩, ⟨269, true, (175507/1000000)⟩, ⟨579, true, (128583/1000000)⟩, ⟨689, true, (365141/1000000)⟩, ⟨679, true, (12833/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [45, 66, 76, 29, 22, 17, 32], ⟨127, true, (193743/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [46, 67, 77, 30, 22, 39], ⟨279, true, (161247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [46, 71, 5, 74, 35, 101, 99], ⟨27, true, (133141/1000000)⟩⟩, ⟨.polynomial 54, [17, 10], ⟨289, true, (715947/1000000)⟩⟩, ⟨.polynomial 55, [99, 15, 82], ⟨13, true, (35909/100000)⟩⟩, ⟨.polynomial 56, [100, 15, 47], ⟨37, true, (22369/62500)⟩⟩, ⟨.polynomial 57, [98, 6, 77], ⟨15, true, (89131/250000)⟩⟩, ⟨.polynomial 73, [95, 11, 35], ⟨239, true, (3937/10000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (3937/10000)⟩, ⟨15, true, (89131/250000)⟩, ⟨37, true, (22369/62500)⟩, ⟨13, true, (35909/100000)⟩, ⟨289, true, (715947/1000000)⟩, ⟨27, true, (133141/1000000)⟩, ⟨279, true, (161247/1000000)⟩, ⟨127, true, (193743/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [92, 91, 16], ⟨248, true, (43983/125000)⟩⟩, ⟨.polynomial 59, [22, 7, 32], ⟨249, true, (496727/1000000)⟩⟩, ⟨.polynomial 60, [82, 22, 11], ⟨146, true, (421579/1000000)⟩⟩, ⟨.polynomial 61, [83, 14, 80], ⟨148, true, (175929/500000)⟩⟩, ⟨.polynomial 74, [24, 35, 19], ⟨469, true, (47457/125000)⟩⟩, ⟨.polynomial 2, [8, 104, 107, 6, 77], ⟨18, true, (292593/1000000)⟩⟩, ⟨.polynomial 3, [113, 5, 111, 99, 64], ⟨24, true, (7013/31250)⟩⟩, ⟨.polynomial 4, [114, 11, 112, 47, 65], ⟨29, true, (119891/1000000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (119891/1000000)⟩, ⟨24, true, (7013/31250)⟩, ⟨18, true, (292593/1000000)⟩, ⟨469, true, (47457/125000)⟩, ⟨148, true, (175929/500000)⟩, ⟨146, true, (421579/1000000)⟩, ⟨249, true, (496727/1000000)⟩, ⟨248, true, (43983/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 5, [100, 12, 6, 99, 70], ⟨269, true, (43909/250000)⟩⟩, ⟨.polynomial 75, [101, 23, 100, 4, 19], ⟨468, true, (166503/1000000)⟩⟩, ⟨.polynomial 62, [9, 33, 14, 92, 69], ⟨489, true, (29939/200000)⟩⟩, ⟨.polynomial 11, [3, 86, 109, 15, 77], ⟨129, true, (1811/15625)⟩⟩, ⟨.polynomial 13, [12, 86, 16, 96, 65], ⟨279, true, (161367/1000000)⟩⟩, ⟨.polynomial 14, [106, 116, 10, 121, 105, 16, 86], ⟨126, true, (18773/125000)⟩⟩, ⟨.polynomial 17, [88, 118, 38, 114, 98, 113, 81], ⟨378, true, (199243/1000000)⟩⟩, ⟨.polynomial 64, [104, 106, 12, 110, 101, 14, 73], ⟨346, true, (148451/1000000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (148451/1000000)⟩, ⟨378, true, (199243/1000000)⟩, ⟨126, true, (18773/125000)⟩, ⟨279, true, (161367/1000000)⟩, ⟨129, true, (1811/15625)⟩, ⟨489, true, (29939/200000)⟩, ⟨468, true, (166503/1000000)⟩, ⟨269, true, (43909/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨346, true, (148451/1000000)⟩, ⟨378, true, (199243/1000000)⟩, ⟨126, true, (18773/125000)⟩, ⟨279, true, (161367/1000000)⟩, ⟨129, true, (1811/15625)⟩, ⟨489, true, (29939/200000)⟩, ⟨468, true, (166503/1000000)⟩, ⟨269, true, (43909/250000)⟩, ⟨29, true, (119891/1000000)⟩, ⟨24, true, (7013/31250)⟩, ⟨18, true, (292593/1000000)⟩, ⟨148, true, (175929/500000)⟩, ⟨146, true, (421579/1000000)⟩, ⟨248, true, (43983/125000)⟩, ⟨15, true, (89131/250000)⟩, ⟨37, true, (22369/62500)⟩, ⟨13, true, (35909/100000)⟩, ⟨289, true, (715947/1000000)⟩, ⟨27, true, (133141/1000000)⟩, ⟨127, true, (193743/1000000)⟩, ⟨17, true, (42631/250000)⟩, ⟨579, true, (128583/1000000)⟩, ⟨689, true, (365141/1000000)⟩, ⟨456, true, (134017/1000000)⟩, ⟨247, true, (241419/1000000)⟩, ⟨578, true, (79277/500000)⟩, ⟨137, true, (166873/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 29, 30, 33, 37, 48, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [80, 26, 30, 16, 79, 68, 34], ⟨47, true, (67041/500000)⟩⟩, ⟨.polynomial 27, [55, 76, 18, 66, 5, 65, 38], ⟨369, true, (125281/1000000)⟩⟩, ⟨.polynomial 78, [12, 65, 56, 17, 79, 3, 47], ⟨137, true, (168697/1000000)⟩⟩, ⟨.polynomial 29, [86, 62, 82, 71, 18, 65, 52], ⟨357, true, (100013/500000)⟩⟩, ⟨.polynomial 66, [90, 10, 14, 75, 88, 16, 41], ⟨46, true, (194413/1000000)⟩⟩, ⟨.polynomial 31, [89, 26, 22, 84, 13, 30, 50], ⟨257, true, (140739/1000000)⟩⟩, ⟨.polynomial 67, [19, 27, 11, 0, 23, 36, 46], ⟨578, true, (159891/1000000)⟩⟩, ⟨.polynomial 68, [23, 29, 35, 83, 84, 71, 57], ⟨168, true, (192987/1000000)⟩⟩]
def state28 : List Endpoint := [⟨168, true, (192987/1000000)⟩, ⟨578, true, (159891/1000000)⟩, ⟨257, true, (140739/1000000)⟩, ⟨46, true, (194413/1000000)⟩, ⟨357, true, (100013/500000)⟩, ⟨137, true, (168697/1000000)⟩, ⟨369, true, (125281/1000000)⟩, ⟨47, true, (67041/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [91, 63, 22, 71, 24, 29, 42], ⟨79, true, (7539/50000)⟩⟩, ⟨.polynomial 77, [82, 62, 70, 12, 22, 30, 47], ⟨479, true, (94909/1000000)⟩⟩, ⟨.polynomial 35, [9, 30, 69], ⟨14, true, (198803/500000)⟩⟩, ⟨.polynomial 39, [86, 13, 76], ⟨123, true, (42023/125000)⟩⟩, ⟨.polynomial 40, [87, 19, 10], ⟨239, true, (393917/1000000)⟩⟩, ⟨.polynomial 41, [84, 83, 19], ⟨248, true, (352503/1000000)⟩⟩, ⟨.polynomial 69, [38, 17, 4], ⟨249, true, (99539/200000)⟩⟩, ⟨.polynomial 70, [9, 18, 36], ⟨259, true, (430689/1000000)⟩⟩]
def state29 : List Endpoint := [⟨259, true, (430689/1000000)⟩, ⟨249, true, (99539/200000)⟩, ⟨248, true, (352503/1000000)⟩, ⟨239, true, (393917/1000000)⟩, ⟨123, true, (42023/125000)⟩, ⟨14, true, (198803/500000)⟩, ⟨479, true, (94909/1000000)⟩, ⟨79, true, (7539/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 71, [18, 86, 8], ⟨128, true, (436171/1000000)⟩⟩, ⟨.polynomial 44, [13, 80, 38], ⟨359, true, (421609/1000000)⟩⟩, ⟨.polynomial 45, [19, 81, 71], ⟨389, true, (385243/1000000)⟩⟩, ⟨.polynomial 50, [1, 51], ⟨589, true, (31609/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [68, 10, 11, 19, 105, 91, 27], ⟨267, true, (106639/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 79, 41, 100, 30, 94, 93], ⟨247, true, (241449/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 80, 42, 101, 17, 45, 34], ⟨467, true, (36831/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [67, 23, 94, 98, 109, 39, 12], ⟨16, true, (43571/250000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (43571/250000)⟩, ⟨467, true, (36831/200000)⟩, ⟨247, true, (241449/1000000)⟩, ⟨267, true, (106639/1000000)⟩, ⟨589, true, (31609/200000)⟩, ⟨389, true, (385243/1000000)⟩, ⟨359, true, (421609/1000000)⟩, ⟨128, true, (436171/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 24, 95, 99, 42, 39, 23], ⟨67, true, (20661/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 90, 27, 100, 98, 94, 87], ⟨456, true, (67009/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [69, 91, 28, 101, 12, 92, 37], ⟨468, true, (166647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 92, 29, 102, 30, 90, 82], ⟨679, true, (102713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 93, 30, 103, 45, 9, 82], ⟨689, true, (22841/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [71, 88, 48, 7, 13, 89, 86], ⟨579, true, (64439/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [71, 3, 100, 101, 15, 47], ⟨269, true, (5493/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [70, 89, 50, 25, 17, 92, 42], ⟨478, true, (33413/200000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (33413/200000)⟩, ⟨269, true, (5493/31250)⟩, ⟨579, true, (64439/500000)⟩, ⟨689, true, (22841/62500)⟩, ⟨679, true, (102713/1000000)⟩, ⟨468, true, (166647/1000000)⟩, ⟨456, true, (67009/500000)⟩, ⟨67, true, (20661/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [68, 3, 1, 102, 68], ⟨269, false, (51961/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 23, 96, 100, 98, 45, 60], ⟨167, true, (1829/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [67, 4, 97, 30, 50, 48, 111], ⟨17, true, (34331/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [67, 88, 98, 36, 23, 18, 39], ⟨127, true, (194511/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [68, 89, 99, 37, 23, 53], ⟨279, true, (161399/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [68, 93, 5, 96, 46, 123, 121], ⟨27, true, (133167/1000000)⟩⟩, ⟨.polynomial 54, [17, 10], ⟨289, true, (358101/500000)⟩⟩, ⟨.polynomial 55, [121, 15, 104], ⟨13, true, (90071/250000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (90071/250000)⟩, ⟨289, true, (358101/500000)⟩, ⟨27, true, (133167/1000000)⟩, ⟨279, true, (161399/1000000)⟩, ⟨127, true, (194511/1000000)⟩, ⟨17, true, (34331/200000)⟩, ⟨167, true, (1829/12500)⟩, ⟨269, false, (51961/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨13, true, (90071/250000)⟩, ⟨289, true, (358101/500000)⟩, ⟨27, true, (133167/1000000)⟩, ⟨279, true, (161399/1000000)⟩, ⟨127, true, (194511/1000000)⟩, ⟨17, true, (34331/200000)⟩, ⟨167, true, (1829/12500)⟩, ⟨269, false, (51961/125000)⟩, ⟨478, true, (33413/200000)⟩, ⟨269, true, (5493/31250)⟩, ⟨579, true, (64439/500000)⟩, ⟨689, true, (22841/62500)⟩, ⟨679, true, (102713/1000000)⟩, ⟨468, true, (166647/1000000)⟩, ⟨456, true, (67009/500000)⟩, ⟨67, true, (20661/125000)⟩, ⟨467, true, (36831/200000)⟩, ⟨247, true, (241449/1000000)⟩, ⟨589, true, (31609/200000)⟩, ⟨389, true, (385243/1000000)⟩, ⟨479, true, (94909/1000000)⟩, ⟨578, true, (159891/1000000)⟩, ⟨137, true, (168697/1000000)⟩, ⟨369, true, (125281/1000000)⟩, ⟨129, true, (1811/15625)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨345, true, (126573/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 30, 33, 37, 38, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [80, 15, 27], ⟨37, true, (359161/1000000)⟩⟩, ⟨.polynomial 57, [78, 6, 57], ⟨15, true, (71531/200000)⟩⟩, ⟨.polynomial 73, [75, 11, 25], ⟨239, true, (394057/1000000)⟩⟩, ⟨.polynomial 58, [72, 71, 16], ⟨248, true, (352647/1000000)⟩⟩, ⟨.polynomial 59, [21, 7, 24], ⟨249, true, (497757/1000000)⟩⟩, ⟨.polynomial 60, [62, 21, 11], ⟨146, true, (16939/40000)⟩⟩, ⟨.polynomial 61, [63, 14, 60], ⟨148, true, (70613/200000)⟩⟩, ⟨.polynomial 74, [23, 27, 19], ⟨469, true, (381777/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (381777/1000000)⟩, ⟨148, true, (70613/200000)⟩, ⟨146, true, (16939/40000)⟩, ⟨249, true, (497757/1000000)⟩, ⟨248, true, (352647/1000000)⟩, ⟨239, true, (394057/1000000)⟩, ⟨15, true, (71531/200000)⟩, ⟨37, true, (359161/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [8, 84, 87, 6, 57], ⟨18, true, (293549/1000000)⟩⟩, ⟨.polynomial 3, [93, 5, 91, 79, 44], ⟨24, true, (28063/125000)⟩⟩, ⟨.polynomial 4, [94, 11, 92, 34, 45], ⟨29, true, (119987/1000000)⟩⟩, ⟨.polynomial 5, [80, 12, 6, 79, 50], ⟨269, true, (87911/500000)⟩⟩, ⟨.polynomial 75, [81, 23, 80, 4, 19], ⟨468, true, (6687/40000)⟩⟩, ⟨.polynomial 62, [9, 31, 14, 72, 49], ⟨489, true, (6009/40000)⟩⟩, ⟨.polynomial 11, [3, 66, 89, 15, 57], ⟨129, true, (115963/1000000)⟩⟩, ⟨.polynomial 13, [12, 66, 16, 76, 45], ⟨279, true, (10091/62500)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (10091/62500)⟩, ⟨129, true, (115963/1000000)⟩, ⟨489, true, (6009/40000)⟩, ⟨468, true, (6687/40000)⟩, ⟨269, true, (87911/500000)⟩, ⟨29, true, (119987/1000000)⟩, ⟨24, true, (28063/125000)⟩, ⟨18, true, (293549/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [86, 96, 10, 101, 85, 16, 66], ⟨126, true, (75267/500000)⟩⟩, ⟨.polynomial 17, [68, 98, 36, 94, 78, 93, 61], ⟨378, true, (199283/1000000)⟩⟩, ⟨.polynomial 64, [84, 86, 12, 90, 81, 14, 53], ⟨346, true, (148753/1000000)⟩⟩, ⟨.polynomial 24, [97, 41, 47, 19, 96, 85, 51], ⟨47, true, (26919/200000)⟩⟩, ⟨.polynomial 27, [72, 93, 21, 83, 5, 82, 55], ⟨369, true, (31329/250000)⟩⟩, ⟨.polynomial 78, [12, 82, 73, 20, 96, 3, 64], ⟨137, true, (16921/100000)⟩⟩, ⟨.polynomial 29, [103, 79, 99, 88, 21, 82, 69], ⟨357, true, (2503/12500)⟩⟩, ⟨.polynomial 66, [107, 10, 14, 92, 105, 17, 58], ⟨46, true, (97619/500000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (97619/500000)⟩, ⟨357, true, (2503/12500)⟩, ⟨137, true, (16921/100000)⟩, ⟨369, true, (31329/250000)⟩, ⟨47, true, (26919/200000)⟩, ⟨346, true, (148753/1000000)⟩, ⟨378, true, (199283/1000000)⟩, ⟨126, true, (75267/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [106, 34, 25, 101, 13, 45, 67], ⟨257, true, (70533/500000)⟩⟩, ⟨.polynomial 67, [21, 35, 11, 0, 26, 53, 63], ⟨578, true, (160297/1000000)⟩⟩, ⟨.polynomial 68, [26, 37, 52, 100, 101, 88, 74], ⟨168, true, (193663/1000000)⟩⟩, ⟨.polynomial 32, [108, 80, 25, 88, 27, 37, 59], ⟨79, true, (151197/1000000)⟩⟩, ⟨.polynomial 77, [99, 79, 87, 12, 24, 38, 64], ⟨479, true, (95171/1000000)⟩⟩, ⟨.polynomial 35, [9, 34, 86], ⟨14, true, (1597/4000)⟩⟩, ⟨.polynomial 39, [103, 13, 93], ⟨123, true, (168267/500000)⟩⟩, ⟨.polynomial 40, [104, 19, 10], ⟨239, true, (197069/500000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (197069/500000)⟩, ⟨123, true, (168267/500000)⟩, ⟨14, true, (1597/4000)⟩, ⟨479, true, (95171/1000000)⟩, ⟨79, true, (151197/1000000)⟩, ⟨168, true, (193663/1000000)⟩, ⟨578, true, (160297/1000000)⟩, ⟨257, true, (70533/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [101, 100, 19], ⟨248, true, (14127/40000)⟩⟩, ⟨.polynomial 69, [50, 17, 4], ⟨249, true, (124519/250000)⟩⟩, ⟨.polynomial 70, [9, 18, 44], ⟨259, true, (2157/5000)⟩⟩, ⟨.polynomial 71, [18, 103, 8], ⟨128, true, (437197/1000000)⟩⟩, ⟨.polynomial 44, [13, 97, 46], ⟨359, true, (211059/500000)⟩⟩, ⟨.polynomial 45, [19, 98, 88], ⟨389, true, (385283/1000000)⟩⟩, ⟨.polynomial 50, [1, 68], ⟨589, true, (39559/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [85, 10, 11, 19, 122, 108, 27], ⟨267, true, (53361/500000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (53361/500000)⟩, ⟨589, true, (39559/250000)⟩, ⟨389, true, (385283/1000000)⟩, ⟨359, true, (211059/500000)⟩, ⟨128, true, (437197/1000000)⟩, ⟨259, true, (2157/5000)⟩, ⟨249, true, (124519/250000)⟩, ⟨248, true, (14127/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [85, 96, 45, 117, 30, 111, 110], ⟨247, true, (241461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [86, 97, 46, 118, 17, 55, 35], ⟨467, true, (46137/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [84, 23, 111, 115, 126, 42, 12], ⟨16, true, (5459/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [85, 24, 112, 116, 45, 42, 23], ⟨67, true, (82779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [85, 107, 27, 117, 115, 111, 104], ⟨456, true, (134019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 108, 28, 118, 29, 106, 98], ⟨679, true, (51363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 109, 29, 119, 47, 8, 98], ⟨689, true, (182779/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [87, 104, 51, 6, 12, 105, 102], ⟨579, true, (128953/1000000)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (128953/1000000)⟩, ⟨689, true, (182779/500000)⟩, ⟨679, true, (51363/500000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨67, true, (82779/500000)⟩, ⟨16, true, (5459/31250)⟩, ⟨467, true, (46137/250000)⟩, ⟨247, true, (241461/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨579, true, (128953/1000000)⟩, ⟨689, true, (182779/500000)⟩, ⟨679, true, (51363/500000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨67, true, (82779/500000)⟩, ⟨16, true, (5459/31250)⟩, ⟨467, true, (46137/250000)⟩, ⟨247, true, (241461/1000000)⟩, ⟨267, true, (53361/500000)⟩, ⟨589, true, (39559/250000)⟩, ⟨389, true, (385283/1000000)⟩, ⟨128, true, (437197/1000000)⟩, ⟨249, true, (124519/250000)⟩, ⟨248, true, (14127/40000)⟩, ⟨239, true, (197069/500000)⟩, ⟨123, true, (168267/500000)⟩, ⟨479, true, (95171/1000000)⟩, ⟨578, true, (160297/1000000)⟩, ⟨257, true, (70533/500000)⟩, ⟨357, true, (2503/12500)⟩, ⟨137, true, (16921/100000)⟩, ⟨369, true, (31329/250000)⟩, ⟨378, true, (199283/1000000)⟩, ⟨129, true, (115963/1000000)⟩, ⟨468, true, (6687/40000)⟩, ⟨24, true, (28063/125000)⟩, ⟨148, true, (70613/200000)⟩, ⟨146, true, (16939/40000)⟩, ⟨15, true, (71531/200000)⟩, ⟨13, true, (90071/250000)⟩, ⟨289, true, (358101/500000)⟩, ⟨127, true, (194511/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 22, 23, 25, 26, 27, 30, 33, 35, 38, 41, 42, 46, 48, 49, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [46, 24, 74, 75, 12, 30], ⟨269, true, (43967/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [45, 64, 32, 19, 14, 67, 27], ⟨478, true, (167453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [43, 3, 1, 76, 43], ⟨269, false, (207793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 19, 71, 75, 73, 30, 35], ⟨167, true, (18317/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 4, 72, 23, 33, 32, 85], ⟨17, true, (172029/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [42, 63, 73, 27, 20, 16, 28], ⟨127, true, (194753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [43, 64, 74, 28, 20, 36], ⟨279, true, (40367/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [43, 68, 5, 71, 32, 97, 95], ⟨27, true, (66589/500000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (66589/500000)⟩, ⟨279, true, (40367/250000)⟩, ⟨127, true, (194753/1000000)⟩, ⟨17, true, (172029/1000000)⟩, ⟨167, true, (18317/125000)⟩, ⟨269, false, (207793/500000)⟩, ⟨478, true, (167453/1000000)⟩, ⟨269, true, (43967/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 54, [16, 10], ⟨289, true, (358149/500000)⟩⟩, ⟨.polynomial 55, [95, 14, 79], ⟨13, true, (22543/62500)⟩⟩, ⟨.polynomial 56, [96, 14, 44], ⟨37, true, (359431/1000000)⟩⟩, ⟨.polynomial 57, [94, 6, 74], ⟨15, true, (358029/1000000)⟩⟩, ⟨.polynomial 73, [91, 11, 33], ⟨239, true, (49273/125000)⟩⟩, ⟨.polynomial 59, [20, 6, 29], ⟨249, true, (4981/10000)⟩⟩, ⟨.polynomial 60, [78, 20, 10], ⟨146, true, (106021/250000)⟩⟩, ⟨.polynomial 61, [79, 13, 76], ⟨148, true, (353453/1000000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (353453/1000000)⟩, ⟨146, true, (106021/250000)⟩, ⟨249, true, (4981/10000)⟩, ⟨239, true, (49273/125000)⟩, ⟨15, true, (358029/1000000)⟩, ⟨37, true, (359431/1000000)⟩, ⟨13, true, (22543/62500)⟩, ⟨289, true, (358149/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [22, 32, 18], ⟨469, true, (76489/200000)⟩⟩, ⟨.polynomial 2, [7, 99, 102, 5, 73], ⟨18, true, (293869/1000000)⟩⟩, ⟨.polynomial 3, [108, 31, 106, 94, 60], ⟨24, true, (56141/250000)⟩⟩, ⟨.polynomial 4, [109, 10, 107, 42, 61], ⟨29, true, (60009/500000)⟩⟩, ⟨.polynomial 5, [95, 11, 6, 94, 66], ⟨269, true, (87943/500000)⟩⟩, ⟨.polynomial 75, [96, 22, 95, 4, 18], ⟨468, true, (41847/250000)⟩⟩, ⟨.polynomial 62, [35, 31, 13, 88, 65], ⟨489, true, (150421/1000000)⟩⟩, ⟨.polynomial 11, [3, 82, 104, 14, 73], ⟨129, true, (115983/1000000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (115983/1000000)⟩, ⟨489, true, (150421/1000000)⟩, ⟨468, true, (41847/250000)⟩, ⟨269, true, (87943/500000)⟩, ⟨29, true, (60009/500000)⟩, ⟨24, true, (56141/250000)⟩, ⟨18, true, (293869/1000000)⟩, ⟨469, true, (76489/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 13, [11, 82, 15, 92, 61], ⟨279, true, (161489/1000000)⟩⟩, ⟨.polynomial 14, [101, 111, 10, 116, 100, 15, 82], ⟨126, true, (150649/1000000)⟩⟩, ⟨.polynomial 17, [84, 113, 36, 109, 94, 108, 77], ⟨378, true, (24911/125000)⟩⟩, ⟨.polynomial 64, [100, 101, 12, 105, 97, 40, 69], ⟨346, true, (74441/500000)⟩⟩, ⟨.polynomial 24, [112, 48, 63, 18, 111, 101, 67], ⟨47, true, (134747/1000000)⟩⟩, ⟨.polynomial 27, [88, 108, 20, 99, 5, 98, 71], ⟨369, true, (125329/1000000)⟩⟩, ⟨.polynomial 78, [12, 98, 89, 19, 111, 3, 80], ⟨137, true, (169333/1000000)⟩⟩, ⟨.polynomial 29, [118, 95, 114, 104, 20, 98, 85], ⟨357, true, (100143/500000)⟩⟩]
def state42 : List Endpoint := [⟨357, true, (100143/500000)⟩, ⟨137, true, (169333/1000000)⟩, ⟨369, true, (125329/1000000)⟩, ⟨47, true, (134747/1000000)⟩, ⟨346, true, (74441/500000)⟩, ⟨378, true, (24911/125000)⟩, ⟨126, true, (150649/1000000)⟩, ⟨279, true, (161489/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨357, true, (100143/500000)⟩, ⟨137, true, (169333/1000000)⟩, ⟨369, true, (125329/1000000)⟩, ⟨47, true, (134747/1000000)⟩, ⟨346, true, (74441/500000)⟩, ⟨378, true, (24911/125000)⟩, ⟨126, true, (150649/1000000)⟩, ⟨279, true, (161489/1000000)⟩, ⟨129, true, (115983/1000000)⟩, ⟨489, true, (150421/1000000)⟩, ⟨468, true, (41847/250000)⟩, ⟨269, true, (87943/500000)⟩, ⟨29, true, (60009/500000)⟩, ⟨24, true, (56141/250000)⟩, ⟨18, true, (293869/1000000)⟩, ⟨148, true, (353453/1000000)⟩, ⟨146, true, (106021/250000)⟩, ⟨15, true, (358029/1000000)⟩, ⟨37, true, (359431/1000000)⟩, ⟨13, true, (22543/62500)⟩, ⟨289, true, (358149/500000)⟩, ⟨27, true, (66589/500000)⟩, ⟨127, true, (194753/1000000)⟩, ⟨17, true, (172029/1000000)⟩, ⟨579, true, (128953/1000000)⟩, ⟨689, true, (182779/500000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨247, true, (241461/1000000)⟩, ⟨248, true, (14127/40000)⟩, ⟨578, true, (160297/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24, 26, 27, 32, 33, 35, 39, 45, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 66, [88, 10, 14, 73, 86, 16, 40], ⟨46, true, (12219/62500)⟩⟩, ⟨.polynomial 31, [87, 25, 21, 82, 13, 30, 49], ⟨257, true, (70581/500000)⟩⟩, ⟨.polynomial 67, [30, 26, 11, 0, 22, 35, 45], ⟨578, true, (32093/200000)⟩⟩, ⟨.polynomial 68, [22, 28, 34, 81, 82, 70, 56], ⟨168, true, (19389/100000)⟩⟩, ⟨.polynomial 32, [89, 62, 21, 70, 23, 28, 41], ⟨79, true, (4729/31250)⟩⟩, ⟨.polynomial 77, [80, 61, 69, 12, 33, 29, 46], ⟨479, true, (95291/1000000)⟩⟩, ⟨.polynomial 35, [9, 29, 68], ⟨14, true, (12493/31250)⟩⟩, ⟨.polynomial 39, [84, 13, 75], ⟨123, true, (336649/1000000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (336649/1000000)⟩, ⟨14, true, (12493/31250)⟩, ⟨479, true, (95291/1000000)⟩, ⟨79, true, (4729/31250)⟩, ⟨168, true, (19389/100000)⟩, ⟨578, true, (32093/200000)⟩, ⟨257, true, (70581/500000)⟩, ⟨46, true, (12219/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [85, 19, 10], ⟨239, true, (78843/200000)⟩⟩, ⟨.polynomial 41, [82, 81, 19], ⟨248, true, (88347/250000)⟩⟩, ⟨.polynomial 69, [37, 17, 4], ⟨249, true, (498241/1000000)⟩⟩, ⟨.polynomial 70, [9, 18, 35], ⟨259, true, (107901/250000)⟩⟩, ⟨.polynomial 71, [18, 84, 8], ⟨128, true, (437539/1000000)⟩⟩, ⟨.polynomial 44, [13, 79, 37], ⟨359, true, (422239/1000000)⟩⟩, ⟨.polynomial 45, [19, 80, 70], ⟨389, true, (48161/125000)⟩⟩, ⟨.polynomial 50, [1, 50], ⟨589, true, (158281/1000000)⟩⟩]
def state44 : List Endpoint := [⟨589, true, (158281/1000000)⟩, ⟨389, true, (48161/125000)⟩, ⟨359, true, (422239/1000000)⟩, ⟨128, true, (437539/1000000)⟩, ⟨259, true, (107901/250000)⟩, ⟨249, true, (498241/1000000)⟩, ⟨248, true, (88347/250000)⟩, ⟨239, true, (78843/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [67, 10, 11, 19, 103, 89, 27], ⟨267, true, (26687/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 78, 40, 98, 30, 92, 91], ⟨247, true, (24147/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 79, 41, 99, 17, 44, 34], ⟨467, true, (7387/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 23, 92, 96, 107, 38, 12], ⟨16, true, (174821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 24, 93, 97, 41, 38, 23], ⟨67, true, (82813/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 89, 27, 98, 28, 87, 79], ⟨679, true, (10273/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 90, 28, 99, 42, 7, 79], ⟨689, true, (45699/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 85, 45, 5, 11, 86, 83], ⟨579, true, (5159/40000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (5159/40000)⟩, ⟨689, true, (45699/125000)⟩, ⟨679, true, (10273/100000)⟩, ⟨67, true, (82813/500000)⟩, ⟨16, true, (174821/1000000)⟩, ⟨467, true, (7387/40000)⟩, ⟨247, true, (24147/100000)⟩, ⟨267, true, (26687/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [68, 34, 96, 97, 13, 44], ⟨269, true, (87953/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [67, 86, 47, 23, 15, 89, 40], ⟨478, true, (6703/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [65, 3, 1, 98, 65], ⟨269, false, (6493/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 21, 93, 97, 95, 43, 57], ⟨167, true, (29321/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 4, 94, 28, 47, 45, 107], ⟨17, true, (172153/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [64, 85, 95, 34, 21, 16, 37], ⟨127, true, (97417/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 86, 96, 35, 21, 50], ⟨279, true, (161493/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [65, 90, 5, 93, 44, 119, 117], ⟨27, true, (66593/500000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (66593/500000)⟩, ⟨279, true, (161493/1000000)⟩, ⟨127, true, (97417/500000)⟩, ⟨17, true, (172153/1000000)⟩, ⟨167, true, (29321/200000)⟩, ⟨269, false, (6493/15625)⟩, ⟨478, true, (6703/40000)⟩, ⟨269, true, (87953/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨27, true, (66593/500000)⟩, ⟨279, true, (161493/1000000)⟩, ⟨127, true, (97417/500000)⟩, ⟨17, true, (172153/1000000)⟩, ⟨167, true, (29321/200000)⟩, ⟨269, false, (6493/15625)⟩, ⟨478, true, (6703/40000)⟩, ⟨269, true, (87953/500000)⟩, ⟨579, true, (5159/40000)⟩, ⟨689, true, (45699/125000)⟩, ⟨679, true, (10273/100000)⟩, ⟨67, true, (82813/500000)⟩, ⟨16, true, (174821/1000000)⟩, ⟨467, true, (7387/40000)⟩, ⟨247, true, (24147/100000)⟩, ⟨267, true, (26687/250000)⟩, ⟨589, true, (158281/1000000)⟩, ⟨389, true, (48161/125000)⟩, ⟨248, true, (88347/250000)⟩, ⟨479, true, (95291/1000000)⟩, ⟨578, true, (32093/200000)⟩, ⟨137, true, (169333/1000000)⟩, ⟨369, true, (125329/1000000)⟩, ⟨129, true, (115983/1000000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨59, false, (322703225999/500000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 26, 29, 33, 34, 40, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [15, 10], ⟨289, true, (89541/125000)⟩⟩, ⟨.polynomial 55, [80, 13, 64], ⟨13, true, (360821/1000000)⟩⟩, ⟨.polynomial 56, [81, 13, 29], ⟨37, true, (359499/1000000)⟩⟩, ⟨.polynomial 57, [79, 6, 59], ⟨15, true, (358153/1000000)⟩⟩, ⟨.polynomial 73, [76, 11, 26], ⟨239, true, (78847/200000)⟩⟩, ⟨.polynomial 59, [19, 6, 24], ⟨249, true, (249127/500000)⟩⟩, ⟨.polynomial 60, [63, 19, 10], ⟨146, true, (10607/25000)⟩⟩, ⟨.polynomial 61, [64, 13, 61], ⟨148, true, (14143/40000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (14143/40000)⟩, ⟨146, true, (10607/25000)⟩, ⟨249, true, (249127/500000)⟩, ⟨239, true, (78847/200000)⟩, ⟨15, true, (358153/1000000)⟩, ⟨37, true, (359499/1000000)⟩, ⟨13, true, (360821/1000000)⟩, ⟨289, true, (89541/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 74, [21, 27, 18], ⟨469, true, (47837/125000)⟩⟩, ⟨.polynomial 2, [7, 84, 87, 5, 58], ⟨18, true, (11759/40000)⟩⟩, ⟨.polynomial 3, [93, 28, 91, 79, 45], ⟨24, true, (56147/250000)⟩⟩, ⟨.polynomial 4, [94, 10, 92, 34, 46], ⟨29, true, (30007/250000)⟩⟩, ⟨.polynomial 5, [80, 11, 6, 79, 51], ⟨269, true, (21989/125000)⟩⟩, ⟨.polynomial 75, [81, 22, 80, 4, 18], ⟨468, true, (33493/200000)⟩⟩, ⟨.polynomial 62, [32, 30, 13, 73, 50], ⟨489, true, (75243/500000)⟩⟩, ⟨.polynomial 11, [3, 67, 89, 14, 58], ⟨129, true, (115989/1000000)⟩⟩]
def state48 : List Endpoint := [⟨129, true, (115989/1000000)⟩, ⟨489, true, (75243/500000)⟩, ⟨468, true, (33493/200000)⟩, ⟨269, true, (21989/125000)⟩, ⟨29, true, (30007/250000)⟩, ⟨24, true, (56147/250000)⟩, ⟨18, true, (11759/40000)⟩, ⟨469, true, (47837/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [11, 67, 15, 77, 46], ⟨279, true, (161501/1000000)⟩⟩, ⟨.polynomial 14, [86, 96, 10, 101, 85, 15, 67], ⟨126, true, (75343/500000)⟩⟩, ⟨.polynomial 17, [69, 98, 35, 94, 79, 93, 62], ⟨378, true, (199289/1000000)⟩⟩, ⟨.polynomial 64, [85, 86, 12, 90, 82, 37, 54], ⟨346, true, (2327/15625)⟩⟩, ⟨.polynomial 24, [97, 41, 48, 18, 96, 86, 52], ⟨47, true, (33697/250000)⟩⟩, ⟨.polynomial 27, [73, 93, 20, 84, 5, 83, 56], ⟨369, true, (125333/1000000)⟩⟩, ⟨.polynomial 78, [12, 83, 74, 19, 96, 3, 65], ⟨137, true, (84683/500000)⟩⟩, ⟨.polynomial 29, [103, 80, 99, 89, 20, 83, 70], ⟨357, true, (200297/1000000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (200297/1000000)⟩, ⟨137, true, (84683/500000)⟩, ⟨369, true, (125333/1000000)⟩, ⟨47, true, (33697/250000)⟩, ⟨346, true, (2327/15625)⟩, ⟨378, true, (199289/1000000)⟩, ⟨126, true, (75343/500000)⟩, ⟨279, true, (161501/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [107, 10, 14, 92, 105, 17, 59], ⟨46, true, (195591/1000000)⟩⟩, ⟨.polynomial 31, [106, 33, 24, 101, 13, 45, 68], ⟨257, true, (70599/500000)⟩⟩, ⟨.polynomial 67, [44, 34, 11, 0, 25, 54, 64], ⟨578, true, (6421/40000)⟩⟩, ⟨.polynomial 68, [25, 36, 53, 100, 101, 89, 75], ⟨168, true, (38793/200000)⟩⟩, ⟨.polynomial 32, [108, 81, 24, 89, 26, 36, 60], ⟨79, true, (15137/100000)⟩⟩, ⟨.polynomial 77, [99, 80, 88, 12, 47, 37, 65], ⟨479, true, (19067/200000)⟩⟩, ⟨.polynomial 35, [9, 33, 87], ⟨14, true, (399941/1000000)⟩⟩, ⟨.polynomial 39, [103, 13, 94], ⟨123, true, (168343/500000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (168343/500000)⟩, ⟨14, true, (399941/1000000)⟩, ⟨479, true, (19067/200000)⟩, ⟨79, true, (15137/100000)⟩, ⟨168, true, (38793/200000)⟩, ⟨578, true, (6421/40000)⟩, ⟨257, true, (70599/500000)⟩, ⟨46, true, (195591/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [104, 19, 10], ⟨239, true, (78849/200000)⟩⟩, ⟨.polynomial 41, [101, 100, 19], ⟨248, true, (70693/200000)⟩⟩, ⟨.polynomial 69, [48, 17, 4], ⟨249, true, (249153/500000)⟩⟩, ⟨.polynomial 70, [9, 18, 43], ⟨259, true, (215837/500000)⟩⟩, ⟨.polynomial 71, [18, 103, 8], ⟨128, true, (437651/1000000)⟩⟩, ⟨.polynomial 44, [13, 98, 45], ⟨359, true, (6598/15625)⟩⟩, ⟨.polynomial 45, [19, 99, 89], ⟨389, true, (385289/1000000)⟩⟩, ⟨.polynomial 50, [1, 69], ⟨589, true, (79147/500000)⟩⟩]
def state51 : List Endpoint := [⟨589, true, (79147/500000)⟩, ⟨389, true, (385289/1000000)⟩, ⟨359, true, (6598/15625)⟩, ⟨128, true, (437651/1000000)⟩, ⟨259, true, (215837/500000)⟩, ⟨249, true, (249153/500000)⟩, ⟨248, true, (70693/200000)⟩, ⟨239, true, (78849/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [86, 10, 11, 19, 122, 108, 27], ⟨267, true, (106757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [86, 97, 44, 117, 30, 111, 110], ⟨247, true, (120737/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [87, 98, 45, 118, 17, 66, 35], ⟨467, true, (46179/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [85, 23, 111, 115, 126, 41, 12], ⟨16, true, (174863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [86, 24, 112, 116, 44, 41, 23], ⟨67, true, (10353/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 108, 27, 117, 28, 106, 98], ⟨679, true, (25683/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 109, 28, 118, 45, 7, 98], ⟨689, true, (182801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [87, 104, 49, 5, 11, 105, 102], ⟨579, true, (64491/500000)⟩⟩]
def state52 : List Endpoint := [⟨579, true, (64491/500000)⟩, ⟨689, true, (182801/500000)⟩, ⟨679, true, (25683/250000)⟩, ⟨67, true, (10353/62500)⟩, ⟨16, true, (174863/1000000)⟩, ⟨467, true, (46179/250000)⟩, ⟨247, true, (120737/500000)⟩, ⟨267, true, (106757/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨579, true, (64491/500000)⟩, ⟨689, true, (182801/500000)⟩, ⟨679, true, (25683/250000)⟩, ⟨67, true, (10353/62500)⟩, ⟨16, true, (174863/1000000)⟩, ⟨467, true, (46179/250000)⟩, ⟨247, true, (120737/500000)⟩, ⟨267, true, (106757/1000000)⟩, ⟨589, true, (79147/500000)⟩, ⟨389, true, (385289/1000000)⟩, ⟨128, true, (437651/1000000)⟩, ⟨249, true, (249153/500000)⟩, ⟨248, true, (70693/200000)⟩, ⟨239, true, (78849/200000)⟩, ⟨123, true, (168343/500000)⟩, ⟨479, true, (19067/200000)⟩, ⟨578, true, (6421/40000)⟩, ⟨257, true, (70599/500000)⟩, ⟨357, true, (200297/1000000)⟩, ⟨137, true, (84683/500000)⟩, ⟨369, true, (125333/1000000)⟩, ⟨378, true, (199289/1000000)⟩, ⟨129, true, (115989/1000000)⟩, ⟨468, true, (33493/200000)⟩, ⟨24, true, (56147/250000)⟩, ⟨148, true, (14143/40000)⟩, ⟨146, true, (10607/25000)⟩, ⟨15, true, (358153/1000000)⟩, ⟨13, true, (360821/1000000)⟩, ⟨289, true, (89541/125000)⟩, ⟨127, true, (97417/500000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨148, false, (734908991999/1000000000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨125, false, (1022159247/1250000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 21, 22, 24, 25, 26, 29, 32, 34, 37, 40, 41, 44, 46, 47, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [46, 23, 73, 74, 11, 29], ⟨269, true, (2199/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [45, 63, 31, 18, 13, 66, 26], ⟨478, true, (2619/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [43, 3, 1, 75, 43], ⟨269, false, (207771/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 18, 70, 74, 72, 29, 35], ⟨167, true, (146627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 4, 71, 22, 32, 31, 84], ⟨17, true, (86097/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [42, 62, 72, 26, 19, 15, 27], ⟨127, true, (9743/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [43, 63, 73, 27, 19, 35], ⟨279, true, (80751/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [43, 67, 5, 70, 31, 96, 94], ⟨27, true, (133189/1000000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (133189/1000000)⟩, ⟨279, true, (80751/500000)⟩, ⟨127, true, (9743/50000)⟩, ⟨17, true, (86097/500000)⟩, ⟨167, true, (146627/1000000)⟩, ⟨269, false, (207771/500000)⟩, ⟨478, true, (2619/15625)⟩, ⟨269, true, (2199/12500)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [15, 10], ⟨289, true, (716339/1000000)⟩⟩, ⟨.polynomial 55, [94, 13, 78], ⟨13, true, (360863/1000000)⟩⟩, ⟨.polynomial 56, [95, 13, 44], ⟨37, true, (359521/1000000)⟩⟩, ⟨.polynomial 57, [93, 6, 73], ⟨15, true, (179097/500000)⟩⟩, ⟨.polynomial 73, [90, 11, 32], ⟨239, true, (394253/1000000)⟩⟩, ⟨.polynomial 59, [19, 6, 28], ⟨249, true, (498311/1000000)⟩⟩, ⟨.polynomial 60, [77, 19, 10], ⟨146, true, (424343/1000000)⟩⟩, ⟨.polynomial 74, [20, 30, 17], ⟨469, true, (382783/1000000)⟩⟩]
def state54 : List Endpoint := [⟨469, true, (382783/1000000)⟩, ⟨146, true, (424343/1000000)⟩, ⟨249, true, (498311/1000000)⟩, ⟨239, true, (394253/1000000)⟩, ⟨15, true, (179097/500000)⟩, ⟨37, true, (359521/1000000)⟩, ⟨13, true, (360863/1000000)⟩, ⟨289, true, (716339/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 2, [6, 97, 100, 4, 71], ⟨18, true, (294009/1000000)⟩⟩, ⟨.polynomial 3, [106, 29, 104, 92, 59], ⟨24, true, (224597/1000000)⟩⟩, ⟨.polynomial 4, [107, 9, 105, 40, 60], ⟨29, true, (3751/31250)⟩⟩, ⟨.polynomial 5, [93, 10, 5, 92, 65], ⟨269, true, (87961/500000)⟩⟩, ⟨.polynomial 75, [94, 21, 93, 4, 17], ⟨468, true, (167491/1000000)⟩⟩, ⟨.polynomial 62, [33, 29, 12, 86, 64], ⟨489, true, (37627/250000)⟩⟩, ⟨.polynomial 11, [3, 80, 102, 13, 72], ⟨129, true, (14499/125000)⟩⟩, ⟨.polynomial 13, [10, 80, 14, 90, 60], ⟨279, true, (32301/200000)⟩⟩]
def state55 : List Endpoint := [⟨279, true, (32301/200000)⟩, ⟨129, true, (14499/125000)⟩, ⟨489, true, (37627/250000)⟩, ⟨468, true, (167491/1000000)⟩, ⟨269, true, (87961/500000)⟩, ⟨29, true, (3751/31250)⟩, ⟨24, true, (224597/1000000)⟩, ⟨18, true, (294009/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨279, true, (32301/200000)⟩, ⟨129, true, (14499/125000)⟩, ⟨489, true, (37627/250000)⟩, ⟨468, true, (167491/1000000)⟩, ⟨269, true, (87961/500000)⟩, ⟨29, true, (3751/31250)⟩, ⟨24, true, (224597/1000000)⟩, ⟨18, true, (294009/1000000)⟩, ⟨146, true, (424343/1000000)⟩, ⟨15, true, (179097/500000)⟩, ⟨37, true, (359521/1000000)⟩, ⟨13, true, (360863/1000000)⟩, ⟨289, true, (716339/1000000)⟩, ⟨27, true, (133189/1000000)⟩, ⟨127, true, (9743/50000)⟩, ⟨17, true, (86097/500000)⟩, ⟨579, true, (64491/500000)⟩, ⟨689, true, (182801/500000)⟩, ⟨247, true, (120737/500000)⟩, ⟨389, true, (385289/1000000)⟩, ⟨248, true, (70693/200000)⟩, ⟨578, true, (6421/40000)⟩, ⟨137, true, (84683/500000)⟩, ⟨378, true, (199289/1000000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨169, true, (73783/500000)⟩, ⟨139, true, (182533/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨349, false, (818056592521/1000000000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨249, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨39, false, (203048351077/250000000000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239374247343/1000000000000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 24, 25, 30, 33, 36, 40, 43, 45, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 14, [65, 75, 8, 80, 64, 11, 47], ⟨126, true, (75349/500000)⟩⟩, ⟨.polynomial 64, [63, 64, 9, 68, 60, 21, 35], ⟨346, true, (148943/1000000)⟩⟩, ⟨.polynomial 24, [75, 24, 30, 13, 74, 64, 33], ⟨47, true, (337/2500)⟩⟩, ⟨.polynomial 27, [52, 71, 15, 62, 4, 61, 37], ⟨369, true, (25067/200000)⟩⟩, ⟨.polynomial 78, [11, 61, 53, 14, 74, 27, 45], ⟨137, true, (169377/1000000)⟩⟩, ⟨.polynomial 29, [81, 58, 77, 67, 15, 61, 49], ⟨357, true, (200301/1000000)⟩⟩, ⟨.polynomial 66, [85, 9, 13, 70, 83, 14, 40], ⟨46, true, (195619/1000000)⟩⟩, ⟨.polynomial 31, [84, 23, 19, 79, 12, 28, 48], ⟨257, true, (14121/100000)⟩⟩]
def state56 : List Endpoint := [⟨257, true, (14121/100000)⟩, ⟨46, true, (195619/1000000)⟩, ⟨357, true, (200301/1000000)⟩, ⟨137, true, (169377/1000000)⟩, ⟨369, true, (25067/200000)⟩, ⟨47, true, (337/2500)⟩, ⟨346, true, (148943/1000000)⟩, ⟨126, true, (75349/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 67, [28, 24, 10, 0, 20, 36, 44], ⟨578, true, (80273/500000)⟩⟩, ⟨.polynomial 68, [20, 26, 35, 78, 79, 67, 54], ⟨168, true, (193989/1000000)⟩⟩, ⟨.polynomial 32, [86, 60, 19, 67, 21, 26, 41], ⟨79, true, (151383/1000000)⟩⟩, ⟨.polynomial 77, [77, 59, 66, 11, 31, 27, 46], ⟨479, true, (95351/1000000)⟩⟩, ⟨.polynomial 35, [9, 27, 65], ⟨14, true, (199997/500000)⟩⟩, ⟨.polynomial 39, [81, 12, 72], ⟨123, true, (168349/500000)⟩⟩, ⟨.polynomial 41, [78, 77, 17], ⟨248, true, (353491/1000000)⟩⟩, ⟨.polynomial 69, [33, 15, 3], ⟨249, true, (49833/100000)⟩⟩]
def state57 : List Endpoint := [⟨249, true, (49833/100000)⟩, ⟨248, true, (353491/1000000)⟩, ⟨123, true, (168349/500000)⟩, ⟨14, true, (199997/500000)⟩, ⟨479, true, (95351/1000000)⟩, ⟨79, true, (151383/1000000)⟩, ⟨168, true, (193989/1000000)⟩, ⟨578, true, (80273/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 70, [8, 16, 32], ⟨259, true, (431697/1000000)⟩⟩, ⟨.polynomial 71, [16, 80, 7], ⟨128, true, (437687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [61, 6, 7, 15, 96, 82, 22], ⟨267, true, (2669/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 71, 34, 91, 25, 85, 84], ⟨247, true, (9659/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 72, 35, 92, 13, 44, 28], ⟨467, true, (184729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 19, 85, 89, 100, 32, 8], ⟨16, true, (174877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 20, 86, 90, 35, 32, 19], ⟨67, true, (33131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 82, 22, 91, 23, 80, 73], ⟨679, true, (102733/1000000)⟩⟩]
def state58 : List Endpoint := [⟨679, true, (102733/1000000)⟩, ⟨67, true, (33131/200000)⟩, ⟨16, true, (174877/1000000)⟩, ⟨467, true, (184729/1000000)⟩, ⟨247, true, (9659/40000)⟩, ⟨267, true, (2669/25000)⟩, ⟨128, true, (437687/1000000)⟩, ⟨259, true, (431697/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 83, 23, 92, 36, 43, 73], ⟨689, true, (182803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 78, 39, 5, 8, 79, 76], ⟨579, true, (25797/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [63, 29, 89, 90, 10, 38], ⟨269, true, (7037/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [60, 2, 0, 90, 60], ⟨269, false, (207769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 16, 85, 89, 87, 36, 53], ⟨167, true, (29327/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 3, 86, 23, 40, 38, 99], ⟨17, true, (172207/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [59, 78, 87, 53, 16, 12, 31], ⟨127, true, (194869/1000000)⟩⟩, ⟨.polynomial 54, [12, 7], ⟨289, true, (716343/1000000)⟩⟩]
def state59 : List Endpoint := [⟨289, true, (716343/1000000)⟩, ⟨127, true, (194869/1000000)⟩, ⟨17, true, (172207/1000000)⟩, ⟨167, true, (29327/200000)⟩, ⟨269, false, (207769/500000)⟩, ⟨269, true, (7037/40000)⟩, ⟨579, true, (25797/200000)⟩, ⟨689, true, (182803/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨289, true, (716343/1000000)⟩, ⟨127, true, (194869/1000000)⟩, ⟨17, true, (172207/1000000)⟩, ⟨167, true, (29327/200000)⟩, ⟨269, false, (207769/500000)⟩, ⟨269, true, (7037/40000)⟩, ⟨579, true, (25797/200000)⟩, ⟨689, true, (182803/500000)⟩, ⟨679, true, (102733/1000000)⟩, ⟨67, true, (33131/200000)⟩, ⟨16, true, (174877/1000000)⟩, ⟨467, true, (184729/1000000)⟩, ⟨247, true, (9659/40000)⟩, ⟨248, true, (353491/1000000)⟩, ⟨479, true, (95351/1000000)⟩, ⟨578, true, (80273/500000)⟩, ⟨137, true, (169377/1000000)⟩, ⟨369, true, (25067/200000)⟩, ⟨279, true, (32301/200000)⟩, ⟨129, true, (14499/125000)⟩, ⟨389, true, (385289/1000000)⟩, ⟨378, true, (199289/1000000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨367, true, (100873/1000000)⟩, ⟨457, true, (102601/1000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨128, false, (25769284963/31250000000)⟩, ⟨258, false, (814380558649/1000000000000)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨89, false, (26970655967/31250000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨14, false, (369469/500000)⟩, ⟨35, false, (873427/1000000)⟩, ⟨34, false, (821524349047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125608694309/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21714247013/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (21840063639/40000000000)⟩, ⟨245, true, (91622777229/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (434679138583/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (178475650953/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 20, 23, 27, 28, 32, 33, 51, 55, 56, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 55, [67, 10, 52], ⟨13, true, (360877/1000000)⟩⟩, ⟨.polynomial 56, [68, 10, 24], ⟨37, true, (44941/125000)⟩⟩, ⟨.polynomial 57, [66, 4, 47], ⟨15, true, (358207/1000000)⟩⟩, ⟨.polynomial 73, [63, 8, 20], ⟨239, true, (19713/50000)⟩⟩, ⟨.polynomial 59, [16, 22, 18], ⟨249, true, (498331/1000000)⟩⟩, ⟨.polynomial 60, [51, 16, 8], ⟨146, true, (106091/250000)⟩⟩, ⟨.polynomial 74, [17, 20, 14], ⟨469, true, (382813/1000000)⟩⟩, ⟨.polynomial 2, [6, 70, 73, 4, 46], ⟨18, true, (14701/50000)⟩⟩]
def state60 : List Endpoint := [⟨18, true, (14701/50000)⟩, ⟨469, true, (382813/1000000)⟩, ⟨146, true, (106091/250000)⟩, ⟨249, true, (498331/1000000)⟩, ⟨239, true, (19713/50000)⟩, ⟨15, true, (358207/1000000)⟩, ⟨37, true, (44941/125000)⟩, ⟨13, true, (360877/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 4, [79, 8, 77, 27, 37], ⟨29, true, (120033/1000000)⟩⟩, ⟨.polynomial 5, [65, 9, 4, 64, 40], ⟨269, true, (87963/500000)⟩⟩, ⟨.polynomial 75, [66, 17, 65, 3, 14], ⟨468, true, (67/400)⟩⟩, ⟨.polynomial 11, [2, 53, 73, 11, 46], ⟨129, true, (115993/1000000)⟩⟩, ⟨.polynomial 13, [8, 53, 12, 62, 37], ⟨279, true, (80753/500000)⟩⟩, ⟨.polynomial 14, [70, 80, 7, 85, 69, 12, 53], ⟨126, true, (75351/500000)⟩⟩, ⟨.polynomial 64, [68, 69, 8, 73, 66, 27, 43], ⟨346, true, (148949/1000000)⟩⟩, ⟨.polynomial 24, [80, 31, 39, 14, 79, 69, 42], ⟨47, true, (33701/250000)⟩⟩]
def state61 : List Endpoint := [⟨47, true, (33701/250000)⟩, ⟨346, true, (148949/1000000)⟩, ⟨126, true, (75351/500000)⟩, ⟨279, true, (80753/500000)⟩, ⟨129, true, (115993/1000000)⟩, ⟨468, true, (67/400)⟩, ⟨269, true, (87963/500000)⟩, ⟨29, true, (120033/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 27, [58, 76, 16, 68, 4, 67, 45], ⟨369, true, (15667/125000)⟩⟩, ⟨.polynomial 29, [85, 63, 81, 71, 15, 66, 55], ⟨357, true, (100151/500000)⟩⟩, ⟨.polynomial 66, [89, 7, 10, 74, 87, 12, 47], ⟨46, true, (48907/250000)⟩⟩, ⟨.polynomial 31, [88, 25, 19, 83, 10, 34, 54], ⟨257, true, (28243/200000)⟩⟩, ⟨.polynomial 32, [88, 63, 17, 70, 19, 26, 47], ⟨79, true, (37847/250000)⟩⟩, ⟨.polynomial 77, [79, 62, 69, 8, 34, 27, 51], ⟨479, true, (95357/1000000)⟩⟩, ⟨.polynomial 35, [6, 24, 68], ⟨14, true, (400011/1000000)⟩⟩, ⟨.polynomial 40, [83, 13, 6], ⟨239, true, (197131/500000)⟩⟩]
def state62 : List Endpoint := [⟨239, true, (197131/500000)⟩, ⟨14, true, (400011/1000000)⟩, ⟨479, true, (95357/1000000)⟩, ⟨79, true, (37847/250000)⟩, ⟨257, true, (28243/200000)⟩, ⟨46, true, (48907/250000)⟩, ⟨357, true, (100151/500000)⟩, ⟨369, true, (15667/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨239, true, (197131/500000)⟩, ⟨14, true, (400011/1000000)⟩, ⟨479, true, (95357/1000000)⟩, ⟨79, true, (37847/250000)⟩, ⟨257, true, (28243/200000)⟩, ⟨46, true, (48907/250000)⟩, ⟨357, true, (100151/500000)⟩, ⟨47, true, (33701/250000)⟩, ⟨346, true, (148949/1000000)⟩, ⟨126, true, (75351/500000)⟩, ⟨279, true, (80753/500000)⟩, ⟨468, true, (67/400)⟩, ⟨269, true, (87963/500000)⟩, ⟨146, true, (106091/250000)⟩, ⟨15, true, (358207/1000000)⟩, ⟨13, true, (360877/1000000)⟩, ⟨289, true, (716343/1000000)⟩, ⟨127, true, (194869/1000000)⟩, ⟨17, true, (172207/1000000)⟩, ⟨579, true, (25797/200000)⟩, ⟨679, true, (102733/1000000)⟩, ⟨247, true, (9659/40000)⟩, ⟨389, true, (385289/1000000)⟩, ⟨378, true, (199289/1000000)⟩, ⟨456, true, (134019/1000000)⟩, ⟨389, false, (639515245853/1000000000000)⟩, ⟨359, false, (747571/1000000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨289, false, (27317/31250)⟩, ⟨248, false, (5016521197/7812500000)⟩, ⟨124, false, (27353953591/31250000000)⟩, ⟨123, false, (1636432919/2500000000)⟩, ⟨234, false, (652948695817/1000000000000)⟩, ⟨15, false, (322704200263/500000000000)⟩, ⟨49, false, (5077049587/6250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 18, 21, 23, 24, 25, 26, 30, 32, 36, 44, 45, 46, 49, 50, 51, 52, 55, 56, 57, 58, 60, 61, 65, 66, 67, 68, 69, 70, 71, 74, 76, 77, 79, 80, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 69, [21, 10, 2], ⟨249, true, (249169/500000)⟩⟩, ⟨.polynomial 70, [5, 11, 20], ⟨259, true, (215853/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [36, 4, 5, 9, 57, 48, 14], ⟨267, true, (106761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 42, 21, 53, 8, 27, 16], ⟨467, true, (184733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 12, 50, 51, 60, 19, 5], ⟨16, true, (174881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [36, 48, 14, 52, 21, 27, 41], ⟨689, true, (365607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 46, 23, 27, 4, 47, 44], ⟨579, true, (64493/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [36, 18, 52, 53, 6, 23], ⟨269, true, (175927/1000000)⟩⟩]
def state63 : List Endpoint := [⟨269, true, (175927/1000000)⟩, ⟨579, true, (64493/500000)⟩, ⟨689, true, (365607/1000000)⟩, ⟨16, true, (174881/1000000)⟩, ⟨467, true, (184733/1000000)⟩, ⟨267, true, (106761/1000000)⟩, ⟨259, true, (215853/500000)⟩, ⟨249, true, (249169/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [36, 2, 0, 53, 36], ⟨269, false, (415537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 2, 51, 15, 24, 23, 58], ⟨17, true, (43053/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [35, 45, 52, 33, 10, 26], ⟨279, true, (161507/1000000)⟩⟩, ⟨.polynomial 54, [8, 31], ⟨289, true, (89543/125000)⟩⟩, ⟨.polynomial 55, [64, 7, 55], ⟨13, true, (360881/1000000)⟩⟩, ⟨.polynomial 57, [63, 3, 52], ⟨15, true, (89553/250000)⟩⟩, ⟨.polynomial 74, [10, 16, 34], ⟨469, true, (382823/1000000)⟩⟩, ⟨.polynomial 75, [61, 9, 60, 0, 6], ⟨468, true, (167503/1000000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (167503/1000000)⟩, ⟨469, true, (382823/1000000)⟩, ⟨15, true, (89553/250000)⟩, ⟨13, true, (360881/1000000)⟩, ⟨289, true, (89543/125000)⟩, ⟨279, true, (161507/1000000)⟩, ⟨17, true, (43053/250000)⟩, ⟨269, false, (415537/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨468, true, (167503/1000000)⟩, ⟨15, true, (89553/250000)⟩, ⟨13, true, (360881/1000000)⟩, ⟨289, true, (89543/125000)⟩, ⟨279, true, (161507/1000000)⟩, ⟨579, true, (64493/500000)⟩, ⟨135, false, (873427/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (140768234241/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 2, 3, 4, 5, 9, 43, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 32, [20, 7, 1, 10, 2, 5, 6], ⟨79, true, (151389/1000000)⟩⟩, ⟨.polynomial 37, [19, 0, 6], ⟨59, true, (2987/8000)⟩⟩, ⟨.polynomial 41, [16, 15, 2], ⟨248, true, (353503/1000000)⟩⟩]
def state65 : List Endpoint := [⟨248, true, (353503/1000000)⟩, ⟨59, true, (2987/8000)⟩, ⟨79, true, (151389/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-360881/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-2987/8000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-353503/1000000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-89543/125000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-161507/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (360881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((360881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (2987/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((2987/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (353503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((353503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (89543/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((89543/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (161507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((161507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((70153/500000),(231079/500000)), ((126503/1000000),(211079/500000)), ((284921/500000),(109133/125000)), ((272601/500000),(109133/125000)), ((112143/200000),(109133/125000)), ((138403/250000),(875429/1000000)), ((357633/1000000),(3213/5000)), ((124571/1000000),(186603/500000)), ((28801/100000),(271673/500000)), ((265193/500000),(156357/200000)), ((842847/1000000),1), ((17563/125000),(468457/1000000)), ((126503/1000000),(423099/1000000)), ((820087/1000000),1)]

def box0 : Box := [((137053/1000000),(231211/500000)), ((62961/500000),(425681/1000000)), ((568979/1000000),(873427/1000000)), ((108753/200000),(873427/1000000)), ((55853/100000),(873427/1000000)), ((550231/1000000),(2189/2500)), ((35677/100000),(160783/250000)), ((311/2500),(187481/500000)), ((28591/100000),(136339/250000)), ((262831/500000),(97757/125000)), ((841237/1000000),1), ((17417/125000),(470511/1000000)), ((62961/500000),(425361/1000000)), ((409191/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(137053/1000000)⟩, ⟨1,1,true,(62961/500000)⟩, ⟨2,11,true,(17417/125000)⟩, ⟨3,0,false,(231211/500000)⟩, ⟨3,5,true,(550231/1000000)⟩, ⟨4,4,true,(55853/100000)⟩, ⟨5,12,true,(62961/500000)⟩, ⟨6,3,true,(108753/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((137053/1000000),(231211/500000)), ((62961/500000),(105743/250000)), ((568979/1000000),(873313/1000000)), ((108753/200000),(873427/1000000)), ((55853/100000),(873427/1000000)), ((550231/1000000),(875587/1000000)), ((35677/100000),(64299/100000)), ((7777/62500),(187481/500000)), ((28591/100000),(136339/250000)), ((262831/500000),(97757/125000)), ((421133/500000),1), ((17417/125000),(234499/500000)), ((62961/500000),(425361/1000000)), ((409771/500000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(234499/500000)⟩, ⟨7,1,false,(105743/250000)⟩, ⟨7,10,true,(421133/500000)⟩, ⟨7,13,true,(409771/500000)⟩, ⟨8,2,false,(873313/1000000)⟩, ⟨9,5,false,(875587/1000000)⟩, ⟨10,7,true,(7777/62500)⟩, ⟨11,6,false,(64299/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((137053/1000000),(231211/500000)), ((62961/500000),(105743/250000)), ((568979/1000000),(873313/1000000)), ((108753/200000),(873427/1000000)), ((55853/100000),(873313/1000000)), ((550231/1000000),(875587/1000000)), ((356923/1000000),(64299/100000)), ((7777/62500),(373651/1000000)), ((287429/1000000),(34061/62500)), ((52751/100000),(781967/1000000)), ((421133/500000),1), ((17417/125000),(234499/500000)), ((62961/500000),(106223/250000)), ((409771/500000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(287429/1000000)⟩, ⟨13,9,false,(781967/1000000)⟩, ⟨14,8,false,(34061/62500)⟩, ⟨14,9,true,(52751/100000)⟩, ⟨15,7,false,(373651/1000000)⟩, ⟨16,6,true,(356923/1000000)⟩, ⟨17,12,false,(106223/250000)⟩, ⟨18,4,false,(873313/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((8733/62500),(7224/15625)), ((63193/500000),(105743/250000)), ((142283/250000),(873313/1000000)), ((108753/200000),(873313/1000000)), ((55853/100000),(873313/1000000)), ((1728/3125),(54723/62500)), ((356923/1000000),(64299/100000)), ((7777/62500),(373651/1000000)), ((287429/1000000),(34061/62500)), ((52751/100000),(781967/1000000)), ((421133/500000),1), ((70069/500000),(234499/500000)), ((62961/500000),(106223/250000)), ((409771/500000),1)]
def cutGroup3 : List Cut := [⟨19,5,false,(54723/62500)⟩, ⟨20,2,true,(142283/250000)⟩, ⟨21,3,false,(873313/1000000)⟩, ⟨0,0,true,(8733/62500)⟩, ⟨1,1,true,(63193/500000)⟩, ⟨2,11,true,(70069/500000)⟩, ⟨3,0,false,(7224/15625)⟩, ⟨3,5,true,(1728/3125)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8733/62500),(7224/15625)), ((63193/500000),(422379/1000000)), ((142283/250000),(174631/200000)), ((272391/500000),(873313/1000000)), ((559941/1000000),(873313/1000000)), ((1728/3125),(54723/62500)), ((356923/1000000),(64299/100000)), ((7777/62500),(373651/1000000)), ((287429/1000000),(34061/62500)), ((52751/100000),(781967/1000000)), ((84273/100000),1), ((70069/500000),(468669/1000000)), ((63193/500000),(106223/250000)), ((819977/1000000),1)]
def cutGroup4 : List Cut := [⟨4,4,true,(559941/1000000)⟩, ⟨5,12,true,(63193/500000)⟩, ⟨6,3,true,(272391/500000)⟩, ⟨6,11,false,(468669/1000000)⟩, ⟨7,1,false,(422379/1000000)⟩, ⟨7,10,true,(84273/100000)⟩, ⟨7,13,true,(819977/1000000)⟩, ⟨8,2,false,(174631/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((8733/62500),(7224/15625)), ((63193/500000),(422379/1000000)), ((142283/250000),(174631/200000)), ((272391/500000),(873313/1000000)), ((559941/1000000),(873313/1000000)), ((1728/3125),(87549/100000)), ((356923/1000000),(25709/40000)), ((15567/125000),(373407/1000000)), ((287893/1000000),(108753/200000)), ((132453/250000),(97733/125000)), ((84273/100000),1), ((70069/500000),(468669/1000000)), ((63193/500000),(106223/250000)), ((819977/1000000),1)]
def cutGroup5 : List Cut := [⟨9,5,false,(87549/100000)⟩, ⟨10,7,true,(15567/125000)⟩, ⟨11,6,false,(25709/40000)⟩, ⟨12,8,true,(287893/1000000)⟩, ⟨13,9,false,(97733/125000)⟩, ⟨14,8,false,(108753/200000)⟩, ⟨14,9,true,(132453/250000)⟩, ⟨15,7,false,(373407/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8733/62500),(7224/15625)), ((31601/250000),(422379/1000000)), ((8901/15625),(174631/200000)), ((272391/500000),(174631/200000)), ((559941/1000000),(174631/200000)), ((1728/3125),(109433/125000)), ((71491/200000),(25709/40000)), ((15567/125000),(373407/1000000)), ((287893/1000000),(108753/200000)), ((132453/250000),(97733/125000)), ((84273/100000),1), ((70069/500000),(468669/1000000)), ((31601/250000),(211791/500000)), ((819977/1000000),1)]
def cutGroup6 : List Cut := [⟨16,6,true,(71491/200000)⟩, ⟨17,12,false,(211791/500000)⟩, ⟨18,4,false,(174631/200000)⟩, ⟨19,5,false,(109433/125000)⟩, ⟨22,12,true,(31601/250000)⟩, ⟨23,1,true,(31601/250000)⟩, ⟨20,2,true,(8901/15625)⟩, ⟨21,3,false,(174631/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((70153/500000),(231079/500000)), ((126503/1000000),(422379/1000000)), ((8901/15625),(174631/200000)), ((272601/500000),(174631/200000)), ((112143/200000),(174631/200000)), ((138403/250000),(109433/125000)), ((71491/200000),(25709/40000)), ((15567/125000),(373407/1000000)), ((287893/1000000),(108753/200000)), ((132453/250000),(97733/125000)), ((84273/100000),1), ((17563/125000),(468669/1000000)), ((126503/1000000),(211791/500000)), ((819977/1000000),1)]
def cutGroup7 : List Cut := [⟨0,0,true,(70153/500000)⟩, ⟨1,1,true,(126503/1000000)⟩, ⟨2,11,true,(17563/125000)⟩, ⟨3,0,false,(231079/500000)⟩, ⟨3,5,true,(138403/250000)⟩, ⟨4,4,true,(112143/200000)⟩, ⟨5,12,true,(126503/1000000)⟩, ⟨6,3,true,(272601/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((70153/500000),(231079/500000)), ((126503/1000000),(211079/500000)), ((8901/15625),(109133/125000)), ((272601/500000),(174631/200000)), ((112143/200000),(174631/200000)), ((138403/250000),(218861/250000)), ((71491/200000),(3213/5000)), ((124571/1000000),(373407/1000000)), ((287893/1000000),(108753/200000)), ((132453/250000),(97733/125000)), ((842847/1000000),1), ((17563/125000),(468457/1000000)), ((126503/1000000),(211791/500000)), ((820087/1000000),1)]
def cutGroup8 : List Cut := [⟨6,11,false,(468457/1000000)⟩, ⟨7,1,false,(211079/500000)⟩, ⟨7,10,true,(842847/1000000)⟩, ⟨7,13,true,(820087/1000000)⟩, ⟨8,2,false,(109133/125000)⟩, ⟨9,5,false,(218861/250000)⟩, ⟨10,7,true,(124571/1000000)⟩, ⟨11,6,false,(3213/5000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((70153/500000),(231079/500000)), ((126503/1000000),(211079/500000)), ((8901/15625),(109133/125000)), ((272601/500000),(174631/200000)), ((112143/200000),(109133/125000)), ((138403/250000),(218861/250000)), ((357633/1000000),(3213/5000)), ((124571/1000000),(186603/500000)), ((28801/100000),(271673/500000)), ((265193/500000),(156357/200000)), ((842847/1000000),1), ((17563/125000),(468457/1000000)), ((126503/1000000),(423099/1000000)), ((820087/1000000),1)]
def cutGroup9 : List Cut := [⟨12,8,true,(28801/100000)⟩, ⟨13,9,false,(156357/200000)⟩, ⟨14,8,false,(271673/500000)⟩, ⟨14,9,true,(265193/500000)⟩, ⟨15,7,false,(186603/500000)⟩, ⟨16,6,true,(357633/1000000)⟩, ⟨17,12,false,(423099/1000000)⟩, ⟨18,4,false,(109133/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,5,false,(875429/1000000)⟩, ⟨20,2,true,(284921/500000)⟩, ⟨21,3,false,(109133/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-42996326389/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-139259916913/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-27041614331/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((75625397611/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-9935996289/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13308705437/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-83178094519/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-87500867/500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-49367140849/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((81127205961/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-96048687859/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-70797804747/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((30610224487/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[4]),(-1,[3])]
def factor3 : Polynomial := [(1,[2]),(-1,[4])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor14 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[0]), ((231079/500000),[])]
def factor16 : Polynomial := [(-1,[2]), ((109133/125000),[])]
def factor17 : Polynomial := [(-1,[1]), ((211079/500000),[])]
def factor18 : Polynomial := [(-1,[3]), ((109133/125000),[])]
def factor19 : Polynomial := [(-1,[4]), ((109133/125000),[])]
def factor20 : Polynomial := [(1,[1]), ((-126503/1000000),[])]
def factor21 : Polynomial := [(1,[7]), ((-124571/1000000),[])]
def factor22 : Polynomial := [(1,[0]), ((-70153/500000),[])]
def factor23 : Polynomial := [(-1,[8]), ((271673/500000),[])]
def factor24 : Polynomial := [(-1,[11]), ((468457/1000000),[])]
def factor25 : Polynomial := [(-1,[10]), (1,[])]
def factor26 : Polynomial := [(1,[2]), ((-284921/500000),[])]
def factor27 : Polynomial := [(-1,[9]), ((156357/200000),[])]
def factor28 : Polynomial := [(-1,[13]), (1,[])]
def factor29 : Polynomial := [(1,[6]), ((-357633/1000000),[])]
def factor30 : Polynomial := [(1,[8]), ((-28801/100000),[])]
def factor31 : Polynomial := [(1,[4]), ((-112143/200000),[])]
def factor32 : Polynomial := [(1,[9]), ((-265193/500000),[])]
def factor33 : Polynomial := [(-1,[5]), ((875429/1000000),[])]
def factor34 : Polynomial := [(1,[12]), ((-126503/1000000),[])]
def factor35 : Polynomial := [(1,[13]), ((-820087/1000000),[])]
def factor36 : Polynomial := [(1,[11]), ((-17563/125000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36], [(818,[15, 16]), (417,[17, 18]), (315,[15, 19]), (510,[20, 21]), (315,[22, 23]), (1000,[20, 24]), (818,[22, 25]), (182,[16, 18]), (427,[16, 21]), (445,[26, 27]), (445,[16, 28]), (490,[18, 29]), (142,[18, 30]), (308,[31, 27]), (7,[19, 32]), (12,[33, 30]), (240,[33, 25]), (85,[33, 34]), (182,[21, 25]), (290,[30, 24]), (290,[27, 25]), (388,[25, 35]), (530,[36, 34]), (182,[0]), (73,[31, 20]), (391,[1, 33]), (182,[1, 24]), (32,[2]), (73,[2, 17]), (153,[3]), (818,[4]), (315,[5]), (818,[6]), (490,[7]), (1000,[8]), (391,[9]), (445,[10]), (142,[11]), (155,[12]), (85,[13]), (445,[14])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (231079/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (109133/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (211079/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (109133/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (109133/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (126503/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (124571/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (70153/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (271673/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (468457/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (284921/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (156357/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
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
  · have hbnd := (hbox 6).1
    have h' : (357633/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (28801/100000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (112143/200000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (265193/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (875429/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (126503/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (820087/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (17563/125000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmpmp
