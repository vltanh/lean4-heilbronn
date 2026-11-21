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

/-! The scalar contradiction of the BC/FS route Rpmppmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨279, false, (106701/250000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨37, false, (160867636087/250000000000)⟩, ⟨13, false, (65697579813/100000000000)⟩, ⟨35, false, (174729/200000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (62341897299/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (217824928721/1000000000000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨249, true, (20980989651/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (5838146821/62500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨34, true, (22405693783/62500000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (176044503167/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (683421331901/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((683421331901/1000000000000))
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
    cap_seed hs (4,8,9) false (677637052711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((677637052711/1000000000000))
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
    cap_seed hs (3,4,1) true (54666507159/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((54666507159/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (106701/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((106701/250000))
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
    cap_seed hs (2,1,7) false (47063682639/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((47063682639/100000000000))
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
    cap_seed hs (0,5,8) false (5428361719/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((5428361719/6250000000))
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
    cap_seed hs (0,4,1) true (375997/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375997/500000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,7) true (217824928721/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-217824928721/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (5838146821/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5838146821/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (344127937443/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-344127937443/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (176044503167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-176044503167/1000000000000))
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
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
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
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(-1,[246, 39]), (-1,[469, 23]), (1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 65, 46], ⟨39, true, (27941/100000)⟩⟩, ⟨.polynomial 1, [52, 46, 37], ⟨349, true, (25239/62500)⟩⟩, ⟨.polynomial 2, [80, 68, 78, 71, 23], ⟨56, true, (22183/125000)⟩⟩, ⟨.polynomial 3, [87, 62, 84, 64, 11], ⟨24, true, (213001/1000000)⟩⟩, ⟨.polynomial 4, [82, 54, 78, 57, 29], ⟨358, true, (105937/1000000)⟩⟩, ⟨.polynomial 5, [84, 53, 81, 57, 28], ⟨346, true, (126873/1000000)⟩⟩, ⟨.polynomial 6, [83, 56, 80, 58, 31], ⟨138, true, (53533/250000)⟩⟩, ⟨.polynomial 7, [82, 57, 81, 58, 32], ⟨378, true, (26379/250000)⟩⟩]
def state0 : List Endpoint := [⟨378, true, (26379/250000)⟩, ⟨138, true, (53533/250000)⟩, ⟨346, true, (126873/1000000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨24, true, (213001/1000000)⟩, ⟨56, true, (22183/125000)⟩, ⟨349, true, (25239/62500)⟩, ⟨39, true, (27941/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 6, 7, 58, 33], ⟨389, true, (2636/15625)⟩⟩, ⟨.polynomial 9, [87, 57, 85, 58, 32], ⟨356, true, (78263/500000)⟩⟩, ⟨.polynomial 10, [87, 43, 77, 59, 29], ⟨139, true, (23431/200000)⟩⟩, ⟨.polynomial 11, [72, 87, 51, 97, 71, 88, 36], ⟨126, true, (24799/200000)⟩⟩, ⟨.polynomial 12, [73, 86, 50, 98, 71, 89, 37], ⟨128, true, (61769/200000)⟩⟩, ⟨.polynomial 13, [42, 91, 58, 84, 2, 83, 30], ⟨137, true, (134943/1000000)⟩⟩, ⟨.polynomial 14, [53, 83, 44, 87, 52, 84, 33], ⟨478, true, (4537/40000)⟩⟩, ⟨.polynomial 15, [42, 86, 43, 85, 44, 84, 32], ⟨178, true, (101373/1000000)⟩⟩]
def state1 : List Endpoint := [⟨178, true, (101373/1000000)⟩, ⟨478, true, (4537/40000)⟩, ⟨137, true, (134943/1000000)⟩, ⟨128, true, (61769/200000)⟩, ⟨126, true, (24799/200000)⟩, ⟨139, true, (23431/200000)⟩, ⟨356, true, (78263/500000)⟩, ⟨389, true, (2636/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 76, 64, 12, 92, 77, 31], ⟨16, true, (29233/200000)⟩⟩, ⟨.polynomial 17, [93, 75, 63, 13, 16, 77, 32], ⟨69, true, (5877/50000)⟩⟩, ⟨.polynomial 18, [66, 77, 65, 79, 11, 78, 33], ⟨168, true, (5853/40000)⟩⟩, ⟨.polynomial 19, [72, 102, 92, 83, 97, 79, 44], ⟨256, true, (48749/500000)⟩⟩, ⟨.polynomial 20, [18, 103, 92, 84, 19, 80, 45], ⟨269, true, (27221/250000)⟩⟩, ⟨.polynomial 21, [17, 69, 81, 98, 104, 73, 35], ⟨46, true, (36443/250000)⟩⟩, ⟨.polynomial 22, [95, 8, 65, 99, 92, 74, 27], ⟨47, true, (114461/1000000)⟩⟩, ⟨.polynomial 23, [83, 16, 78, 75, 82, 71, 37], ⟨468, true, (36483/250000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (36483/250000)⟩, ⟨47, true, (114461/1000000)⟩, ⟨46, true, (36443/250000)⟩, ⟨269, true, (27221/250000)⟩, ⟨256, true, (48749/500000)⟩, ⟨168, true, (5853/40000)⟩, ⟨69, true, (5877/50000)⟩, ⟨16, true, (29233/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [4, 17, 79, 73, 81, 72, 38], ⟨568, true, (37233/250000)⟩⟩, ⟨.polynomial 25, [110, 64, 95, 86, 107, 69, 45], ⟨257, true, (103773/1000000)⟩⟩, ⟨.polynomial 26, [104, 65, 96, 78, 101, 70, 46], ⟨357, true, (181891/1000000)⟩⟩, ⟨.polynomial 27, [1, 65, 81, 71, 84, 66, 40], ⟨578, true, (6413/62500)⟩⟩, ⟨.polynomial 28, [20, 65, 55, 80, 19, 67, 31], ⟨379, true, (2563/25000)⟩⟩, ⟨.polynomial 29, [25, 64, 90, 99, 113, 72, 49], ⟨257, true, (104351/1000000)⟩⟩, ⟨.polynomial 30, [25, 12, 99, 76, 104, 62, 54], ⟨689, true, (8749/62500)⟩⟩, ⟨.polynomial 31, [109, 60, 102, 2, 108, 62, 36], ⟨79, true, (60873/500000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (60873/500000)⟩, ⟨689, true, (8749/62500)⟩, ⟨257, true, (104351/1000000)⟩, ⟨379, true, (2563/25000)⟩, ⟨578, true, (6413/62500)⟩, ⟨357, true, (181891/1000000)⟩, ⟨257, true, (103773/1000000)⟩, ⟨568, true, (37233/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [93, 59, 19, 68, 91, 61, 35], ⟨279, true, (71059/500000)⟩⟩, ⟨.polynomial 33, [85, 60, 26, 69, 83, 62, 36], ⟨379, true, (26669/250000)⟩⟩, ⟨.polynomial 34, [110, 12, 28], ⟨34, true, (73129/200000)⟩⟩, ⟨.polynomial 35, [111, 18, 83], ⟨13, true, (66433/200000)⟩⟩, ⟨.polynomial 36, [112, 18, 82], ⟨39, true, (15177/50000)⟩⟩, ⟨.polynomial 37, [14, 105, 76], ⟨14, true, (300461/1000000)⟩⟩, ⟨.polynomial 38, [15, 6, 74], ⟨49, true, (329207/1000000)⟩⟩, ⟨.polynomial 39, [109, 7, 70], ⟨59, true, (153873/500000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (153873/500000)⟩, ⟨49, true, (329207/1000000)⟩, ⟨14, true, (300461/1000000)⟩, ⟨39, true, (15177/50000)⟩, ⟨13, true, (66433/200000)⟩, ⟨34, true, (73129/200000)⟩, ⟨379, true, (26669/250000)⟩, ⟨279, true, (71059/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [100, 95, 16], ⟨248, true, (82983/250000)⟩⟩, ⟨.polynomial 41, [21, 96, 16], ⟨258, true, (33943/100000)⟩⟩, ⟨.polynomial 42, [30, 97, 23], ⟨128, true, (9083/25000)⟩⟩, ⟨.polynomial 43, [98, 22, 12], ⟨289, true, (85467/250000)⟩⟩, ⟨.polynomial 44, [17, 10, 75], ⟨359, true, (381567/1000000)⟩⟩, ⟨.polynomial 45, [84, 30, 29], ⟨148, true, (153899/500000)⟩⟩, ⟨.polynomial 46, [31, 82, 73], ⟨489, true, (11977/40000)⟩⟩, ⟨.polynomial 47, [19, 78, 74], ⟨589, true, (9019/31250)⟩⟩]
def state5 : List Endpoint := [⟨589, true, (9019/31250)⟩, ⟨489, true, (11977/40000)⟩, ⟨148, true, (153899/500000)⟩, ⟨359, true, (381567/1000000)⟩, ⟨289, true, (85467/250000)⟩, ⟨128, true, (9083/25000)⟩, ⟨258, true, (33943/100000)⟩, ⟨248, true, (82983/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [12, 70], ⟨17, true, (3851/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 104, 115, 132, 11, 110, 3], ⟨146, true, (349047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 105, 116, 133, 18, 17, 77], ⟨679, true, (108463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 41, 48, 127, 118, 40, 84], ⟨169, true, (48953/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [75, 100, 35, 128, 17, 104], ⟨346, true, (63943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [76, 101, 36, 129, 126, 106, 97], ⟨456, true, (66503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 102, 37, 130, 123, 49, 88], ⟨568, true, (168783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [76, 102, 121, 131, 126, 104, 89], ⟨156, true, (33853/100000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (33853/100000)⟩, ⟨568, true, (168783/1000000)⟩, ⟨456, true, (66503/500000)⟩, ⟨346, true, (63943/500000)⟩, ⟨169, true, (48953/500000)⟩, ⟨679, true, (108463/1000000)⟩, ⟨146, true, (349047/1000000)⟩, ⟨17, true, (3851/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨156, true, (33853/100000)⟩, ⟨568, true, (168783/1000000)⟩, ⟨456, true, (66503/500000)⟩, ⟨346, true, (63943/500000)⟩, ⟨169, true, (48953/500000)⟩, ⟨679, true, (108463/1000000)⟩, ⟨146, true, (349047/1000000)⟩, ⟨17, true, (3851/31250)⟩, ⟨589, true, (9019/31250)⟩, ⟨489, true, (11977/40000)⟩, ⟨148, true, (153899/500000)⟩, ⟨359, true, (381567/1000000)⟩, ⟨289, true, (85467/250000)⟩, ⟨128, true, (9083/25000)⟩, ⟨258, true, (33943/100000)⟩, ⟨248, true, (82983/250000)⟩, ⟨59, true, (153873/500000)⟩, ⟨49, true, (329207/1000000)⟩, ⟨14, true, (300461/1000000)⟩, ⟨39, true, (15177/50000)⟩, ⟨13, true, (66433/200000)⟩, ⟨34, true, (73129/200000)⟩, ⟨379, true, (26669/250000)⟩, ⟨279, true, (71059/500000)⟩, ⟨79, true, (60873/500000)⟩, ⟨257, true, (104351/1000000)⟩, ⟨357, true, (181891/1000000)⟩, ⟨47, true, (114461/1000000)⟩, ⟨46, true, (36443/250000)⟩, ⟨269, true, (27221/250000)⟩, ⟨256, true, (48749/500000)⟩, ⟨168, true, (5853/40000)⟩, ⟨178, true, (101373/1000000)⟩, ⟨137, true, (134943/1000000)⟩, ⟨126, true, (24799/200000)⟩, ⟨139, true, (23431/200000)⟩, ⟨356, true, (78263/500000)⟩, ⟨389, true, (2636/15625)⟩, ⟨138, true, (53533/250000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨24, true, (213001/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨279, false, (106701/250000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨248, false, (322482657003/500000000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨35, false, (174729/200000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (176044503167/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 33, 34, 35, 36, 37, 40, 42, 44, 45, 46, 47, 49, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 89, 91, 92, 93, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 116, 117, 118, 119, 120, 122, 123, 125, 126, 127, 129, 130, 132, 134, 136, 137, 139, 140, 141, 142] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 73, 7, 27, 16, 74, 69], ⟨579, true, (119557/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 71, 8, 96, 41, 90, 89], ⟨247, true, (234253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 72, 9, 97, 105, 32, 36], ⟨267, true, (98231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [63, 73, 10, 98, 105, 17, 16], ⟨278, true, (302271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [64, 74, 11, 99, 25, 88, 87], ⟨347, true, (54617/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 75, 12, 100, 33, 7, 11], ⟨467, true, (33079/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,8, false⟩, [64, 5, 30, 101, 104, 45, 43], ⟨378, true, (36579/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [65, 6, 31, 102, 101, 15], ⟨578, true, (51739/500000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (51739/500000)⟩, ⟨378, true, (36579/250000)⟩, ⟨467, true, (33079/200000)⟩, ⟨347, true, (54617/250000)⟩, ⟨278, true, (302271/1000000)⟩, ⟨267, true, (98231/1000000)⟩, ⟨247, true, (234253/1000000)⟩, ⟨579, true, (119557/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 11, 95, 99, 113, 108, 105], ⟨56, true, (230431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 12, 96, 100, 113, 29, 27], ⟨16, true, (156393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [66, 13, 97, 101, 111, 29, 27], ⟨69, true, (15641/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 91, 45, 102, 100, 95, 88], ⟨456, true, (133023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 92, 46, 103, 27, 94, 22], ⟨468, true, (39307/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 93, 47, 104, 9, 6, 45], ⟨678, true, (138293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 94, 48, 105, 26, 51, 81], ⟨689, true, (142517/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [68, 2, 100, 102, 103, 28], ⟨126, true, (32483/250000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (32483/250000)⟩, ⟨689, true, (142517/1000000)⟩, ⟨678, true, (138293/1000000)⟩, ⟨468, true, (39307/250000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨69, true, (15641/100000)⟩, ⟨16, true, (156393/1000000)⟩, ⟨56, true, (230431/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [67, 15, 39, 41, 31, 91, 25], ⟨478, true, (15981/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 90, 50, 12, 28, 91, 86], ⟨579, true, (61841/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 0, 40, 44, 38, 114, 111], ⟨17, true, (79449/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [60, 85, 1, 11, 124, 121, 120], ⟨27, true, (68981/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [61, 86, 2, 12, 120, 118, 39], ⟨37, true, (320563/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 87, 3, 13, 102, 59, 56], ⟨137, true, (96709/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [63, 88, 4, 14, 22, 53, 26], ⟨167, true, (34853/250000)⟩⟩, ⟨.polynomial 49, [43, 85], ⟨18, true, (49469/200000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (49469/200000)⟩, ⟨167, true, (34853/250000)⟩, ⟨137, true, (96709/500000)⟩, ⟨37, true, (320563/1000000)⟩, ⟨27, true, (68981/500000)⟩, ⟨17, true, (79449/500000)⟩, ⟨579, true, (61841/500000)⟩, ⟨478, true, (15981/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨18, true, (49469/200000)⟩, ⟨167, true, (34853/250000)⟩, ⟨137, true, (96709/500000)⟩, ⟨37, true, (320563/1000000)⟩, ⟨27, true, (68981/500000)⟩, ⟨17, true, (79449/500000)⟩, ⟨579, true, (61841/500000)⟩, ⟨478, true, (15981/100000)⟩, ⟨126, true, (32483/250000)⟩, ⟨689, true, (142517/1000000)⟩, ⟨678, true, (138293/1000000)⟩, ⟨468, true, (39307/250000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨69, true, (15641/100000)⟩, ⟨16, true, (156393/1000000)⟩, ⟨56, true, (230431/1000000)⟩, ⟨378, true, (36579/250000)⟩, ⟨467, true, (33079/200000)⟩, ⟨347, true, (54617/250000)⟩, ⟨267, true, (98231/1000000)⟩, ⟨247, true, (234253/1000000)⟩, ⟨568, true, (168783/1000000)⟩, ⟨679, true, (108463/1000000)⟩, ⟨379, true, (26669/250000)⟩, ⟨279, true, (71059/500000)⟩, ⟨47, true, (114461/1000000)⟩, ⟨269, true, (27221/250000)⟩, ⟨256, true, (48749/500000)⟩, ⟨168, true, (5853/40000)⟩, ⟨178, true, (101373/1000000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨279, false, (106701/250000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨35, false, (174729/200000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (176044503167/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 25, 29, 46, 47, 51, 53, 54, 55, 56, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [87, 14, 69], ⟨13, true, (342393/1000000)⟩⟩, ⟨.polynomial 0, [88, 14, 68], ⟨39, true, (34241/100000)⟩⟩, ⟨.polynomial 51, [27, 7, 64], ⟨14, true, (366359/1000000)⟩⟩, ⟨.polynomial 52, [87, 8, 62], ⟨15, true, (172449/500000)⟩⟩, ⟨.polynomial 53, [80, 78, 15], ⟨248, true, (85807/250000)⟩⟩, ⟨.polynomial 54, [25, 29, 65], ⟨249, true, (469371/1000000)⟩⟩, ⟨.polynomial 55, [33, 80, 27], ⟨258, true, (359281/1000000)⟩⟩, ⟨.polynomial 56, [15, 81, 35], ⟨128, true, (369257/1000000)⟩⟩]
def state10 : List Endpoint := [⟨128, true, (369257/1000000)⟩, ⟨258, true, (359281/1000000)⟩, ⟨249, true, (469371/1000000)⟩, ⟨248, true, (85807/250000)⟩, ⟨15, true, (172449/500000)⟩, ⟨14, true, (366359/1000000)⟩, ⟨39, true, (34241/100000)⟩, ⟨13, true, (342393/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [27, 82, 18], ⟨278, true, (82381/250000)⟩⟩, ⟨.polynomial 58, [83, 35, 18], ⟨289, true, (344401/1000000)⟩⟩, ⟨.polynomial 1, [28, 33, 70], ⟨349, true, (13067/31250)⟩⟩, ⟨.polynomial 59, [73, 28, 12], ⟨146, true, (397807/1000000)⟩⟩, ⟨.polynomial 60, [74, 19, 41], ⟨148, true, (354183/1000000)⟩⟩, ⟨.polynomial 61, [30, 73, 35], ⟨469, true, (183429/500000)⟩⟩, ⟨.polynomial 62, [21, 74, 70], ⟨489, true, (34581/100000)⟩⟩, ⟨.polynomial 3, [107, 10, 105, 92, 55], ⟨24, true, (220231/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (220231/1000000)⟩, ⟨489, true, (34581/100000)⟩, ⟨469, true, (183429/500000)⟩, ⟨148, true, (354183/1000000)⟩, ⟨146, true, (397807/1000000)⟩, ⟨349, true, (13067/31250)⟩, ⟨289, true, (344401/1000000)⟩, ⟨278, true, (82381/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [15, 87, 102, 88, 70], ⟨138, true, (44261/200000)⟩⟩, ⟨.polynomial 8, [103, 6, 15, 88, 71], ⟨389, true, (36139/200000)⟩⟩, ⟨.polynomial 63, [2, 5, 15, 13, 62], ⟨48, true, (46533/200000)⟩⟩, ⟨.polynomial 10, [18, 77, 101, 89, 69], ⟨139, true, (126129/1000000)⟩⟩, ⟨.polynomial 64, [95, 76, 10, 77, 59], ⟨189, true, (95309/1000000)⟩⟩, ⟨.polynomial 65, [99, 108, 33, 115, 97, 109, 75], ⟨256, true, (12287/125000)⟩⟩, ⟨.polynomial 11, [99, 109, 10, 116, 98, 21, 76], ⟨126, true, (144613/1000000)⟩⟩, ⟨.polynomial 66, [99, 21, 9, 117, 17, 110, 77], ⟨269, true, (33343/250000)⟩⟩]
def state12 : List Endpoint := [⟨269, true, (33343/250000)⟩, ⟨126, true, (144613/1000000)⟩, ⟨256, true, (12287/125000)⟩, ⟨189, true, (95309/1000000)⟩, ⟨139, true, (126129/1000000)⟩, ⟨48, true, (46533/200000)⟩, ⟨389, true, (36139/200000)⟩, ⟨138, true, (44261/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [80, 101, 3, 44, 81, 19, 67], ⟨178, true, (118973/1000000)⟩⟩, ⟨.polynomial 68, [97, 99, 13, 104, 94, 20, 65], ⟨346, true, (143943/1000000)⟩⟩, ⟨.polynomial 22, [111, 28, 91, 25, 110, 98, 63], ⟨47, true, (133133/1000000)⟩⟩, ⟨.polynomial 25, [120, 89, 111, 104, 31, 93, 78], ⟨257, true, (3477/31250)⟩⟩, ⟨.polynomial 26, [116, 90, 112, 100, 31, 94, 79], ⟨357, true, (11801/62500)⟩⟩, ⟨.polynomial 27, [1, 16, 20, 95, 22, 91, 73], ⟨578, true, (130301/1000000)⟩⟩, ⟨.polynomial 28, [46, 91, 86, 102, 12, 92, 65], ⟨379, true, (54593/500000)⟩⟩, ⟨.polynomial 69, [123, 42, 31, 107, 121, 19, 71], ⟨46, true, (17987/100000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (17987/100000)⟩, ⟨379, true, (54593/500000)⟩, ⟨578, true, (130301/1000000)⟩, ⟨357, true, (11801/62500)⟩, ⟨257, true, (3477/31250)⟩, ⟨47, true, (133133/1000000)⟩, ⟨346, true, (143943/1000000)⟩, ⟨178, true, (118973/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [103, 46, 13, 101, 118, 20, 86], ⟨168, true, (179069/1000000)⟩⟩, ⟨.polynomial 71, [104, 46, 14, 100, 119, 19, 87], ⟨689, true, (33713/200000)⟩⟩, ⟨.polynomial 31, [122, 91, 30, 3, 33, 40, 71], ⟨79, true, (150883/1000000)⟩⟩, ⟨.polynomial 72, [123, 91, 66, 0, 121, 41, 84], ⟨379, true, (29447/250000)⟩⟩, ⟨.polynomial 32, [113, 92, 28, 96, 31, 93, 71], ⟨279, true, (31571/200000)⟩⟩, ⟨.polynomial 34, [124, 5, 11], ⟨34, true, (416813/1000000)⟩⟩, ⟨.polynomial 37, [11, 43, 100], ⟨14, true, (385031/1000000)⟩⟩, ⟨.polynomial 38, [12, 4, 99], ⟨49, true, (47127/125000)⟩⟩]
def state14 : List Endpoint := [⟨49, true, (47127/125000)⟩, ⟨14, true, (385031/1000000)⟩, ⟨34, true, (416813/1000000)⟩, ⟨279, true, (31571/200000)⟩, ⟨379, true, (29447/250000)⟩, ⟨79, true, (150883/1000000)⟩, ⟨689, true, (33713/200000)⟩, ⟨168, true, (179069/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨49, true, (47127/125000)⟩, ⟨14, true, (385031/1000000)⟩, ⟨34, true, (416813/1000000)⟩, ⟨279, true, (31571/200000)⟩, ⟨379, true, (29447/250000)⟩, ⟨79, true, (150883/1000000)⟩, ⟨689, true, (33713/200000)⟩, ⟨168, true, (179069/1000000)⟩, ⟨46, true, (17987/100000)⟩, ⟨578, true, (130301/1000000)⟩, ⟨357, true, (11801/62500)⟩, ⟨257, true, (3477/31250)⟩, ⟨47, true, (133133/1000000)⟩, ⟨346, true, (143943/1000000)⟩, ⟨178, true, (118973/1000000)⟩, ⟨269, true, (33343/250000)⟩, ⟨126, true, (144613/1000000)⟩, ⟨256, true, (12287/125000)⟩, ⟨139, true, (126129/1000000)⟩, ⟨138, true, (44261/200000)⟩, ⟨24, true, (220231/1000000)⟩, ⟨489, true, (34581/100000)⟩, ⟨248, true, (85807/250000)⟩, ⟨15, true, (172449/500000)⟩, ⟨39, true, (34241/100000)⟩, ⟨137, true, (96709/500000)⟩, ⟨37, true, (320563/1000000)⟩, ⟨27, true, (68981/500000)⟩, ⟨17, true, (79449/500000)⟩, ⟨579, true, (61841/500000)⟩, ⟨478, true, (15981/100000)⟩, ⟨456, true, (133023/1000000)⟩, ⟨56, true, (230431/1000000)⟩, ⟨568, true, (168783/1000000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨279, false, (106701/250000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨35, false, (174729/200000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (176044503167/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 35, 36, 38, 42, 43, 44, 45, 46, 47, 52, 55, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [88, 5, 29], ⟨59, true, (73513/200000)⟩⟩, ⟨.polynomial 41, [18, 79, 34], ⟨258, true, (360079/1000000)⟩⟩, ⟨.polynomial 42, [18, 80, 9], ⟨128, true, (208341/500000)⟩⟩, ⟨.polynomial 43, [81, 18, 9], ⟨289, true, (394937/1000000)⟩⟩, ⟨.polynomial 44, [14, 8, 33], ⟨359, true, (215143/500000)⟩⟩, ⟨.polynomial 45, [71, 35, 19], ⟨148, true, (371783/1000000)⟩⟩, ⟨.polynomial 73, [69, 15, 20], ⟨158, true, (171137/500000)⟩⟩, ⟨.polynomial 74, [30], ⟨13, true, (172449/500000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (172449/500000)⟩, ⟨158, true, (171137/500000)⟩, ⟨148, true, (371783/1000000)⟩, ⟨359, true, (215143/500000)⟩, ⟨289, true, (394937/1000000)⟩, ⟨128, true, (208341/500000)⟩, ⟨258, true, (360079/1000000)⟩, ⟨59, true, (73513/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 86, 93, 103, 9, 89, 2], ⟨146, true, (407379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [68, 87, 94, 104, 14, 12, 69], ⟨679, true, (58687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 44, 42, 101, 96, 28, 72], ⟨169, true, (50869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [67, 83, 96, 102, 34, 85, 4], ⟨156, true, (383421/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [67, 78, 40, 24, 11, 79, 74], ⟨579, true, (25391/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 76, 41, 101, 33, 95, 94], ⟨247, true, (58819/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [68, 77, 42, 102, 16, 91, 90], ⟨347, true, (225711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 78, 43, 103, 23, 46, 6], ⟨467, true, (178491/1000000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (178491/1000000)⟩, ⟨347, true, (225711/1000000)⟩, ⟨247, true, (58819/250000)⟩, ⟨579, true, (25391/200000)⟩, ⟨156, true, (383421/1000000)⟩, ⟨169, true, (50869/500000)⟩, ⟨679, true, (58687/500000)⟩, ⟨146, true, (407379/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 29, 96, 100, 112, 8, 17], ⟨16, true, (42551/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 30, 97, 101, 44, 43, 29], ⟨67, true, (160797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [68, 31, 98, 102, 111, 42, 18], ⟨69, true, (168713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 92, 35, 103, 101, 96, 89], ⟨456, true, (133057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [69, 93, 36, 104, 42, 95, 14], ⟨468, true, (33577/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 94, 37, 105, 19, 56, 14], ⟨568, true, (175367/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [68, 9, 25, 33, 44, 90, 43], ⟨478, true, (2701/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 89, 48, 8, 18, 90, 85], ⟨579, true, (64431/500000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (64431/500000)⟩, ⟨478, true, (2701/15625)⟩, ⟨568, true, (175367/1000000)⟩, ⟨468, true, (33577/200000)⟩, ⟨456, true, (133057/1000000)⟩, ⟨69, true, (168713/1000000)⟩, ⟨67, true, (160797/1000000)⟩, ⟨16, true, (42551/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 0, 28, 34, 16, 47, 110], ⟨17, true, (175843/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [63, 85, 89, 2, 106, 22, 104], ⟨127, true, (3101/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 40, 35, 89, 60, 99, 98], ⟨367, true, (10231/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [63, 87, 3, 36, 124, 121, 120], ⟨27, true, (139371/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 88, 4, 37, 102, 47, 46], ⟨137, true, (100783/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [65, 89, 5, 38, 17, 36, 18], ⟨167, true, (3093/20000)⟩⟩, ⟨.polynomial 50, [121, 13, 103], ⟨13, true, (89051/250000)⟩⟩, ⟨.polynomial 75, [122, 13, 4], ⟨37, true, (356107/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (356107/1000000)⟩, ⟨13, true, (89051/250000)⟩, ⟨167, true, (3093/20000)⟩, ⟨137, true, (100783/500000)⟩, ⟨27, true, (139371/1000000)⟩, ⟨367, true, (10231/100000)⟩, ⟨127, true, (3101/15625)⟩, ⟨17, true, (175843/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (356107/1000000)⟩, ⟨13, true, (89051/250000)⟩, ⟨167, true, (3093/20000)⟩, ⟨137, true, (100783/500000)⟩, ⟨27, true, (139371/1000000)⟩, ⟨127, true, (3101/15625)⟩, ⟨17, true, (175843/1000000)⟩, ⟨579, true, (64431/500000)⟩, ⟨478, true, (2701/15625)⟩, ⟨568, true, (175367/1000000)⟩, ⟨468, true, (33577/200000)⟩, ⟨456, true, (133057/1000000)⟩, ⟨69, true, (168713/1000000)⟩, ⟨16, true, (42551/250000)⟩, ⟨467, true, (178491/1000000)⟩, ⟨347, true, (225711/1000000)⟩, ⟨247, true, (58819/250000)⟩, ⟨679, true, (58687/500000)⟩, ⟨289, true, (394937/1000000)⟩, ⟨128, true, (208341/500000)⟩, ⟨279, true, (31571/200000)⟩, ⟨379, true, (29447/250000)⟩, ⟨257, true, (3477/31250)⟩, ⟨47, true, (133133/1000000)⟩, ⟨178, true, (118973/1000000)⟩, ⟨256, true, (12287/125000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨279, false, (106701/250000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 22, 28, 29, 35, 36, 43, 44, 46, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [82, 12, 62], ⟨39, true, (354713/1000000)⟩⟩, ⟨.polynomial 51, [24, 7, 58], ⟨14, true, (50247/125000)⟩⟩, ⟨.polynomial 52, [81, 8, 56], ⟨15, true, (361843/1000000)⟩⟩, ⟨.polynomial 53, [74, 72, 13], ⟨248, true, (70777/200000)⟩⟩, ⟨.polynomial 54, [20, 24, 59], ⟨249, true, (486131/1000000)⟩⟩, ⟨.polynomial 76, [27, 10, 59], ⟨125, true, (50341/125000)⟩⟩, ⟨.polynomial 55, [31, 75, 15], ⟨258, true, (366663/1000000)⟩⟩, ⟨.polynomial 59, [64, 21, 9], ⟨146, true, (426141/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (426141/1000000)⟩, ⟨258, true, (366663/1000000)⟩, ⟨125, true, (50341/125000)⟩, ⟨249, true, (486131/1000000)⟩, ⟨248, true, (70777/200000)⟩, ⟨15, true, (361843/1000000)⟩, ⟨14, true, (50247/125000)⟩, ⟨39, true, (354713/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [65, 16, 32], ⟨148, true, (384837/1000000)⟩⟩, ⟨.polynomial 61, [23, 64, 26], ⟨469, true, (77773/200000)⟩⟩, ⟨.polynomial 62, [18, 65, 61], ⟨489, true, (22429/62500)⟩⟩, ⟨.polynomial 3, [98, 7, 96, 83, 47], ⟨24, true, (22143/100000)⟩⟩, ⟨.polynomial 77, [99, 5, 97, 6, 48], ⟨25, true, (11079/62500)⟩⟩, ⟨.polynomial 6, [14, 79, 94, 80, 62], ⟨138, true, (55717/250000)⟩⟩, ⟨.polynomial 63, [2, 5, 12, 10, 54], ⟨48, true, (259753/1000000)⟩⟩, ⟨.polynomial 78, [16, 6, 13, 1, 49], ⟨18, true, (64787/250000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (64787/250000)⟩, ⟨48, true, (259753/1000000)⟩, ⟨138, true, (55717/250000)⟩, ⟨25, true, (11079/62500)⟩, ⟨24, true, (22143/100000)⟩, ⟨489, true, (22429/62500)⟩, ⟨469, true, (77773/200000)⟩, ⟨148, true, (384837/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [17, 69, 93, 81, 62], ⟨139, true, (32021/250000)⟩⟩, ⟨.polynomial 64, [87, 68, 35, 69, 52], ⟨189, true, (1329/12500)⟩⟩, ⟨.polynomial 11, [90, 100, 10, 106, 89, 19, 67], ⟨126, true, (74691/500000)⟩⟩, ⟨.polynomial 66, [90, 18, 9, 107, 14, 101, 68], ⟨269, true, (139151/1000000)⟩⟩, ⟨.polynomial 67, [71, 92, 2, 36, 72, 16, 59], ⟨178, true, (123171/1000000)⟩⟩, ⟨.polynomial 68, [88, 90, 13, 95, 85, 17, 57], ⟨346, true, (37083/250000)⟩⟩, ⟨.polynomial 22, [102, 25, 82, 23, 101, 89, 55], ⟨47, true, (17033/125000)⟩⟩, ⟨.polynomial 25, [10, 80, 102, 95, 27, 84, 70], ⟨257, true, (2233/20000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (2233/20000)⟩, ⟨47, true, (17033/125000)⟩, ⟨346, true, (37083/250000)⟩, ⟨178, true, (123171/1000000)⟩, ⟨269, true, (139151/1000000)⟩, ⟨126, true, (74691/500000)⟩, ⟨189, true, (1329/12500)⟩, ⟨139, true, (32021/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [107, 81, 103, 91, 24, 85, 71], ⟨357, true, (97369/500000)⟩⟩, ⟨.polynomial 69, [112, 35, 9, 96, 110, 17, 61], ⟨46, true, (95983/500000)⟩⟩, ⟨.polynomial 79, [22, 33, 15, 2, 44, 86, 65], ⟨578, true, (139671/1000000)⟩⟩, ⟨.polynomial 70, [93, 40, 12, 91, 108, 19, 76], ⟨168, true, (48329/250000)⟩⟩, ⟨.polynomial 71, [94, 40, 13, 90, 109, 18, 77], ⟨689, true, (180493/1000000)⟩⟩, ⟨.polynomial 31, [112, 81, 26, 50, 30, 36, 62], ⟨79, true, (160631/1000000)⟩⟩, ⟨.polynomial 72, [113, 81, 57, 0, 111, 37, 75], ⟨379, true, (120641/1000000)⟩⟩, ⟨.polynomial 32, [103, 82, 50, 86, 27, 83, 62], ⟨279, true, (41297/250000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (41297/250000)⟩, ⟨379, true, (120641/1000000)⟩, ⟨79, true, (160631/1000000)⟩, ⟨689, true, (180493/1000000)⟩, ⟨168, true, (48329/250000)⟩, ⟨578, true, (139671/1000000)⟩, ⟨46, true, (95983/500000)⟩, ⟨357, true, (97369/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [114, 6, 10], ⟨34, true, (216649/500000)⟩⟩, ⟨.polynomial 37, [10, 39, 90], ⟨14, true, (405107/1000000)⟩⟩, ⟨.polynomial 38, [11, 4, 89], ⟨49, true, (77979/200000)⟩⟩, ⟨.polynomial 42, [16, 104, 7], ⟨128, true, (217849/500000)⟩⟩, ⟨.polynomial 43, [105, 16, 7], ⟨289, true, (103161/250000)⟩⟩, ⟨.polynomial 80, [52, 6, 92], ⟨349, true, (54919/125000)⟩⟩, ⟨.polynomial 44, [13, 7, 45], ⟨359, true, (444241/1000000)⟩⟩, ⟨.polynomial 45, [96, 47, 18], ⟨148, true, (77807/200000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (77807/200000)⟩, ⟨359, true, (444241/1000000)⟩, ⟨349, true, (54919/125000)⟩, ⟨289, true, (103161/250000)⟩, ⟨128, true, (217849/500000)⟩, ⟨49, true, (77979/200000)⟩, ⟨14, true, (405107/1000000)⟩, ⟨34, true, (216649/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [94, 13, 19], ⟨158, true, (177921/500000)⟩⟩, ⟨.polynomial 74, [38], ⟨13, true, (361843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [92, 111, 118, 128, 12, 10, 93], ⟨679, true, (120767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [91, 106, 119, 125, 40, 108, 2], ⟨156, true, (197491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [92, 107, 120, 126, 121, 27, 26], ⟨169, true, (102531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [91, 99, 51, 124, 33, 118, 117], ⟨247, true, (117723/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [92, 100, 52, 125, 20, 57, 38], ⟨467, true, (45721/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [91, 54, 17, 126, 14, 115, 9], ⟨347, true, (115433/500000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (115433/500000)⟩, ⟨467, true, (45721/250000)⟩, ⟨247, true, (117723/500000)⟩, ⟨169, true, (102531/1000000)⟩, ⟨156, true, (197491/500000)⟩, ⟨679, true, (120767/1000000)⟩, ⟨13, true, (361843/1000000)⟩, ⟨158, true, (177921/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨347, true, (115433/500000)⟩, ⟨467, true, (45721/250000)⟩, ⟨247, true, (117723/500000)⟩, ⟨169, true, (102531/1000000)⟩, ⟨156, true, (197491/500000)⟩, ⟨679, true, (120767/1000000)⟩, ⟨13, true, (361843/1000000)⟩, ⟨148, true, (77807/200000)⟩, ⟨359, true, (444241/1000000)⟩, ⟨289, true, (103161/250000)⟩, ⟨128, true, (217849/500000)⟩, ⟨49, true, (77979/200000)⟩, ⟨14, true, (405107/1000000)⟩, ⟨279, true, (41297/250000)⟩, ⟨379, true, (120641/1000000)⟩, ⟨168, true, (48329/250000)⟩, ⟨578, true, (139671/1000000)⟩, ⟨357, true, (97369/500000)⟩, ⟨257, true, (2233/20000)⟩, ⟨47, true, (17033/125000)⟩, ⟨346, true, (37083/250000)⟩, ⟨178, true, (123171/1000000)⟩, ⟨126, true, (74691/500000)⟩, ⟨139, true, (32021/250000)⟩, ⟨138, true, (55717/250000)⟩, ⟨25, true, (11079/62500)⟩, ⟨489, true, (22429/62500)⟩, ⟨248, true, (70777/200000)⟩, ⟨15, true, (361843/1000000)⟩, ⟨39, true, (354713/1000000)⟩, ⟨37, true, (356107/1000000)⟩, ⟨137, true, (100783/500000)⟩, ⟨27, true, (139371/1000000)⟩, ⟨579, true, (64431/500000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 17, 20, 21, 23, 24, 25, 26, 27, 29, 31, 34, 35, 37, 44, 45, 47, 48, 51, 52, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 20, 78, 82, 94, 6, 12], ⟨16, true, (175459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 21, 79, 83, 33, 31, 20], ⟨67, true, (168171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [51, 22, 80, 84, 93, 31, 13], ⟨69, true, (172287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [51, 74, 25, 85, 83, 78, 71], ⟨456, true, (16633/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 75, 26, 86, 31, 77, 11], ⟨468, true, (42959/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [50, 38, 18, 23, 32, 71, 31], ⟨478, true, (44351/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [48, 70, 37, 6, 14, 71, 66], ⟨579, true, (65173/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 0, 21, 24, 13, 35, 91], ⟨17, true, (18297/100000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (18297/100000)⟩, ⟨579, true, (65173/500000)⟩, ⟨478, true, (44351/250000)⟩, ⟨468, true, (42959/250000)⟩, ⟨456, true, (16633/125000)⟩, ⟨69, true, (172287/1000000)⟩, ⟨67, true, (168171/1000000)⟩, ⟨16, true, (175459/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 29, 24, 69, 42, 79, 78], ⟨367, true, (51319/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [45, 67, 2, 25, 34, 101, 100], ⟨27, true, (139941/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 68, 3, 26, 82, 34, 33], ⟨137, true, (203387/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [47, 69, 4, 27, 15, 26, 14], ⟨167, true, (79821/500000)⟩⟩, ⟨.polynomial 49, [18, 67], ⟨18, true, (53889/200000)⟩⟩, ⟨.polynomial 75, [102, 11, 4], ⟨37, true, (363809/1000000)⟩⟩, ⟨.polynomial 0, [103, 11, 83], ⟨39, true, (358287/1000000)⟩⟩, ⟨.polynomial 51, [34, 7, 79], ⟨14, true, (206117/500000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (206117/500000)⟩, ⟨39, true, (358287/1000000)⟩, ⟨37, true, (363809/1000000)⟩, ⟨18, true, (53889/200000)⟩, ⟨167, true, (79821/500000)⟩, ⟨137, true, (203387/1000000)⟩, ⟨27, true, (139941/1000000)⟩, ⟨367, true, (51319/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [102, 8, 77], ⟨15, true, (36897/100000)⟩⟩, ⟨.polynomial 53, [95, 93, 12], ⟨248, true, (89459/250000)⟩⟩, ⟨.polynomial 54, [20, 31, 80], ⟨249, true, (246817/500000)⟩⟩, ⟨.polynomial 59, [83, 20, 7], ⟨146, true, (217763/500000)⟩⟩, ⟨.polynomial 60, [84, 14, 41], ⟨148, true, (15743/40000)⟩⟩, ⟨.polynomial 61, [22, 83, 26], ⟨469, true, (396651/1000000)⟩⟩, ⟨.polynomial 62, [16, 84, 80], ⟨489, true, (90851/250000)⟩⟩, ⟨.polynomial 81, [117, 108, 115, 6, 73], ⟨25, true, (179451/1000000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (179451/1000000)⟩, ⟨489, true, (90851/250000)⟩, ⟨469, true, (396651/1000000)⟩, ⟨148, true, (15743/40000)⟩, ⟨146, true, (217763/500000)⟩, ⟨249, true, (246817/500000)⟩, ⟨248, true, (89459/250000)⟩, ⟨15, true, (36897/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 3, [118, 6, 116, 103, 67], ⟨24, true, (71/320)⟩⟩, ⟨.polynomial 6, [31, 98, 113, 99, 81], ⟨138, true, (111753/500000)⟩⟩, ⟨.polynomial 63, [1, 5, 10, 8, 73], ⟨48, true, (33521/125000)⟩⟩, ⟨.polynomial 10, [33, 87, 111, 99, 80], ⟨139, true, (64441/500000)⟩⟩, ⟨.polynomial 82, [38, 87, 105, 49, 72], ⟨189, true, (22087/200000)⟩⟩, ⟨.polynomial 11, [108, 118, 9, 124, 107, 35, 85], ⟨126, true, (75541/500000)⟩⟩, ⟨.polynomial 66, [108, 15, 8, 125, 11, 119, 86], ⟨269, true, (28257/200000)⟩⟩, ⟨.polynomial 67, [89, 110, 2, 33, 90, 13, 77], ⟨178, true, (124717/1000000)⟩⟩]
def state28 : List Endpoint := [⟨178, true, (124717/1000000)⟩, ⟨269, true, (28257/200000)⟩, ⟨126, true, (75541/500000)⟩, ⟨189, true, (22087/200000)⟩, ⟨139, true, (64441/500000)⟩, ⟨48, true, (33521/125000)⟩, ⟨138, true, (111753/500000)⟩, ⟨24, true, (71/320)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨178, true, (124717/1000000)⟩, ⟨269, true, (28257/200000)⟩, ⟨126, true, (75541/500000)⟩, ⟨189, true, (22087/200000)⟩, ⟨139, true, (64441/500000)⟩, ⟨48, true, (33521/125000)⟩, ⟨138, true, (111753/500000)⟩, ⟨24, true, (71/320)⟩, ⟨25, true, (179451/1000000)⟩, ⟨489, true, (90851/250000)⟩, ⟨469, true, (396651/1000000)⟩, ⟨146, true, (217763/500000)⟩, ⟨248, true, (89459/250000)⟩, ⟨15, true, (36897/100000)⟩, ⟨39, true, (358287/1000000)⟩, ⟨37, true, (363809/1000000)⟩, ⟨18, true, (53889/200000)⟩, ⟨137, true, (203387/1000000)⟩, ⟨27, true, (139941/1000000)⟩, ⟨17, true, (18297/100000)⟩, ⟨579, true, (65173/500000)⟩, ⟨478, true, (44351/250000)⟩, ⟨468, true, (42959/250000)⟩, ⟨456, true, (16633/125000)⟩, ⟨69, true, (172287/1000000)⟩, ⟨16, true, (175459/1000000)⟩, ⟨347, true, (115433/500000)⟩, ⟨13, true, (361843/1000000)⟩, ⟨289, true, (103161/250000)⟩, ⟨128, true, (217849/500000)⟩, ⟨379, true, (120641/1000000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 38, 41, 42, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [71, 73, 11, 78, 68, 12, 40], ⟨346, true, (149833/1000000)⟩⟩, ⟨.polynomial 22, [85, 18, 65, 28, 84, 72, 39], ⟨47, true, (34309/250000)⟩⟩, ⟨.polynomial 25, [10, 63, 85, 78, 20, 67, 53], ⟨257, true, (22403/200000)⟩⟩, ⟨.polynomial 26, [90, 64, 86, 74, 18, 68, 54], ⟨357, true, (196021/1000000)⟩⟩, ⟨.polynomial 69, [95, 26, 20, 79, 93, 15, 44], ⟨46, true, (196739/1000000)⟩⟩, ⟨.polynomial 79, [17, 25, 14, 2, 33, 69, 48], ⟨578, true, (143467/1000000)⟩⟩, ⟨.polynomial 70, [76, 31, 11, 74, 91, 17, 59], ⟨168, true, (198049/1000000)⟩⟩, ⟨.polynomial 71, [77, 31, 12, 73, 92, 17, 60], ⟨689, true, (184493/1000000)⟩⟩]
def state29 : List Endpoint := [⟨689, true, (184493/1000000)⟩, ⟨168, true, (198049/1000000)⟩, ⟨578, true, (143467/1000000)⟩, ⟨46, true, (196739/1000000)⟩, ⟨357, true, (196021/1000000)⟩, ⟨257, true, (22403/200000)⟩, ⟨47, true, (34309/250000)⟩, ⟨346, true, (149833/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [95, 64, 21, 38, 35, 28, 46], ⟨79, true, (164243/1000000)⟩⟩, ⟨.polynomial 72, [96, 64, 41, 0, 94, 29, 58], ⟨379, true, (121559/1000000)⟩⟩, ⟨.polynomial 32, [86, 65, 39, 69, 22, 66, 46], ⟨279, true, (21011/125000)⟩⟩, ⟨.polynomial 34, [97, 6, 10], ⟨34, true, (109893/250000)⟩⟩, ⟨.polynomial 37, [10, 31, 73], ⟨14, true, (206603/500000)⟩⟩, ⟨.polynomial 38, [11, 4, 72], ⟨49, true, (394479/1000000)⟩⟩, ⟨.polynomial 42, [16, 87, 7], ⟨128, true, (442131/1000000)⟩⟩, ⟨.polynomial 43, [88, 16, 7], ⟨289, true, (209389/500000)⟩⟩]
def state30 : List Endpoint := [⟨289, true, (209389/500000)⟩, ⟨128, true, (442131/1000000)⟩, ⟨49, true, (394479/1000000)⟩, ⟨14, true, (206603/500000)⟩, ⟨34, true, (109893/250000)⟩, ⟨279, true, (21011/125000)⟩, ⟨379, true, (121559/1000000)⟩, ⟨79, true, (164243/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 80, [42, 6, 75], ⟨349, true, (17817/40000)⟩⟩, ⟨.polynomial 44, [13, 7, 37], ⟨359, true, (223963/500000)⟩⟩, ⟨.polynomial 45, [79, 39, 18], ⟨148, true, (395121/1000000)⟩⟩, ⟨.polynomial 74, [32], ⟨13, true, (36897/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [74, 93, 100, 110, 11, 9, 75], ⟨679, true, (6103/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [73, 88, 101, 107, 102, 25, 24], ⟨169, true, (51749/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 80, 41, 105, 29, 99, 98], ⟨247, true, (235509/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 81, 42, 106, 18, 46, 34], ⟨467, true, (184893/1000000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (184893/1000000)⟩, ⟨247, true, (235509/1000000)⟩, ⟨169, true, (51749/500000)⟩, ⟨679, true, (6103/50000)⟩, ⟨13, true, (36897/100000)⟩, ⟨148, true, (395121/1000000)⟩, ⟨359, true, (223963/500000)⟩, ⟨349, true, (17817/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [72, 44, 15, 107, 12, 96, 7], ⟨347, true, (3651/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 24, 100, 104, 116, 5, 12], ⟨16, true, (8881/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 25, 101, 105, 44, 41, 24], ⟨67, true, (170013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 26, 102, 106, 115, 41, 13], ⟨69, true, (34689/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [73, 96, 30, 107, 105, 100, 93], ⟨456, true, (133067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [74, 97, 31, 108, 41, 99, 10], ⟨468, true, (21657/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [72, 50, 19, 27, 42, 93, 39], ⟨478, true, (35883/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 92, 48, 6, 13, 93, 88], ⟨579, true, (65369/500000)⟩⟩]
def state32 : List Endpoint := [⟨579, true, (65369/500000)⟩, ⟨478, true, (35883/200000)⟩, ⟨468, true, (21657/125000)⟩, ⟨456, true, (133067/1000000)⟩, ⟨69, true, (34689/200000)⟩, ⟨67, true, (170013/1000000)⟩, ⟨16, true, (8881/50000)⟩, ⟨347, true, (3651/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨579, true, (65369/500000)⟩, ⟨478, true, (35883/200000)⟩, ⟨468, true, (21657/125000)⟩, ⟨456, true, (133067/1000000)⟩, ⟨69, true, (34689/200000)⟩, ⟨67, true, (170013/1000000)⟩, ⟨16, true, (8881/50000)⟩, ⟨347, true, (3651/15625)⟩, ⟨467, true, (184893/1000000)⟩, ⟨247, true, (235509/1000000)⟩, ⟨169, true, (51749/500000)⟩, ⟨679, true, (6103/50000)⟩, ⟨13, true, (36897/100000)⟩, ⟨289, true, (209389/500000)⟩, ⟨128, true, (442131/1000000)⟩, ⟨279, true, (21011/125000)⟩, ⟨379, true, (121559/1000000)⟩, ⟨79, true, (164243/1000000)⟩, ⟨168, true, (198049/1000000)⟩, ⟨578, true, (143467/1000000)⟩, ⟨357, true, (196021/1000000)⟩, ⟨47, true, (34309/250000)⟩, ⟨178, true, (124717/1000000)⟩, ⟨139, true, (64441/500000)⟩, ⟨138, true, (111753/500000)⟩, ⟨25, true, (179451/1000000)⟩, ⟨146, true, (217763/500000)⟩, ⟨15, true, (36897/100000)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 21, 22, 23, 25, 26, 28, 30, 32, 36, 38, 40, 43, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 0, 16, 20, 12, 27, 78], ⟨17, true, (185837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [33, 53, 57, 2, 27, 19, 11], ⟨167, true, (81021/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 24, 21, 57, 30, 67, 66], ⟨367, true, (102759/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [33, 55, 3, 22, 28, 89, 88], ⟨27, true, (28069/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [34, 56, 4, 23, 70, 28, 27], ⟨137, true, (2041/10000)⟩⟩, ⟨.polynomial 49, [17, 54], ⟨18, true, (4293/15625)⟩⟩, ⟨.polynomial 75, [89, 11, 3], ⟨37, true, (91443/250000)⟩⟩, ⟨.polynomial 0, [90, 11, 70], ⟨39, true, (71889/200000)⟩⟩]
def state33 : List Endpoint := [⟨39, true, (71889/200000)⟩, ⟨37, true, (91443/250000)⟩, ⟨18, true, (4293/15625)⟩, ⟨137, true, (2041/10000)⟩, ⟨27, true, (28069/200000)⟩, ⟨367, true, (102759/1000000)⟩, ⟨167, true, (81021/500000)⟩, ⟨17, true, (185837/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 51, [29, 7, 66], ⟨14, true, (416073/1000000)⟩⟩, ⟨.polynomial 52, [89, 8, 64], ⟨15, true, (371837/1000000)⟩⟩, ⟨.polynomial 83, [90, 27, 10], ⟨59, true, (387981/1000000)⟩⟩, ⟨.polynomial 53, [83, 81, 13], ⟨248, true, (44907/125000)⟩⟩, ⟨.polynomial 54, [21, 27, 68], ⟨249, true, (496597/1000000)⟩⟩, ⟨.polynomial 59, [71, 21, 11], ⟨146, true, (87987/200000)⟩⟩, ⟨.polynomial 60, [72, 15, 36], ⟨148, true, (99283/250000)⟩⟩, ⟨.polynomial 61, [23, 71, 26], ⟨469, true, (399953/1000000)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (399953/1000000)⟩, ⟨148, true, (99283/250000)⟩, ⟨146, true, (87987/200000)⟩, ⟨249, true, (496597/1000000)⟩, ⟨248, true, (44907/125000)⟩, ⟨59, true, (387981/1000000)⟩, ⟨15, true, (371837/1000000)⟩, ⟨14, true, (416073/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 62, [17, 72, 68], ⟨489, true, (73083/200000)⟩⟩, ⟨.polynomial 81, [105, 96, 103, 7, 61], ⟨25, true, (36103/200000)⟩⟩, ⟨.polynomial 3, [106, 6, 104, 91, 55], ⟨24, true, (44407/200000)⟩⟩, ⟨.polynomial 6, [31, 86, 101, 87, 69], ⟨138, true, (224313/1000000)⟩⟩, ⟨.polynomial 63, [1, 5, 11, 8, 61], ⟨48, true, (54277/200000)⟩⟩, ⟨.polynomial 10, [33, 75, 99, 87, 68], ⟨139, true, (129891/1000000)⟩⟩, ⟨.polynomial 82, [36, 75, 93, 44, 60], ⟨189, true, (112011/1000000)⟩⟩, ⟨.polynomial 11, [96, 106, 9, 112, 95, 35, 73], ⟨126, true, (152387/1000000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (152387/1000000)⟩, ⟨189, true, (112011/1000000)⟩, ⟨139, true, (129891/1000000)⟩, ⟨48, true, (54277/200000)⟩, ⟨138, true, (224313/1000000)⟩, ⟨24, true, (44407/200000)⟩, ⟨25, true, (36103/200000)⟩, ⟨489, true, (73083/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [96, 16, 8, 113, 11, 107, 74], ⟨269, true, (1137/8000)⟩⟩, ⟨.polynomial 84, [83, 14, 78, 106, 82, 105, 72], ⟨479, true, (93303/1000000)⟩⟩, ⟨.polynomial 67, [78, 99, 3, 35, 79, 14, 66], ⟨178, true, (125299/1000000)⟩⟩, ⟨.polynomial 68, [95, 97, 13, 102, 92, 15, 64], ⟨346, true, (150489/1000000)⟩⟩, ⟨.polynomial 22, [109, 23, 89, 40, 108, 96, 63], ⟨47, true, (6907/50000)⟩⟩, ⟨.polynomial 25, [11, 87, 109, 102, 25, 91, 77], ⟨257, true, (56107/500000)⟩⟩, ⟨.polynomial 26, [114, 88, 110, 98, 23, 92, 78], ⟨357, true, (49087/250000)⟩⟩, ⟨.polynomial 69, [119, 33, 25, 103, 117, 17, 68], ⟨46, true, (39797/200000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (39797/200000)⟩, ⟨357, true, (49087/250000)⟩, ⟨257, true, (56107/500000)⟩, ⟨47, true, (6907/50000)⟩, ⟨346, true, (150489/1000000)⟩, ⟨178, true, (125299/1000000)⟩, ⟨479, true, (93303/1000000)⟩, ⟨269, true, (1137/8000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 79, [20, 32, 15, 2, 45, 93, 72], ⟨578, true, (14483/100000)⟩⟩, ⟨.polynomial 70, [100, 39, 12, 98, 115, 19, 83], ⟨168, true, (100077/500000)⟩⟩, ⟨.polynomial 71, [101, 38, 13, 97, 116, 18, 84], ⟨689, true, (186109/1000000)⟩⟩, ⟨.polynomial 31, [119, 88, 25, 51, 47, 35, 70], ⟨79, true, (83129/500000)⟩⟩, ⟨.polynomial 72, [120, 88, 65, 0, 118, 36, 82], ⟨379, true, (12193/100000)⟩⟩, ⟨.polynomial 32, [110, 89, 51, 11, 25, 90, 70], ⟨279, true, (169261/1000000)⟩⟩, ⟨.polynomial 34, [121, 6, 10], ⟨34, true, (221237/500000)⟩⟩, ⟨.polynomial 37, [10, 38, 97], ⟨14, true, (416977/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (416977/1000000)⟩, ⟨34, true, (221237/500000)⟩, ⟨279, true, (169261/1000000)⟩, ⟨379, true, (12193/100000)⟩, ⟨79, true, (83129/500000)⟩, ⟨689, true, (186109/1000000)⟩, ⟨168, true, (100077/500000)⟩, ⟨578, true, (14483/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨14, true, (416977/1000000)⟩, ⟨34, true, (221237/500000)⟩, ⟨279, true, (169261/1000000)⟩, ⟨379, true, (12193/100000)⟩, ⟨79, true, (83129/500000)⟩, ⟨689, true, (186109/1000000)⟩, ⟨168, true, (100077/500000)⟩, ⟨578, true, (14483/100000)⟩, ⟨46, true, (39797/200000)⟩, ⟨357, true, (49087/250000)⟩, ⟨257, true, (56107/500000)⟩, ⟨47, true, (6907/50000)⟩, ⟨346, true, (150489/1000000)⟩, ⟨178, true, (125299/1000000)⟩, ⟨479, true, (93303/1000000)⟩, ⟨269, true, (1137/8000)⟩, ⟨126, true, (152387/1000000)⟩, ⟨189, true, (112011/1000000)⟩, ⟨139, true, (129891/1000000)⟩, ⟨138, true, (224313/1000000)⟩, ⟨24, true, (44407/200000)⟩, ⟨25, true, (36103/200000)⟩, ⟨146, true, (87987/200000)⟩, ⟨248, true, (44907/125000)⟩, ⟨15, true, (371837/1000000)⟩, ⟨39, true, (71889/200000)⟩, ⟨37, true, (91443/250000)⟩, ⟨137, true, (2041/10000)⟩, ⟨27, true, (28069/200000)⟩, ⟨17, true, (185837/1000000)⟩, ⟨579, true, (65369/500000)⟩, ⟨478, true, (35883/200000)⟩, ⟨456, true, (133067/1000000)⟩, ⟨347, true, (3651/15625)⟩, ⟨356, true, (78263/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨158, false, (40589017141/50000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 28, 30, 32, 33, 35, 36, 39, 40, 41, 43, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [11, 4, 14], ⟨49, true, (397701/1000000)⟩⟩, ⟨.polynomial 42, [17, 76, 7], ⟨128, true, (445541/1000000)⟩⟩, ⟨.polynomial 43, [77, 17, 7], ⟨289, true, (210617/500000)⟩⟩, ⟨.polynomial 80, [36, 6, 17], ⟨349, true, (448897/1000000)⟩⟩, ⟨.polynomial 44, [13, 7, 34], ⟨359, true, (56127/125000)⟩⟩, ⟨.polynomial 45, [68, 36, 18], ⟨148, true, (198857/500000)⟩⟩, ⟨.polynomial 46, [37, 20, 64], ⟨489, true, (182859/500000)⟩⟩, ⟨.polynomial 74, [31], ⟨13, true, (371837/1000000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (371837/1000000)⟩, ⟨489, true, (182859/500000)⟩, ⟨148, true, (198857/500000)⟩, ⟨359, true, (56127/125000)⟩, ⟨349, true, (448897/1000000)⟩, ⟨289, true, (210617/500000)⟩, ⟨128, true, (445541/1000000)⟩, ⟨49, true, (397701/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 83, 90, 100, 12, 10, 66], ⟨679, true, (122693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 78, 91, 97, 92, 27, 26], ⟨169, true, (104007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 71, 39, 95, 30, 89, 88], ⟨247, true, (235531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 72, 40, 96, 19, 43, 33], ⟨467, true, (185837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [63, 42, 16, 97, 13, 86, 8], ⟨347, true, (5873/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 25, 90, 94, 106, 5, 13], ⟨16, true, (89281/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 26, 91, 95, 42, 40, 25], ⟨67, true, (42739/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [64, 27, 92, 96, 105, 40, 14], ⟨69, true, (174067/1000000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (174067/1000000)⟩, ⟨67, true, (42739/250000)⟩, ⟨16, true, (89281/500000)⟩, ⟨347, true, (5873/25000)⟩, ⟨467, true, (185837/1000000)⟩, ⟨247, true, (235531/1000000)⟩, ⟨169, true, (104007/1000000)⟩, ⟨679, true, (122693/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [64, 86, 32, 97, 95, 90, 83], ⟨456, true, (133069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 87, 33, 98, 40, 89, 11], ⟨468, true, (2716/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [63, 48, 20, 28, 41, 83, 11], ⟨478, true, (180219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 82, 46, 6, 14, 83, 79], ⟨579, true, (130853/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 0, 23, 29, 12, 44, 103], ⟨17, true, (186983/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 79, 35, 2, 43, 27, 11], ⟨167, true, (40837/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 35, 29, 83, 56, 92, 91], ⟨367, true, (20561/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [59, 81, 3, 30, 44, 114, 113], ⟨27, true, (70261/500000)⟩⟩]
def state40 : List Endpoint := [⟨27, true, (70261/500000)⟩, ⟨367, true, (20561/200000)⟩, ⟨167, true, (40837/250000)⟩, ⟨17, true, (186983/1000000)⟩, ⟨579, true, (130853/1000000)⟩, ⟨478, true, (180219/1000000)⟩, ⟨468, true, (2716/15625)⟩, ⟨456, true, (133069/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨27, true, (70261/500000)⟩, ⟨367, true, (20561/200000)⟩, ⟨167, true, (40837/250000)⟩, ⟨17, true, (186983/1000000)⟩, ⟨579, true, (130853/1000000)⟩, ⟨478, true, (180219/1000000)⟩, ⟨468, true, (2716/15625)⟩, ⟨456, true, (133069/1000000)⟩, ⟨69, true, (174067/1000000)⟩, ⟨67, true, (42739/250000)⟩, ⟨16, true, (89281/500000)⟩, ⟨347, true, (5873/25000)⟩, ⟨467, true, (185837/1000000)⟩, ⟨247, true, (235531/1000000)⟩, ⟨679, true, (122693/1000000)⟩, ⟨13, true, (371837/1000000)⟩, ⟨289, true, (210617/500000)⟩, ⟨128, true, (445541/1000000)⟩, ⟨279, true, (169261/1000000)⟩, ⟨379, true, (12193/100000)⟩, ⟨79, true, (83129/500000)⟩, ⟨578, true, (14483/100000)⟩, ⟨47, true, (6907/50000)⟩, ⟨178, true, (125299/1000000)⟩, ⟨479, true, (93303/1000000)⟩, ⟨139, true, (129891/1000000)⟩, ⟨138, true, (224313/1000000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (344127937443/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 22, 26, 27, 28, 31, 35, 37, 38, 42, 43, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [28, 49, 4, 21, 62, 26, 25], ⟨137, true, (204949/1000000)⟩⟩, ⟨.polynomial 49, [16, 47], ⟨18, true, (276887/1000000)⟩⟩, ⟨.polynomial 75, [81, 11, 3], ⟨37, true, (366761/1000000)⟩⟩, ⟨.polynomial 0, [82, 11, 62], ⟨39, true, (360067/1000000)⟩⟩, ⟨.polynomial 51, [26, 7, 58], ⟨14, true, (418123/1000000)⟩⟩, ⟨.polynomial 52, [81, 8, 57], ⟨15, true, (372983/1000000)⟩⟩, ⟨.polynomial 83, [82, 26, 10], ⟨59, true, (390111/1000000)⟩⟩, ⟨.polynomial 53, [75, 73, 13], ⟨248, true, (22489/62500)⟩⟩]
def state41 : List Endpoint := [⟨248, true, (22489/62500)⟩, ⟨59, true, (390111/1000000)⟩, ⟨15, true, (372983/1000000)⟩, ⟨14, true, (418123/1000000)⟩, ⟨39, true, (360067/1000000)⟩, ⟨37, true, (366761/1000000)⟩, ⟨18, true, (276887/1000000)⟩, ⟨137, true, (204949/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [21, 26, 32], ⟨249, true, (99619/200000)⟩⟩, ⟨.polynomial 59, [63, 21, 11], ⟨146, true, (88437/200000)⟩⟩, ⟨.polynomial 60, [64, 15, 33], ⟨148, true, (199259/500000)⟩⟩, ⟨.polynomial 61, [23, 35, 25], ⟨469, true, (401833/1000000)⟩⟩, ⟨.polynomial 62, [17, 36, 61], ⟨489, true, (183261/500000)⟩⟩, ⟨.polynomial 81, [97, 88, 95, 7, 54], ⟨25, true, (9047/50000)⟩⟩, ⟨.polynomial 3, [98, 6, 96, 83, 48], ⟨24, true, (222099/1000000)⟩⟩, ⟨.polynomial 6, [30, 78, 93, 79, 62], ⟨138, true, (224637/1000000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (224637/1000000)⟩, ⟨24, true, (222099/1000000)⟩, ⟨25, true, (9047/50000)⟩, ⟨489, true, (183261/500000)⟩, ⟨469, true, (401833/1000000)⟩, ⟨148, true, (199259/500000)⟩, ⟨146, true, (88437/200000)⟩, ⟨249, true, (99619/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [1, 5, 11, 8, 54], ⟨48, true, (136439/500000)⟩⟩, ⟨.polynomial 10, [32, 68, 91, 79, 61], ⟨139, true, (130297/1000000)⟩⟩, ⟨.polynomial 82, [35, 68, 85, 41, 53], ⟨189, true, (141/1250)⟩⟩, ⟨.polynomial 11, [88, 98, 9, 104, 87, 34, 66], ⟨126, true, (76483/500000)⟩⟩, ⟨.polynomial 66, [88, 16, 8, 105, 11, 99, 67], ⟨269, true, (71289/500000)⟩⟩, ⟨.polynomial 84, [75, 14, 71, 98, 74, 97, 65], ⟨479, true, (23401/250000)⟩⟩, ⟨.polynomial 67, [71, 91, 3, 35, 72, 14, 59], ⟨178, true, (62787/500000)⟩⟩, ⟨.polynomial 68, [87, 89, 13, 94, 84, 15, 57], ⟨346, true, (75403/500000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (75403/500000)⟩, ⟨178, true, (62787/500000)⟩, ⟨479, true, (23401/250000)⟩, ⟨269, true, (71289/500000)⟩, ⟨126, true, (76483/500000)⟩, ⟨189, true, (141/1250)⟩, ⟨139, true, (130297/1000000)⟩, ⟨48, true, (136439/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 22, [101, 23, 81, 39, 100, 88, 56], ⟨47, true, (69309/500000)⟩⟩, ⟨.polynomial 25, [11, 79, 101, 94, 25, 83, 70], ⟨257, true, (14037/125000)⟩⟩, ⟨.polynomial 26, [106, 80, 102, 90, 23, 84, 71], ⟨357, true, (196513/1000000)⟩⟩, ⟨.polynomial 85, [107, 16, 54, 22, 105, 85, 60], ⟨58, true, (172223/500000)⟩⟩, ⟨.polynomial 69, [112, 34, 26, 96, 110, 18, 62], ⟨46, true, (200049/1000000)⟩⟩, ⟨.polynomial 79, [21, 33, 16, 3, 45, 86, 66], ⟨578, true, (72699/500000)⟩⟩, ⟨.polynomial 70, [93, 40, 13, 91, 108, 20, 77], ⟨168, true, (201193/1000000)⟩⟩, ⟨.polynomial 71, [94, 39, 14, 90, 109, 19, 78], ⟨689, true, (93493/500000)⟩⟩]
def state44 : List Endpoint := [⟨689, true, (93493/500000)⟩, ⟨168, true, (201193/1000000)⟩, ⟨578, true, (72699/500000)⟩, ⟨46, true, (200049/1000000)⟩, ⟨58, true, (172223/500000)⟩, ⟨357, true, (196513/1000000)⟩, ⟨257, true, (14037/125000)⟩, ⟨47, true, (69309/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 31, [112, 82, 26, 51, 47, 36, 64], ⟨79, true, (83527/500000)⟩⟩, ⟨.polynomial 72, [113, 82, 60, 0, 111, 37, 76], ⟨379, true, (7629/62500)⟩⟩, ⟨.polynomial 32, [103, 83, 51, 12, 26, 84, 64], ⟨279, true, (169947/1000000)⟩⟩, ⟨.polynomial 34, [114, 6, 11], ⟨34, true, (88771/200000)⟩⟩, ⟨.polynomial 37, [11, 39, 90], ⟨14, true, (418601/1000000)⟩⟩, ⟨.polynomial 38, [12, 4, 15], ⟨49, true, (99819/250000)⟩⟩, ⟨.polynomial 42, [18, 104, 7], ⟨128, true, (447159/1000000)⟩⟩, ⟨.polynomial 43, [105, 18, 7], ⟨289, true, (105641/250000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (105641/250000)⟩, ⟨128, true, (447159/1000000)⟩, ⟨49, true, (99819/250000)⟩, ⟨14, true, (418601/1000000)⟩, ⟨34, true, (88771/200000)⟩, ⟨279, true, (169947/1000000)⟩, ⟨379, true, (7629/62500)⟩, ⟨79, true, (83527/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨289, true, (105641/250000)⟩, ⟨128, true, (447159/1000000)⟩, ⟨49, true, (99819/250000)⟩, ⟨14, true, (418601/1000000)⟩, ⟨34, true, (88771/200000)⟩, ⟨279, true, (169947/1000000)⟩, ⟨379, true, (7629/62500)⟩, ⟨79, true, (83527/500000)⟩, ⟨168, true, (201193/1000000)⟩, ⟨578, true, (72699/500000)⟩, ⟨46, true, (200049/1000000)⟩, ⟨58, true, (172223/500000)⟩, ⟨357, true, (196513/1000000)⟩, ⟨257, true, (14037/125000)⟩, ⟨47, true, (69309/500000)⟩, ⟨346, true, (75403/500000)⟩, ⟨178, true, (62787/500000)⟩, ⟨479, true, (23401/250000)⟩, ⟨126, true, (76483/500000)⟩, ⟨189, true, (141/1250)⟩, ⟨139, true, (130297/1000000)⟩, ⟨138, true, (224637/1000000)⟩, ⟨24, true, (222099/1000000)⟩, ⟨25, true, (9047/50000)⟩, ⟨146, true, (88437/200000)⟩, ⟨248, true, (22489/62500)⟩, ⟨15, true, (372983/1000000)⟩, ⟨39, true, (360067/1000000)⟩, ⟨37, true, (366761/1000000)⟩, ⟨137, true, (204949/1000000)⟩, ⟨27, true, (70261/500000)⟩, ⟨17, true, (186983/1000000)⟩, ⟨579, true, (130853/1000000)⟩, ⟨478, true, (180219/1000000)⟩, ⟨456, true, (133069/1000000)⟩, ⟨347, true, (5873/25000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨28, false, (468294324687/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 30, 32, 34, 36, 37, 39, 40, 43, 44, 45, 47, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 80, [35, 6, 17], ⟨349, true, (112647/250000)⟩⟩, ⟨.polynomial 44, [13, 7, 33], ⟨359, true, (44943/100000)⟩⟩, ⟨.polynomial 45, [65, 35, 18], ⟨148, true, (398793/1000000)⟩⟩, ⟨.polynomial 46, [36, 20, 61], ⟨489, true, (366823/1000000)⟩⟩, ⟨.polynomial 74, [30], ⟨13, true, (372983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [62, 80, 87, 96, 12, 10, 63], ⟨679, true, (122987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [61, 75, 88, 93, 89, 26, 25], ⟨169, true, (52121/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 68, 38, 91, 29, 86, 85], ⟨247, true, (11777/50000)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (11777/50000)⟩, ⟨169, true, (52121/500000)⟩, ⟨679, true, (122987/1000000)⟩, ⟨13, true, (372983/1000000)⟩, ⟨489, true, (366823/1000000)⟩, ⟨148, true, (398793/1000000)⟩, ⟨359, true, (44943/100000)⟩, ⟨349, true, (112647/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 69, 39, 92, 18, 42, 32], ⟨467, true, (46577/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [60, 41, 16, 93, 13, 83, 8], ⟨347, true, (23549/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 25, 87, 91, 102, 5, 13], ⟨16, true, (35791/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 26, 88, 92, 41, 39, 25], ⟨67, true, (85719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [61, 27, 89, 93, 101, 39, 14], ⟨69, true, (174379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [61, 83, 31, 94, 92, 87, 80], ⟨456, true, (13307/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 84, 32, 95, 39, 86, 11], ⟨468, true, (87029/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [60, 47, 20, 28, 40, 80, 11], ⟨478, true, (90277/500000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (90277/500000)⟩, ⟨468, true, (87029/500000)⟩, ⟨456, true, (13307/100000)⟩, ⟨69, true, (174379/1000000)⟩, ⟨67, true, (85719/500000)⟩, ⟨16, true, (35791/200000)⟩, ⟨347, true, (23549/100000)⟩, ⟨467, true, (46577/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 79, 45, 6, 14, 80, 76], ⟨579, true, (130897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 0, 23, 29, 12, 43, 100], ⟨17, true, (37487/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [57, 34, 2, 81, 33, 88, 87], ⟨367, true, (51427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [57, 77, 36, 3, 43, 27, 12], ⟨167, true, (164013/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [57, 78, 3, 29, 43, 110, 109], ⟨27, true, (140591/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 79, 4, 30, 92, 42, 41], ⟨137, true, (205291/1000000)⟩⟩, ⟨.polynomial 75, [109, 10, 3], ⟨37, true, (91823/250000)⟩⟩, ⟨.polynomial 0, [110, 10, 91], ⟨39, true, (360379/1000000)⟩⟩]
def state48 : List Endpoint := [⟨39, true, (360379/1000000)⟩, ⟨37, true, (91823/250000)⟩, ⟨137, true, (205291/1000000)⟩, ⟨27, true, (140591/1000000)⟩, ⟨167, true, (164013/1000000)⟩, ⟨367, true, (51427/500000)⟩, ⟨17, true, (37487/200000)⟩, ⟨579, true, (130897/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨39, true, (360379/1000000)⟩, ⟨37, true, (91823/250000)⟩, ⟨137, true, (205291/1000000)⟩, ⟨27, true, (140591/1000000)⟩, ⟨167, true, (164013/1000000)⟩, ⟨17, true, (37487/200000)⟩, ⟨579, true, (130897/1000000)⟩, ⟨478, true, (90277/500000)⟩, ⟨468, true, (87029/500000)⟩, ⟨456, true, (13307/100000)⟩, ⟨69, true, (174379/1000000)⟩, ⟨16, true, (35791/200000)⟩, ⟨347, true, (23549/100000)⟩, ⟨467, true, (46577/250000)⟩, ⟨247, true, (11777/50000)⟩, ⟨679, true, (122987/1000000)⟩, ⟨13, true, (372983/1000000)⟩, ⟨289, true, (105641/250000)⟩, ⟨128, true, (447159/1000000)⟩, ⟨279, true, (169947/1000000)⟩, ⟨379, true, (7629/62500)⟩, ⟨79, true, (83527/500000)⟩, ⟨58, true, (172223/500000)⟩, ⟨47, true, (69309/500000)⟩, ⟨178, true, (62787/500000)⟩, ⟨479, true, (23401/250000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 24, 25, 29, 30, 31, 35, 38, 40, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [23, 5, 52], ⟨14, true, (419053/1000000)⟩⟩, ⟨.polynomial 52, [74, 6, 51], ⟨15, true, (74687/200000)⟩⟩, ⟨.polynomial 83, [75, 23, 8], ⟨59, true, (390951/1000000)⟩⟩, ⟨.polynomial 53, [69, 67, 11], ⟨248, true, (180029/500000)⟩⟩, ⟨.polynomial 54, [18, 23, 29], ⟨249, true, (499091/1000000)⟩⟩, ⟨.polynomial 59, [57, 18, 9], ⟨146, true, (443321/1000000)⟩⟩, ⟨.polynomial 60, [58, 13, 30], ⟨148, true, (49891/125000)⟩⟩, ⟨.polynomial 61, [20, 32, 22], ⟨469, true, (402899/1000000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (402899/1000000)⟩, ⟨148, true, (49891/125000)⟩, ⟨146, true, (443321/1000000)⟩, ⟨249, true, (499091/1000000)⟩, ⟨248, true, (180029/500000)⟩, ⟨59, true, (390951/1000000)⟩, ⟨15, true, (74687/200000)⟩, ⟨14, true, (419053/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 62, [15, 33, 55], ⟨489, true, (183579/500000)⟩⟩, ⟨.polynomial 81, [89, 31, 88, 7, 49], ⟨25, true, (181147/1000000)⟩⟩, ⟨.polynomial 3, [90, 6, 89, 77, 43], ⟨24, true, (1777/8000)⟩⟩, ⟨.polynomial 6, [27, 72, 86, 73, 57], ⟨138, true, (224767/1000000)⟩⟩, ⟨.polynomial 63, [1, 5, 11, 8, 49], ⟨48, true, (136769/500000)⟩⟩, ⟨.polynomial 78, [29, 6, 12, 1, 45], ⟨18, true, (138943/500000)⟩⟩, ⟨.polynomial 10, [30, 63, 86, 74, 57], ⟨139, true, (130459/1000000)⟩⟩, ⟨.polynomial 82, [33, 63, 80, 39, 49], ⟨189, true, (56587/500000)⟩⟩]
def state50 : List Endpoint := [⟨189, true, (56587/500000)⟩, ⟨139, true, (130459/1000000)⟩, ⟨18, true, (138943/500000)⟩, ⟨48, true, (136769/500000)⟩, ⟨138, true, (224767/1000000)⟩, ⟨24, true, (1777/8000)⟩, ⟨25, true, (181147/1000000)⟩, ⟨489, true, (183579/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 11, [83, 92, 10, 97, 82, 32, 62], ⟨126, true, (19153/125000)⟩⟩, ⟨.polynomial 66, [83, 17, 9, 98, 12, 93, 63], ⟨269, true, (71423/500000)⟩⟩, ⟨.polynomial 84, [70, 15, 66, 92, 69, 91, 61], ⟨479, true, (93723/1000000)⟩⟩, ⟨.polynomial 67, [66, 86, 3, 33, 67, 15, 55], ⟨178, true, (1257/10000)⟩⟩, ⟨.polynomial 68, [82, 84, 14, 89, 79, 16, 53], ⟨346, true, (1887/12500)⟩⟩, ⟨.polynomial 22, [95, 23, 76, 37, 94, 83, 52], ⟨47, true, (13881/100000)⟩⟩, ⟨.polynomial 25, [12, 74, 95, 89, 25, 78, 66], ⟨257, true, (112333/1000000)⟩⟩, ⟨.polynomial 26, [100, 75, 96, 85, 24, 79, 67], ⟨357, true, (196601/1000000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (196601/1000000)⟩, ⟨257, true, (112333/1000000)⟩, ⟨47, true, (13881/100000)⟩, ⟨346, true, (1887/12500)⟩, ⟨178, true, (1257/10000)⟩, ⟨479, true, (93723/1000000)⟩, ⟨269, true, (71423/500000)⟩, ⟨126, true, (19153/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 85, [101, 17, 50, 23, 99, 80, 56], ⟨58, true, (344947/1000000)⟩⟩, ⟨.polynomial 69, [105, 33, 11, 91, 104, 19, 58], ⟨46, true, (200571/1000000)⟩⟩, ⟨.polynomial 79, [22, 32, 17, 3, 43, 81, 62], ⟨578, true, (145689/1000000)⟩⟩, ⟨.polynomial 70, [88, 38, 14, 86, 102, 21, 73], ⟨168, true, (100849/500000)⟩⟩, ⟨.polynomial 71, [89, 38, 15, 85, 103, 20, 74], ⟨689, true, (93729/500000)⟩⟩, ⟨.polynomial 31, [106, 77, 27, 49, 45, 35, 60], ⟨79, true, (33473/200000)⟩⟩, ⟨.polynomial 72, [107, 77, 56, 0, 105, 36, 72], ⟨379, true, (30529/250000)⟩⟩, ⟨.polynomial 32, [98, 78, 49, 12, 27, 79, 60], ⟨279, true, (85127/500000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (85127/500000)⟩, ⟨379, true, (30529/250000)⟩, ⟨79, true, (33473/200000)⟩, ⟨689, true, (93729/500000)⟩, ⟨168, true, (100849/500000)⟩, ⟨578, true, (145689/1000000)⟩, ⟨46, true, (200571/1000000)⟩, ⟨58, true, (344947/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 34, [108, 6, 11], ⟨34, true, (444531/1000000)⟩⟩, ⟨.polynomial 37, [11, 38, 85], ⟨14, true, (83849/200000)⟩⟩, ⟨.polynomial 42, [17, 98, 6], ⟨128, true, (223961/500000)⟩⟩, ⟨.polynomial 43, [99, 17, 6], ⟨289, true, (52913/125000)⟩⟩, ⟨.polynomial 80, [48, 5, 17], ⟨349, true, (451329/1000000)⟩⟩, ⟨.polynomial 44, [13, 6, 43], ⟨359, true, (224807/500000)⟩⟩, ⟨.polynomial 45, [90, 45, 18], ⟨148, true, (199627/500000)⟩⟩, ⟨.polynomial 46, [46, 20, 86], ⟨489, true, (367277/1000000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (367277/1000000)⟩, ⟨148, true, (199627/500000)⟩, ⟨359, true, (224807/500000)⟩, ⟨349, true, (451329/1000000)⟩, ⟨289, true, (52913/125000)⟩, ⟨128, true, (223961/500000)⟩, ⟨14, true, (83849/200000)⟩, ⟨34, true, (444531/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [38], ⟨13, true, (74687/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [86, 99, 112, 117, 113, 26, 25], ⟨169, true, (26087/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [85, 92, 47, 115, 31, 110, 109], ⟨247, true, (29443/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [86, 93, 48, 116, 17, 52, 37], ⟨467, true, (186543/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [85, 50, 14, 117, 11, 107, 7], ⟨347, true, (235751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [84, 24, 111, 115, 125, 4, 11], ⟨16, true, (179111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [85, 25, 112, 116, 49, 47, 24], ⟨67, true, (3433/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [85, 106, 30, 117, 115, 110, 103], ⟨456, true, (133071/1000000)⟩⟩]
def state54 : List Endpoint := [⟨456, true, (133071/1000000)⟩, ⟨67, true, (3433/20000)⟩, ⟨16, true, (179111/1000000)⟩, ⟨347, true, (235751/1000000)⟩, ⟨467, true, (186543/1000000)⟩, ⟨247, true, (29443/125000)⟩, ⟨169, true, (26087/250000)⟩, ⟨13, true, (74687/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨456, true, (133071/1000000)⟩, ⟨67, true, (3433/20000)⟩, ⟨16, true, (179111/1000000)⟩, ⟨347, true, (235751/1000000)⟩, ⟨467, true, (186543/1000000)⟩, ⟨247, true, (29443/125000)⟩, ⟨169, true, (26087/250000)⟩, ⟨13, true, (74687/200000)⟩, ⟨489, true, (367277/1000000)⟩, ⟨148, true, (199627/500000)⟩, ⟨359, true, (224807/500000)⟩, ⟨289, true, (52913/125000)⟩, ⟨128, true, (223961/500000)⟩, ⟨279, true, (85127/500000)⟩, ⟨379, true, (30529/250000)⟩, ⟨79, true, (33473/200000)⟩, ⟨168, true, (100849/500000)⟩, ⟨578, true, (145689/1000000)⟩, ⟨58, true, (344947/1000000)⟩, ⟨357, true, (196601/1000000)⟩, ⟨257, true, (112333/1000000)⟩, ⟨47, true, (13881/100000)⟩, ⟨346, true, (1887/12500)⟩, ⟨178, true, (1257/10000)⟩, ⟨479, true, (93723/1000000)⟩, ⟨126, true, (19153/125000)⟩, ⟨139, true, (130459/1000000)⟩, ⟨138, true, (224767/1000000)⟩, ⟨25, true, (181147/1000000)⟩, ⟨146, true, (443321/1000000)⟩, ⟨248, true, (180029/500000)⟩, ⟨15, true, (74687/200000)⟩, ⟨137, true, (205291/1000000)⟩, ⟨579, true, (130897/1000000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 33, 36, 38, 42, 44, 46, 50, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 66, 25, 77, 30, 68, 9], ⟨468, true, (43539/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [44, 34, 14, 21, 31, 63, 9], ⟨478, true, (45173/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [42, 62, 34, 5, 12, 63, 59], ⟨579, true, (130917/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 0, 17, 22, 10, 34, 82], ⟨17, true, (37523/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [41, 27, 2, 64, 26, 70, 69], ⟨367, true, (10289/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [41, 60, 29, 3, 34, 21, 11], ⟨167, true, (164333/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [41, 61, 3, 23, 34, 92, 91], ⟨27, true, (9/64)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 62, 4, 24, 74, 34, 33], ⟨137, true, (205427/1000000)⟩⟩]
def state55 : List Endpoint := [⟨137, true, (205427/1000000)⟩, ⟨27, true, (9/64)⟩, ⟨167, true, (164333/1000000)⟩, ⟨367, true, (10289/100000)⟩, ⟨17, true, (37523/200000)⟩, ⟨579, true, (130917/1000000)⟩, ⟨478, true, (45173/250000)⟩, ⟨468, true, (43539/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 75, [91, 9, 3], ⟨37, true, (18377/50000)⟩⟩, ⟨.polynomial 51, [30, 5, 69], ⟨14, true, (16777/40000)⟩⟩, ⟨.polynomial 52, [90, 6, 68], ⟨15, true, (74723/200000)⟩⟩, ⟨.polynomial 83, [91, 26, 8], ⟨59, true, (195641/500000)⟩⟩, ⟨.polynomial 53, [85, 83, 11], ⟨248, true, (90039/250000)⟩⟩, ⟨.polynomial 59, [73, 17, 7], ⟨146, true, (110969/250000)⟩⟩, ⟨.polynomial 60, [74, 12, 37], ⟨148, true, (12481/31250)⟩⟩, ⟨.polynomial 62, [13, 39, 70], ⟨489, true, (73483/200000)⟩⟩]
def state56 : List Endpoint := [⟨489, true, (73483/200000)⟩, ⟨148, true, (12481/31250)⟩, ⟨146, true, (110969/250000)⟩, ⟨248, true, (90039/250000)⟩, ⟨59, true, (195641/500000)⟩, ⟨15, true, (74723/200000)⟩, ⟨14, true, (16777/40000)⟩, ⟨37, true, (18377/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 81, [103, 34, 102, 5, 64], ⟨25, true, (45319/250000)⟩⟩, ⟨.polynomial 3, [104, 4, 103, 91, 58], ⟨24, true, (27767/125000)⟩⟩, ⟨.polynomial 6, [25, 86, 100, 87, 72], ⟨138, true, (112409/500000)⟩⟩, ⟨.polynomial 63, [1, 4, 9, 6, 64], ⟨48, true, (27381/100000)⟩⟩, ⟨.polynomial 78, [27, 5, 10, 1, 60], ⟨18, true, (11133/40000)⟩⟩, ⟨.polynomial 10, [28, 78, 100, 88, 72], ⟨139, true, (130523/1000000)⟩⟩, ⟨.polynomial 82, [34, 78, 94, 45, 64], ⟨189, true, (2267/20000)⟩⟩, ⟨.polynomial 11, [97, 106, 9, 111, 96, 30, 77], ⟨126, true, (76669/500000)⟩⟩]
def state57 : List Endpoint := [⟨126, true, (76669/500000)⟩, ⟨189, true, (2267/20000)⟩, ⟨139, true, (130523/1000000)⟩, ⟨18, true, (11133/40000)⟩, ⟨48, true, (27381/100000)⟩, ⟨138, true, (112409/500000)⟩, ⟨24, true, (27767/125000)⟩, ⟨25, true, (45319/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 84, [84, 12, 80, 105, 83, 104, 75], ⟨479, true, (9377/100000)⟩⟩, ⟨.polynomial 67, [80, 99, 2, 30, 81, 12, 69], ⟨178, true, (125759/1000000)⟩⟩, ⟨.polynomial 68, [95, 97, 12, 102, 92, 13, 67], ⟨346, true, (75517/500000)⟩⟩, ⟨.polynomial 22, [108, 19, 90, 34, 107, 96, 66], ⟨47, true, (69443/500000)⟩⟩, ⟨.polynomial 25, [11, 88, 108, 102, 21, 92, 80], ⟨257, true, (22471/200000)⟩⟩, ⟨.polynomial 26, [113, 89, 109, 98, 20, 93, 81], ⟨357, true, (98321/500000)⟩⟩, ⟨.polynomial 85, [114, 15, 64, 20, 112, 94, 70], ⟨58, true, (8629/25000)⟩⟩, ⟨.polynomial 69, [118, 30, 10, 104, 117, 17, 72], ⟨46, true, (200819/1000000)⟩⟩]
def state58 : List Endpoint := [⟨46, true, (200819/1000000)⟩, ⟨58, true, (8629/25000)⟩, ⟨357, true, (98321/500000)⟩, ⟨257, true, (22471/200000)⟩, ⟨47, true, (69443/500000)⟩, ⟨346, true, (75517/500000)⟩, ⟨178, true, (125759/1000000)⟩, ⟨479, true, (9377/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨46, true, (200819/1000000)⟩, ⟨58, true, (8629/25000)⟩, ⟨357, true, (98321/500000)⟩, ⟨257, true, (22471/200000)⟩, ⟨47, true, (69443/500000)⟩, ⟨346, true, (75517/500000)⟩, ⟨178, true, (125759/1000000)⟩, ⟨479, true, (9377/100000)⟩, ⟨126, true, (76669/500000)⟩, ⟨189, true, (2267/20000)⟩, ⟨139, true, (130523/1000000)⟩, ⟨48, true, (27381/100000)⟩, ⟨138, true, (112409/500000)⟩, ⟨24, true, (27767/125000)⟩, ⟨25, true, (45319/250000)⟩, ⟨489, true, (73483/200000)⟩, ⟨146, true, (110969/250000)⟩, ⟨248, true, (90039/250000)⟩, ⟨15, true, (74723/200000)⟩, ⟨37, true, (18377/50000)⟩, ⟨137, true, (205427/1000000)⟩, ⟨27, true, (9/64)⟩, ⟨17, true, (37523/200000)⟩, ⟨579, true, (130917/1000000)⟩, ⟨478, true, (45173/250000)⟩, ⟨456, true, (133071/1000000)⟩, ⟨16, true, (179111/1000000)⟩, ⟨347, true, (235751/1000000)⟩, ⟨13, true, (74687/200000)⟩, ⟨289, true, (52913/125000)⟩, ⟨128, true, (223961/500000)⟩, ⟨379, true, (30529/250000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨38, false, (94460443861/200000000000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨245, true, (17851459671/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 28, 29, 30, 32, 34, 35, 39, 43, 44, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 79, [17, 23, 15, 3, 29, 61, 42], ⟨578, true, (145833/1000000)⟩⟩, ⟨.polynomial 70, [67, 27, 12, 65, 81, 17, 53], ⟨168, true, (40387/200000)⟩⟩, ⟨.polynomial 31, [84, 56, 20, 33, 30, 25, 39], ⟨79, true, (167489/1000000)⟩⟩, ⟨.polynomial 72, [85, 56, 35, 0, 83, 26, 51], ⟨379, true, (61069/500000)⟩⟩, ⟨.polynomial 32, [76, 57, 34, 11, 21, 58, 39], ⟨279, true, (21299/125000)⟩⟩, ⟨.polynomial 34, [86, 5, 10], ⟨34, true, (444853/1000000)⟩⟩, ⟨.polynomial 37, [10, 28, 64], ⟨14, true, (419501/1000000)⟩⟩, ⟨.polynomial 42, [15, 76, 5], ⟨128, true, (448273/1000000)⟩⟩]
def state59 : List Endpoint := [⟨128, true, (448273/1000000)⟩, ⟨14, true, (419501/1000000)⟩, ⟨34, true, (444853/1000000)⟩, ⟨279, true, (21299/125000)⟩, ⟨379, true, (61069/500000)⟩, ⟨79, true, (167489/1000000)⟩, ⟨168, true, (40387/200000)⟩, ⟨578, true, (145833/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 80, [35, 4, 15], ⟨349, true, (451659/1000000)⟩⟩, ⟨.polynomial 44, [11, 5, 32], ⟨359, true, (449697/1000000)⟩⟩, ⟨.polynomial 45, [68, 34, 16], ⟨148, true, (399451/1000000)⟩⟩, ⟨.polynomial 46, [35, 18, 64], ⟨489, true, (183731/500000)⟩⟩, ⟨.polynomial 74, [30], ⟨13, true, (74723/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 76, 89, 94, 90, 23, 22], ⟨169, true, (20879/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 70, 36, 92, 27, 87, 86], ⟨247, true, (117773/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 71, 37, 93, 15, 40, 31], ⟨467, true, (93329/500000)⟩⟩]
def state60 : List Endpoint := [⟨467, true, (93329/500000)⟩, ⟨247, true, (117773/500000)⟩, ⟨169, true, (20879/200000)⟩, ⟨13, true, (74723/200000)⟩, ⟨489, true, (183731/500000)⟩, ⟨148, true, (399451/1000000)⟩, ⟨359, true, (449697/1000000)⟩, ⟨349, true, (451659/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [63, 39, 13, 94, 10, 84, 7], ⟨347, true, (235871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 22, 88, 92, 102, 4, 10], ⟨16, true, (44793/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 23, 89, 93, 39, 37, 22], ⟨67, true, (171741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [63, 83, 27, 94, 36, 85, 8], ⟨468, true, (87099/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [61, 43, 15, 23, 37, 80, 8], ⟨478, true, (11297/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 79, 41, 4, 11, 80, 76], ⟨579, true, (65463/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 0, 18, 24, 9, 40, 99], ⟨17, true, (187687/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [58, 29, 2, 81, 28, 87, 86], ⟨367, true, (25727/250000)⟩⟩]
def state61 : List Endpoint := [⟨367, true, (25727/250000)⟩, ⟨17, true, (187687/1000000)⟩, ⟨579, true, (65463/500000)⟩, ⟨478, true, (11297/62500)⟩, ⟨468, true, (87099/500000)⟩, ⟨67, true, (171741/1000000)⟩, ⟨16, true, (44793/250000)⟩, ⟨347, true, (235871/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨367, true, (25727/250000)⟩, ⟨17, true, (187687/1000000)⟩, ⟨579, true, (65463/500000)⟩, ⟨478, true, (11297/62500)⟩, ⟨468, true, (87099/500000)⟩, ⟨67, true, (171741/1000000)⟩, ⟨16, true, (44793/250000)⟩, ⟨347, true, (235871/1000000)⟩, ⟨467, true, (93329/500000)⟩, ⟨247, true, (117773/500000)⟩, ⟨169, true, (20879/200000)⟩, ⟨13, true, (74723/200000)⟩, ⟨128, true, (448273/1000000)⟩, ⟨379, true, (61069/500000)⟩, ⟨79, true, (167489/1000000)⟩, ⟨168, true, (40387/200000)⟩, ⟨578, true, (145833/1000000)⟩, ⟨58, true, (8629/25000)⟩, ⟨47, true, (69443/500000)⟩, ⟨178, true, (125759/1000000)⟩, ⟨479, true, (9377/100000)⟩, ⟨139, true, (130523/1000000)⟩, ⟨138, true, (112409/500000)⟩, ⟨25, true, (45319/250000)⟩, ⟨146, true, (110969/250000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨589, false, (683421331901/1000000000000)⟩, ⟨489, false, (677637052711/1000000000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨128, false, (206556247461/250000000000)⟩, ⟨127, false, (47063682639/100000000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨249, false, (876333/1000000)⟩, ⟨124, false, (54731633451/62500000000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨18, false, (375997/500000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (548616289941/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 20, 21, 22, 23, 25, 28, 30, 31, 34, 36, 38, 40, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [27, 45, 20, 3, 24, 15, 10], ⟨167, true, (164483/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [27, 46, 3, 17, 24, 76, 75], ⟨27, true, (28129/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [28, 47, 4, 18, 59, 24, 23], ⟨137, true, (205481/1000000)⟩⟩, ⟨.polynomial 75, [75, 8, 3], ⟨37, true, (367649/1000000)⟩⟩, ⟨.polynomial 51, [22, 5, 54], ⟨14, true, (419573/1000000)⟩⟩, ⟨.polynomial 52, [74, 6, 53], ⟨15, true, (373687/1000000)⟩⟩, ⟨.polynomial 83, [75, 20, 8], ⟨59, true, (78283/200000)⟩⟩, ⟨.polynomial 53, [70, 68, 11], ⟨248, true, (180099/500000)⟩⟩]
def state62 : List Endpoint := [⟨248, true, (180099/500000)⟩, ⟨59, true, (78283/200000)⟩, ⟨15, true, (373687/1000000)⟩, ⟨14, true, (419573/1000000)⟩, ⟨37, true, (367649/1000000)⟩, ⟨137, true, (205481/1000000)⟩, ⟨27, true, (28129/200000)⟩, ⟨167, true, (164483/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [58, 16, 7], ⟨146, true, (444141/1000000)⟩⟩, ⟨.polynomial 60, [59, 12, 28], ⟨148, true, (399511/1000000)⟩⟩, ⟨.polynomial 81, [86, 27, 85, 4, 49], ⟨25, true, (181329/1000000)⟩⟩, ⟨.polynomial 3, [87, 3, 86, 75, 43], ⟨24, true, (222141/1000000)⟩⟩, ⟨.polynomial 6, [23, 70, 83, 71, 56], ⟨138, true, (224839/1000000)⟩⟩, ⟨.polynomial 63, [1, 3, 8, 5, 49], ⟨48, true, (68481/250000)⟩⟩, ⟨.polynomial 78, [25, 4, 9, 1, 45], ⟨18, true, (139253/500000)⟩⟩, ⟨.polynomial 82, [27, 61, 77, 34, 48], ⟨189, true, (113431/1000000)⟩⟩]
def state63 : List Endpoint := [⟨189, true, (113431/1000000)⟩, ⟨18, true, (139253/500000)⟩, ⟨48, true, (68481/250000)⟩, ⟨138, true, (224839/1000000)⟩, ⟨24, true, (222141/1000000)⟩, ⟨25, true, (181329/1000000)⟩, ⟨148, true, (399511/1000000)⟩, ⟨146, true, (444141/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 11, [80, 88, 7, 93, 79, 27, 60], ⟨126, true, (153389/1000000)⟩⟩, ⟨.polynomial 84, [67, 10, 63, 87, 66, 86, 59], ⟨479, true, (93789/1000000)⟩⟩, ⟨.polynomial 67, [63, 82, 2, 27, 64, 10, 53], ⟨178, true, (25157/200000)⟩⟩, ⟨.polynomial 68, [78, 80, 10, 84, 75, 11, 51], ⟨346, true, (37767/250000)⟩⟩, ⟨.polynomial 22, [90, 17, 73, 31, 89, 79, 50], ⟨47, true, (34729/250000)⟩⟩, ⟨.polynomial 25, [10, 71, 90, 85, 19, 75, 64], ⟨257, true, (22473/200000)⟩⟩, ⟨.polynomial 26, [95, 72, 91, 81, 18, 76, 65], ⟨357, true, (196661/1000000)⟩⟩, ⟨.polynomial 69, [99, 27, 8, 86, 98, 14, 55], ⟨46, true, (100467/500000)⟩⟩]
def state64 : List Endpoint := [⟨46, true, (100467/500000)⟩, ⟨357, true, (196661/1000000)⟩, ⟨257, true, (22473/200000)⟩, ⟨47, true, (34729/250000)⟩, ⟨346, true, (37767/250000)⟩, ⟨178, true, (25157/200000)⟩, ⟨479, true, (93789/1000000)⟩, ⟨126, true, (153389/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨46, true, (100467/500000)⟩, ⟨357, true, (196661/1000000)⟩, ⟨257, true, (22473/200000)⟩, ⟨47, true, (34729/250000)⟩, ⟨346, true, (37767/250000)⟩, ⟨178, true, (25157/200000)⟩, ⟨479, true, (93789/1000000)⟩, ⟨126, true, (153389/1000000)⟩, ⟨48, true, (68481/250000)⟩, ⟨146, true, (444141/1000000)⟩, ⟨248, true, (180099/500000)⟩, ⟨15, true, (373687/1000000)⟩, ⟨37, true, (367649/1000000)⟩, ⟨137, true, (205481/1000000)⟩, ⟨27, true, (28129/200000)⟩, ⟨579, true, (65463/500000)⟩, ⟨478, true, (11297/62500)⟩, ⟨16, true, (44793/250000)⟩, ⟨347, true, (235871/1000000)⟩, ⟨13, true, (74723/200000)⟩, ⟨128, true, (448273/1000000)⟩, ⟨379, true, (61069/500000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨134, false, (54666507159/62500000000)⟩, ⟨259, false, (374989/500000)⟩, ⟨123, false, (328489239033/500000000000)⟩, ⟨234, false, (65521452981/100000000000)⟩, ⟨59, false, (328489239033/500000000000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨34, false, (6574892497/8000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨345, true, (25271/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 10, 15, 16, 18, 20, 21, 22, 26, 27, 30, 31, 35, 36, 37, 49, 52, 53, 54, 55, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 101] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 70, [46, 17, 8, 45, 57, 9, 34], ⟨168, true, (40409/200000)⟩⟩, ⟨.polynomial 31, [60, 37, 12, 22, 20, 16, 26], ⟨79, true, (167539/1000000)⟩⟩, ⟨.polynomial 72, [61, 37, 24, 0, 59, 17, 33], ⟨379, true, (122147/1000000)⟩⟩, ⟨.polynomial 32, [54, 38, 23, 9, 13, 39, 26], ⟨279, true, (85227/500000)⟩⟩, ⟨.polynomial 34, [62, 4, 8], ⟨34, true, (222501/500000)⟩⟩, ⟨.polynomial 42, [12, 54, 4], ⟨128, true, (224217/500000)⟩⟩, ⟨.polynomial 80, [24, 3, 12], ⟨349, true, (451807/1000000)⟩⟩, ⟨.polynomial 44, [8, 4, 22], ⟨359, true, (224867/500000)⟩⟩]
def state65 : List Endpoint := [⟨359, true, (224867/500000)⟩, ⟨349, true, (451807/1000000)⟩, ⟨128, true, (224217/500000)⟩, ⟨34, true, (222501/500000)⟩, ⟨279, true, (85227/500000)⟩, ⟨379, true, (122147/1000000)⟩, ⟨79, true, (167539/1000000)⟩, ⟨168, true, (40409/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 45, [48, 24, 13], ⟨148, true, (399537/1000000)⟩⟩, ⟨.polynomial 46, [25, 15, 44], ⟨489, true, (367541/1000000)⟩⟩, ⟨.polynomial 74, [21], ⟨13, true, (373687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [41, 26, 9, 66, 6, 59, 4], ⟨347, true, (117963/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [41, 16, 62, 64, 26, 24, 15], ⟨67, true, (8589/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [41, 58, 20, 65, 23, 59, 4], ⟨468, true, (21777/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [41, 29, 10, 16, 24, 56, 4], ⟨478, true, (90389/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [41, 55, 28, 3, 7, 56, 52], ⟨579, true, (13093/100000)⟩⟩]
def state66 : List Endpoint := [⟨579, true, (13093/100000)⟩, ⟨478, true, (90389/500000)⟩, ⟨468, true, (21777/125000)⟩, ⟨67, true, (8589/50000)⟩, ⟨347, true, (117963/500000)⟩, ⟨13, true, (373687/1000000)⟩, ⟨489, true, (367541/1000000)⟩, ⟨148, true, (399537/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨579, true, (13093/100000)⟩, ⟨478, true, (90389/500000)⟩, ⟨468, true, (21777/125000)⟩, ⟨67, true, (8589/50000)⟩, ⟨13, true, (373687/1000000)⟩, ⟨128, true, (224217/500000)⟩, ⟨379, true, (122147/1000000)⟩, ⟨79, true, (167539/1000000)⟩, ⟨357, true, (196661/1000000)⟩, ⟨346, true, (37767/250000)⟩, ⟨178, true, (25157/200000)⟩, ⟨15, true, (373687/1000000)⟩, ⟨358, true, (105937/1000000)⟩, ⟨148, false, (46036884937/62500000000)⟩, ⟨359, false, (374989/500000)⟩, ⟨135, false, (174729/200000)⟩, ⟨58, false, (5428361719/6250000000)⟩, ⟨15, false, (65697579813/100000000000)⟩, ⟨14, false, (375997/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (1957614433/15625000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (537779/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537779/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1425107503/8000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27856325423/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 5, 10, 13, 14, 17, 20, 21, 27, 38, 39, 40, 41, 47, 48, 49, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [14, 0, 6, 8, 4, 11, 35], ⟨17, true, (46929/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [14, 11, 2, 25, 10, 28, 27], ⟨367, true, (25729/250000)⟩⟩, ⟨.polynomial 75, [41, 5, 0], ⟨37, true, (22981/62500)⟩⟩, ⟨.polynomial 52, [39, 2, 25], ⟨15, true, (93429/250000)⟩⟩, ⟨.polynomial 83, [40, 11, 4], ⟨59, true, (391469/1000000)⟩⟩, ⟨.polynomial 53, [36, 35, 7], ⟨248, true, (45027/125000)⟩⟩, ⟨.polynomial 84, [30, 1, 26, 43, 29, 42, 23], ⟨479, true, (93797/1000000)⟩⟩, ⟨.polynomial 26, [47, 31, 43, 36, 4, 32, 25], ⟨357, true, (49167/250000)⟩⟩]
def state67 : List Endpoint := [⟨357, true, (49167/250000)⟩, ⟨479, true, (93797/1000000)⟩, ⟨248, true, (45027/125000)⟩, ⟨59, true, (391469/1000000)⟩, ⟨15, true, (93429/250000)⟩, ⟨37, true, (22981/62500)⟩, ⟨367, true, (25729/250000)⟩, ⟨17, true, (46929/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 31, [48, 28, 4, 14, 12, 8, 23], ⟨79, true, (167559/1000000)⟩⟩, ⟨.polynomial 72, [49, 28, 21, 0, 47, 9, 25], ⟨379, true, (122151/1000000)⟩⟩, ⟨.polynomial 32, [42, 29, 15, 3, 4, 30, 23], ⟨279, true, (170481/1000000)⟩⟩, ⟨.polynomial 39, [47, 2, 11], ⟨59, true, (391489/1000000)⟩⟩, ⟨.polynomial 44, [4, 2, 12], ⟨359, true, (449749/1000000)⟩⟩, ⟨.polynomial 74, [9], ⟨13, true, (93429/250000)⟩⟩]
def state68 : List Endpoint := [⟨13, true, (93429/250000)⟩, ⟨359, true, (449749/1000000)⟩, ⟨59, true, (391489/1000000)⟩, ⟨279, true, (170481/1000000)⟩, ⟨379, true, (122151/1000000)⟩, ⟨79, true, (167559/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-93429/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-391489/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-45027/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-449749/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-170481/1000000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-122151/1000000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (93429/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((93429/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (391489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((391489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (45027/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((45027/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨359, true, (449749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((449749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨279, true, (170481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((170481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (122151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((122151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((62253/500000),(22331/50000)), ((30959/250000),(456259/1000000)), ((570931/1000000),(174151/200000)), ((112549/200000),(174151/200000)), ((570931/1000000),(174151/200000)), ((112549/200000),(437747/500000)), ((5559/15625),(640717/1000000)), ((62253/500000),(90561/250000)), ((147143/500000),(547349/1000000)), ((526947/1000000),(4883/6250)), ((150413/200000),1), ((9477/62500),(460079/1000000)), ((30959/250000),(51447/125000)), ((365789/500000),1)]

def box0 : Box := [((124003/1000000),(448231/1000000)), ((123667/1000000),(460843/1000000)), ((566703/1000000),(174727/200000)), ((8574/15625),(174729/200000)), ((570573/1000000),(174729/200000)), ((551769/1000000),(875997/1000000)), ((177247/500000),(321907/500000)), ((124003/1000000),(377071/1000000)), ((251439/1000000),(550471/1000000)), ((482569/1000000),(391203/500000)), ((741429/1000000),1), ((137687/1000000),(115649/250000)), ((123667/1000000),(426739/1000000)), ((709647/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(137687/1000000)⟩, ⟨1,0,false,(448231/1000000)⟩, ⟨1,5,true,(551769/1000000)⟩, ⟨2,4,true,(570573/1000000)⟩, ⟨2,12,false,(426739/1000000)⟩, ⟨3,3,true,(8574/15625)⟩, ⟨3,11,false,(115649/250000)⟩, ⟨4,2,false,(174727/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124003/1000000),(448231/1000000)), ((123667/1000000),(460843/1000000)), ((566703/1000000),(174727/200000)), ((8574/15625),(174729/200000)), ((570573/1000000),(174729/200000)), ((551769/1000000),(875997/1000000)), ((177247/500000),(321901/500000)), ((124003/1000000),(377071/1000000)), ((73537/250000),(550371/1000000)), ((525393/1000000),(391153/500000)), ((741441/1000000),1), ((137687/1000000),(115649/250000)), ((123667/1000000),(52987/125000)), ((721667/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(741441/1000000)⟩, ⟨5,12,false,(52987/125000)⟩, ⟨6,13,true,(721667/1000000)⟩, ⟨7,6,false,(321901/500000)⟩, ⟨8,8,true,(73537/250000)⟩, ⟨9,9,false,(391153/500000)⟩, ⟨10,8,false,(550371/1000000)⟩, ⟨10,9,true,(525393/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124003/1000000),(448231/1000000)), ((123667/1000000),(230411/500000)), ((570573/1000000),(174727/200000)), ((562681/1000000),(174727/200000)), ((570573/1000000),(174727/200000)), ((551769/1000000),(875997/1000000)), ((177247/500000),(321901/500000)), ((124003/1000000),(1139/3125)), ((73537/250000),(550371/1000000)), ((525393/1000000),(391153/500000)), ((741441/1000000),1), ((9477/62500),(115649/250000)), ((123667/1000000),(209643/500000)), ((721667/1000000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(1139/3125)⟩, ⟨12,1,false,(230411/500000)⟩, ⟨13,12,false,(209643/500000)⟩, ⟨14,2,true,(570573/1000000)⟩, ⟨14,4,false,(174727/200000)⟩, ⟨15,3,false,(174727/200000)⟩, ⟨0,11,true,(9477/62500)⟩, ⟨3,3,true,(562681/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124003/1000000),(448231/1000000)), ((123667/1000000),(45761/100000)), ((570573/1000000),(108899/125000)), ((562681/1000000),(174727/200000)), ((570573/1000000),(174727/200000)), ((551769/1000000),(875997/1000000)), ((11091/31250),(6413/10000)), ((12441/100000),(364437/1000000)), ((73537/250000),(550371/1000000)), ((525393/1000000),(391153/500000)), ((375779/500000),1), ((9477/62500),(231293/500000)), ((123667/1000000),(209643/500000)), ((721667/1000000),1)]
def cutGroup3 : List Cut := [⟨3,11,false,(231293/500000)⟩, ⟨4,2,false,(108899/125000)⟩, ⟨4,10,true,(375779/500000)⟩, ⟨16,7,true,(12441/100000)⟩, ⟨7,6,false,(6413/10000)⟩, ⟨11,7,false,(364437/1000000)⟩, ⟨12,1,false,(45761/100000)⟩, ⟨12,6,true,(11091/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12441/100000),(448231/1000000)), ((24761/200000),(45761/100000)), ((570573/1000000),(108899/125000)), ((562681/1000000),(108899/125000)), ((570573/1000000),(108899/125000)), ((562681/1000000),(87559/100000)), ((11091/31250),(6413/10000)), ((12441/100000),(364437/1000000)), ((73537/250000),(550371/1000000)), ((525393/1000000),(391153/500000)), ((375779/500000),1), ((9477/62500),(231293/500000)), ((24761/200000),(419097/1000000)), ((721667/1000000),1)]
def cutGroup4 : List Cut := [⟨13,12,false,(419097/1000000)⟩, ⟨17,5,true,(562681/1000000)⟩, ⟨14,4,false,(108899/125000)⟩, ⟨18,0,true,(12441/100000)⟩, ⟨19,5,false,(87559/100000)⟩, ⟨20,12,true,(24761/200000)⟩, ⟨21,1,true,(24761/200000)⟩, ⟨15,3,false,(108899/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124433/1000000),(22331/50000)), ((24761/200000),(45761/100000)), ((570573/1000000),(174151/200000)), ((112549/200000),(108899/125000)), ((570931/1000000),(108899/125000)), ((562681/1000000),(875567/1000000)), ((11091/31250),(6413/10000)), ((12441/100000),(364437/1000000)), ((73537/250000),(550371/1000000)), ((525393/1000000),(391153/500000)), ((150413/200000),1), ((9477/62500),(460079/1000000)), ((24761/200000),(419097/1000000)), ((721667/1000000),1)]
def cutGroup5 : List Cut := [⟨22,0,true,(124433/1000000)⟩, ⟨1,0,false,(22331/50000)⟩, ⟨2,4,true,(570931/1000000)⟩, ⟨3,3,true,(112549/200000)⟩, ⟨3,11,false,(460079/1000000)⟩, ⟨4,2,false,(174151/200000)⟩, ⟨4,10,true,(150413/200000)⟩, ⟨6,5,false,(875567/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124433/1000000),(22331/50000)), ((24761/200000),(45761/100000)), ((570573/1000000),(174151/200000)), ((112549/200000),(108899/125000)), ((570931/1000000),(108899/125000)), ((562681/1000000),(875567/1000000)), ((11091/31250),(640717/1000000)), ((62253/500000),(90561/250000)), ((147143/500000),(547349/1000000)), ((526947/1000000),(4883/6250)), ((150413/200000),1), ((9477/62500),(460079/1000000)), ((24761/200000),(419097/1000000)), ((365789/500000),1)]
def cutGroup6 : List Cut := [⟨6,13,true,(365789/500000)⟩, ⟨16,7,true,(62253/500000)⟩, ⟨7,6,false,(640717/1000000)⟩, ⟨8,8,true,(147143/500000)⟩, ⟨9,9,false,(4883/6250)⟩, ⟨10,8,false,(547349/1000000)⟩, ⟨10,9,true,(526947/1000000)⟩, ⟨11,7,false,(90561/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62253/500000),(22331/50000)), ((24761/200000),(456259/1000000)), ((570931/1000000),(174151/200000)), ((112549/200000),(108899/125000)), ((570931/1000000),(174151/200000)), ((112549/200000),(437747/500000)), ((5559/15625),(640717/1000000)), ((62253/500000),(90561/250000)), ((147143/500000),(547349/1000000)), ((526947/1000000),(4883/6250)), ((150413/200000),1), ((9477/62500),(460079/1000000)), ((24761/200000),(51447/125000)), ((365789/500000),1)]
def cutGroup7 : List Cut := [⟨12,1,false,(456259/1000000)⟩, ⟨12,6,true,(5559/15625)⟩, ⟨13,12,false,(51447/125000)⟩, ⟨17,5,true,(112549/200000)⟩, ⟨14,2,true,(570931/1000000)⟩, ⟨14,4,false,(174151/200000)⟩, ⟨18,0,true,(62253/500000)⟩, ⟨19,5,false,(437747/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨20,12,true,(30959/250000)⟩, ⟨21,1,true,(30959/250000)⟩, ⟨15,3,false,(174151/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-177295187757/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3494687617/31250000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-6630544383/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((5728726577/62500000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-92915928993/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-98617921611/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-28491372043/250000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-200501/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-178638427163/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-10144982069/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-26175022751/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((3386836947/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨279, false, (423513/1000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨248, false, (157517421043/250000000000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨37, false, (160009369741/250000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨35, false, (174151/200000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (66161981251/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨249, true, (97607815773/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (3494687617/31250000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (73245305499/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨34, true, (374710230509/1000000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17950201007/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (334177189791/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((334177189791/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (159046740063/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((159046740063/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (662114043247/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((662114043247/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (144059592793/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((144059592793/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (746919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((746919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174151/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174151/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (872788357991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((872788357991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (423513/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((423513/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (41202533403/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((41202533403/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (233766840251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((233766840251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (746919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((746919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (219041/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((219041/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (157517421043/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((157517421043/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218726785299/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218726785299/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (326961551493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((326961551493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (130076690769/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((130076690769/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (326961551493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((326961551493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (430003462847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((430003462847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32696327797/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32696327797/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (187747/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((187747/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (91667898309/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((91667898309/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (160009369741/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((160009369741/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (32696327797/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((32696327797/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174151/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174151/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32637506877/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32637506877/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (452760789881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((452760789881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (66161981251/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-66161981251/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (127211642009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-127211642009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (570931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-570931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (239367274933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-239367274933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (112549/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-112549/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25849/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25849/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (97607815773/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-97607815773/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (112549/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-112549/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (1142603347/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1142603347/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (3494687617/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3494687617/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (73245305499/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-73245305499/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7362493123/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7362493123/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (570931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-570931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (374710230509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-374710230509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17950201007/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17950201007/100000000000))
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
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(1,[35, 78]), (-1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 4 7 8 9
def clause : Clause := [[(-1,[478, 129]), (-1,[789, 124]), (1,[489, 127]), (-1,[479, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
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
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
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
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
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
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(-1,[246, 39]), (-1,[469, 23]), (1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by simpa [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 63, 45], ⟨39, true, (29783/100000)⟩⟩, ⟨.polynomial 1, [51, 45, 36], ⟨349, true, (425367/1000000)⟩⟩, ⟨.polynomial 2, [78, 66, 76, 69, 22], ⟨56, true, (38031/200000)⟩⟩, ⟨.polynomial 3, [76, 70, 75, 71, 26], ⟨78, true, (147141/1000000)⟩⟩, ⟨.polynomial 4, [85, 61, 83, 63, 12], ⟨24, true, (3469/15625)⟩⟩, ⟨.polynomial 5, [81, 54, 77, 57, 29], ⟨358, true, (27317/250000)⟩⟩, ⟨.polynomial 6, [83, 53, 80, 57, 28], ⟨346, true, (66661/500000)⟩⟩, ⟨.polynomial 7, [82, 56, 79, 58, 31], ⟨138, true, (7007/31250)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (7007/31250)⟩, ⟨346, true, (66661/500000)⟩, ⟨358, true, (27317/250000)⟩, ⟨24, true, (3469/15625)⟩, ⟨78, true, (147141/1000000)⟩, ⟨56, true, (38031/200000)⟩, ⟨349, true, (425367/1000000)⟩, ⟨39, true, (29783/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 57, 80, 58, 32], ⟨378, true, (7103/62500)⟩⟩, ⟨.polynomial 9, [81, 7, 8, 58, 33], ⟨389, true, (35879/200000)⟩⟩, ⟨.polynomial 10, [86, 57, 84, 58, 32], ⟨356, true, (162393/1000000)⟩⟩, ⟨.polynomial 11, [86, 42, 76, 59, 29], ⟨139, true, (967/8000)⟩⟩, ⟨.polynomial 12, [71, 86, 51, 95, 70, 87, 36], ⟨126, true, (127741/1000000)⟩⟩, ⟨.polynomial 13, [72, 85, 50, 96, 70, 88, 37], ⟨128, true, (39953/125000)⟩⟩, ⟨.polynomial 14, [42, 90, 58, 83, 2, 82, 30], ⟨137, true, (69033/500000)⟩⟩, ⟨.polynomial 15, [41, 86, 49, 83, 50, 82, 31], ⟨478, true, (5897/50000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (5897/50000)⟩, ⟨137, true, (69033/500000)⟩, ⟨128, true, (39953/125000)⟩, ⟨126, true, (127741/1000000)⟩, ⟨139, true, (967/8000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨389, true, (35879/200000)⟩, ⟨378, true, (7103/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 85, 43, 84, 44, 83, 32], ⟨178, true, (104989/1000000)⟩⟩, ⟨.polynomial 17, [92, 75, 64, 12, 91, 76, 32], ⟨16, true, (152109/1000000)⟩⟩, ⟨.polynomial 18, [92, 74, 63, 13, 17, 76, 33], ⟨69, true, (65081/500000)⟩⟩, ⟨.polynomial 19, [66, 76, 65, 78, 11, 77, 34], ⟨168, true, (6097/40000)⟩⟩, ⟨.polynomial 20, [4, 74, 46, 79, 55, 6, 22], ⟨127, true, (70251/500000)⟩⟩, ⟨.polynomial 21, [73, 101, 92, 83, 97, 79, 45], ⟨256, true, (6299/62500)⟩⟩, ⟨.polynomial 22, [20, 102, 92, 84, 21, 80, 46], ⟨269, true, (114229/1000000)⟩⟩, ⟨.polynomial 23, [18, 70, 81, 98, 103, 74, 37], ⟨46, true, (75643/500000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (75643/500000)⟩, ⟨269, true, (114229/1000000)⟩, ⟨256, true, (6299/62500)⟩, ⟨127, true, (70251/500000)⟩, ⟨168, true, (6097/40000)⟩, ⟨69, true, (65081/500000)⟩, ⟨16, true, (152109/1000000)⟩, ⟨178, true, (104989/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 9, 66, 99, 92, 75, 29], ⟨47, true, (59543/500000)⟩⟩, ⟨.polynomial 25, [83, 17, 78, 76, 82, 72, 39], ⟨468, true, (379/2500)⟩⟩, ⟨.polynomial 26, [4, 18, 79, 74, 81, 73, 40], ⟨568, true, (155433/1000000)⟩⟩, ⟨.polynomial 27, [103, 65, 95, 78, 100, 70, 46], ⟨357, true, (187651/1000000)⟩⟩, ⟨.polynomial 28, [96, 65, 24, 71, 95, 66, 47], ⟨578, true, (104827/1000000)⟩⟩, ⟨.polynomial 29, [20, 65, 55, 80, 19, 67, 32], ⟨379, true, (110493/1000000)⟩⟩, ⟨.polynomial 30, [25, 63, 89, 98, 111, 72, 49], ⟨257, true, (108699/1000000)⟩⟩, ⟨.polynomial 31, [25, 12, 98, 76, 103, 61, 54], ⟨689, true, (72421/500000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (72421/500000)⟩, ⟨257, true, (108699/1000000)⟩, ⟨379, true, (110493/1000000)⟩, ⟨578, true, (104827/1000000)⟩, ⟨357, true, (187651/1000000)⟩, ⟨568, true, (155433/1000000)⟩, ⟨468, true, (379/2500)⟩, ⟨47, true, (59543/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [108, 60, 101, 2, 107, 61, 37], ⟨79, true, (126179/1000000)⟩⟩, ⟨.polynomial 33, [92, 59, 19, 68, 90, 61, 36], ⟨279, true, (37487/250000)⟩⟩, ⟨.polynomial 34, [85, 60, 26, 69, 83, 62, 37], ⟨379, true, (22723/200000)⟩⟩, ⟨.polynomial 35, [109, 11, 28], ⟨34, true, (47201/125000)⟩⟩, ⟨.polynomial 36, [110, 18, 83], ⟨13, true, (338109/1000000)⟩⟩, ⟨.polynomial 37, [111, 18, 82], ⟨39, true, (158081/500000)⟩⟩, ⟨.polynomial 38, [13, 104, 76], ⟨14, true, (152543/500000)⟩⟩, ⟨.polynomial 39, [14, 6, 74], ⟨49, true, (67653/200000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (67653/200000)⟩, ⟨14, true, (152543/500000)⟩, ⟨39, true, (158081/500000)⟩, ⟨13, true, (338109/1000000)⟩, ⟨34, true, (47201/125000)⟩, ⟨379, true, (22723/200000)⟩, ⟨279, true, (37487/250000)⟩, ⟨79, true, (126179/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [108, 7, 69], ⟨59, true, (312179/1000000)⟩⟩, ⟨.polynomial 41, [99, 94, 15], ⟨248, true, (211/625)⟩⟩, ⟨.polynomial 42, [20, 95, 15], ⟨258, true, (349217/1000000)⟩⟩, ⟨.polynomial 43, [12, 9, 72], ⟨259, true, (351647/1000000)⟩⟩, ⟨.polynomial 44, [31, 97, 24], ⟨128, true, (186583/500000)⟩⟩, ⟨.polynomial 45, [98, 22, 13], ⟨289, true, (352071/1000000)⟩⟩, ⟨.polynomial 46, [96, 11, 81], ⟨349, true, (222991/500000)⟩⟩, ⟨.polynomial 47, [19, 12, 76], ⟨359, true, (197133/500000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (197133/500000)⟩, ⟨349, true, (222991/500000)⟩, ⟨289, true, (352071/1000000)⟩, ⟨128, true, (186583/500000)⟩, ⟨259, true, (351647/1000000)⟩, ⟨258, true, (349217/1000000)⟩, ⟨248, true, (211/625)⟩, ⟨59, true, (312179/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [86, 32, 31], ⟨148, true, (315929/1000000)⟩⟩, ⟨.polynomial 49, [33, 84, 75], ⟨489, true, (15197/50000)⟩⟩, ⟨.polynomial 50, [21, 79, 76], ⟨589, true, (290827/1000000)⟩⟩, ⟨.polynomial 51, [14, 72], ⟨17, true, (126571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 105, 116, 132, 13, 111, 3], ⟨146, true, (180119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 42, 50, 127, 118, 41, 84], ⟨169, true, (99087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [76, 101, 36, 128, 18, 105], ⟨346, true, (66867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [77, 102, 37, 129, 126, 107, 98], ⟨456, true, (135769/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (135769/1000000)⟩, ⟨346, true, (66867/500000)⟩, ⟨169, true, (99087/1000000)⟩, ⟨146, true, (180119/500000)⟩, ⟨17, true, (126571/1000000)⟩, ⟨589, true, (290827/1000000)⟩, ⟨489, true, (15197/50000)⟩, ⟨148, true, (315929/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 103, 38, 130, 123, 50, 88], ⟨568, true, (177319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [77, 103, 121, 131, 126, 105, 89], ⟨156, true, (348747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [77, 96, 6, 33, 17, 98, 89], ⟨579, true, (60071/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 92, 7, 127, 54, 119, 118], ⟨247, true, (242423/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [78, 93, 8, 128, 140, 38, 47], ⟨267, true, (99447/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [79, 94, 9, 129, 140, 18, 16], ⟨278, true, (152991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 95, 10, 130, 38, 6, 9], ⟨467, true, (169899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,8, false⟩, [79, 4, 30, 131, 135, 57, 53], ⟨378, true, (6017/40000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (6017/40000)⟩, ⟨467, true, (169899/1000000)⟩, ⟨278, true, (152991/500000)⟩, ⟨267, true, (99447/1000000)⟩, ⟨247, true, (242423/1000000)⟩, ⟨579, true, (60071/500000)⟩, ⟨156, true, (348747/1000000)⟩, ⟨568, true, (177319/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨378, true, (6017/40000)⟩, ⟨467, true, (169899/1000000)⟩, ⟨278, true, (152991/500000)⟩, ⟨267, true, (99447/1000000)⟩, ⟨247, true, (242423/1000000)⟩, ⟨579, true, (60071/500000)⟩, ⟨156, true, (348747/1000000)⟩, ⟨568, true, (177319/1000000)⟩, ⟨456, true, (135769/1000000)⟩, ⟨346, true, (66867/500000)⟩, ⟨169, true, (99087/1000000)⟩, ⟨589, true, (290827/1000000)⟩, ⟨489, true, (15197/50000)⟩, ⟨148, true, (315929/1000000)⟩, ⟨359, true, (197133/500000)⟩, ⟨349, true, (222991/500000)⟩, ⟨289, true, (352071/1000000)⟩, ⟨128, true, (186583/500000)⟩, ⟨259, true, (351647/1000000)⟩, ⟨248, true, (211/625)⟩, ⟨49, true, (67653/200000)⟩, ⟨14, true, (152543/500000)⟩, ⟨39, true, (158081/500000)⟩, ⟨13, true, (338109/1000000)⟩, ⟨379, true, (22723/200000)⟩, ⟨279, true, (37487/250000)⟩, ⟨79, true, (126179/1000000)⟩, ⟨257, true, (108699/1000000)⟩, ⟨357, true, (187651/1000000)⟩, ⟨47, true, (59543/500000)⟩, ⟨269, true, (114229/1000000)⟩, ⟨256, true, (6299/62500)⟩, ⟨127, true, (70251/500000)⟩, ⟨168, true, (6097/40000)⟩, ⟨178, true, (104989/1000000)⟩, ⟨137, true, (69033/500000)⟩, ⟨126, true, (127741/1000000)⟩, ⟨139, true, (967/8000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨389, true, (35879/200000)⟩, ⟨138, true, (7007/31250)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨279, false, (423513/1000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨248, false, (157517421043/250000000000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨35, false, (174151/200000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (73245305499/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17950201007/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 33, 36, 39, 41, 42, 43, 44, 47, 49, 51, 52, 53, 54, 56, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 95, 97, 99, 100, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133, 135, 136, 138, 140, 142, 143, 144, 145, 146, 147] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 5,8, true⟩, [58, 5, 26, 97, 96, 11], ⟨578, true, (21729/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 10, 90, 94, 108, 103, 100], ⟨56, true, (1889/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 11, 91, 95, 108, 25, 23], ⟨16, true, (1267/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [60, 12, 92, 96, 106, 25, 23], ⟨69, true, (159981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 85, 40, 97, 23, 87, 17], ⟨468, true, (159491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 86, 41, 98, 7, 5, 39], ⟨678, true, (142449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 87, 42, 99, 22, 45, 74], ⟨689, true, (146721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 81, 39, 11, 25, 82, 77], ⟨579, true, (120493/1000000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (120493/1000000)⟩, ⟨689, true, (146721/1000000)⟩, ⟨678, true, (142449/1000000)⟩, ⟨468, true, (159491/1000000)⟩, ⟨69, true, (159981/1000000)⟩, ⟨16, true, (1267/8000)⟩, ⟨56, true, (1889/8000)⟩, ⟨578, true, (21729/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [62, 3, 95, 97, 98, 25], ⟨126, true, (138143/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [61, 1, 34, 36, 28, 85, 21], ⟨478, true, (40789/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 84, 45, 94, 24, 85, 80], ⟨579, true, (125101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 0, 35, 39, 34, 109, 106], ⟨17, true, (32469/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [54, 79, 1, 11, 119, 116, 115], ⟨27, true, (139851/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 80, 2, 12, 115, 113, 35], ⟨37, true, (162831/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 81, 3, 13, 96, 54, 51], ⟨137, true, (202843/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 82, 4, 14, 21, 48, 25], ⟨167, true, (14381/100000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (14381/100000)⟩, ⟨137, true, (202843/1000000)⟩, ⟨37, true, (162831/500000)⟩, ⟨27, true, (139851/1000000)⟩, ⟨17, true, (32469/200000)⟩, ⟨579, true, (125101/1000000)⟩, ⟨478, true, (40789/250000)⟩, ⟨126, true, (138143/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (14381/100000)⟩, ⟨137, true, (202843/1000000)⟩, ⟨37, true, (162831/500000)⟩, ⟨27, true, (139851/1000000)⟩, ⟨17, true, (32469/200000)⟩, ⟨579, true, (125101/1000000)⟩, ⟨478, true, (40789/250000)⟩, ⟨126, true, (138143/1000000)⟩, ⟨689, true, (146721/1000000)⟩, ⟨678, true, (142449/1000000)⟩, ⟨468, true, (159491/1000000)⟩, ⟨69, true, (159981/1000000)⟩, ⟨16, true, (1267/8000)⟩, ⟨56, true, (1889/8000)⟩, ⟨378, true, (6017/40000)⟩, ⟨467, true, (169899/1000000)⟩, ⟨267, true, (99447/1000000)⟩, ⟨247, true, (242423/1000000)⟩, ⟨568, true, (177319/1000000)⟩, ⟨456, true, (135769/1000000)⟩, ⟨349, true, (222991/500000)⟩, ⟨47, true, (59543/500000)⟩, ⟨269, true, (114229/1000000)⟩, ⟨256, true, (6299/62500)⟩, ⟨168, true, (6097/40000)⟩, ⟨178, true, (104989/1000000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨279, false, (423513/1000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨35, false, (174151/200000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (73245305499/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17950201007/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 24, 31, 45, 46, 47, 49, 50, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [84, 12, 65], ⟨13, true, (551/1600)⟩⟩, ⟨.polynomial 0, [85, 12, 64], ⟨39, true, (345981/1000000)⟩⟩, ⟨.polynomial 53, [23, 6, 60], ⟨14, true, (374431/1000000)⟩⟩, ⟨.polynomial 54, [84, 7, 58], ⟨15, true, (69669/200000)⟩⟩, ⟨.polynomial 55, [77, 75, 14], ⟨248, true, (345491/1000000)⟩⟩, ⟨.polynomial 56, [28, 76, 23], ⟨258, true, (371103/1000000)⟩⟩, ⟨.polynomial 57, [13, 77, 30], ⟨128, true, (23973/62500)⟩⟩, ⟨.polynomial 58, [23, 78, 16], ⟨278, true, (20931/62500)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (20931/62500)⟩, ⟨128, true, (23973/62500)⟩, ⟨258, true, (371103/1000000)⟩, ⟨248, true, (345491/1000000)⟩, ⟨15, true, (69669/200000)⟩, ⟨14, true, (374431/1000000)⟩, ⟨39, true, (345981/1000000)⟩, ⟨13, true, (551/1600)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [79, 30, 16], ⟨289, true, (7079/20000)⟩⟩, ⟨.polynomial 60, [67, 24, 9], ⟨146, true, (406709/1000000)⟩⟩, ⟨.polynomial 61, [68, 16, 35], ⟨148, true, (72229/200000)⟩⟩, ⟨.polynomial 62, [17, 67, 63], ⟨489, true, (87289/250000)⟩⟩, ⟨.polynomial 63, [11, 92, 95, 8, 61], ⟨18, true, (64113/250000)⟩⟩, ⟨.polynomial 4, [102, 8, 100, 87, 49], ⟨24, true, (2869/12500)⟩⟩, ⟨.polynomial 7, [13, 81, 97, 83, 64], ⟨138, true, (9267/40000)⟩⟩, ⟨.polynomial 9, [98, 35, 13, 82, 65], ⟨389, true, (47983/250000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (47983/250000)⟩, ⟨138, true, (9267/40000)⟩, ⟨24, true, (2869/12500)⟩, ⟨18, true, (64113/250000)⟩, ⟨489, true, (87289/250000)⟩, ⟨148, true, (72229/200000)⟩, ⟨146, true, (406709/1000000)⟩, ⟨289, true, (7079/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [2, 5, 13, 11, 56], ⟨48, true, (1213/5000)⟩⟩, ⟨.polynomial 11, [16, 71, 96, 83, 62], ⟨139, true, (32543/250000)⟩⟩, ⟨.polynomial 65, [90, 70, 9, 71, 53], ⟨189, true, (49073/500000)⟩⟩, ⟨.polynomial 66, [94, 103, 38, 110, 92, 104, 69], ⟨256, true, (50693/500000)⟩⟩, ⟨.polynomial 12, [94, 104, 10, 111, 93, 19, 70], ⟨126, true, (149749/1000000)⟩⟩, ⟨.polynomial 17, [20, 94, 86, 7, 105, 95, 63], ⟨16, true, (162531/1000000)⟩⟩, ⟨.polynomial 67, [74, 96, 3, 39, 75, 17, 61], ⟨178, true, (123559/1000000)⟩⟩, ⟨.polynomial 68, [92, 94, 13, 99, 88, 18, 59], ⟨346, true, (371/2500)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (371/2500)⟩, ⟨178, true, (123559/1000000)⟩, ⟨16, true, (162531/1000000)⟩, ⟨126, true, (149749/1000000)⟩, ⟨256, true, (50693/500000)⟩, ⟨189, true, (49073/500000)⟩, ⟨139, true, (32543/250000)⟩, ⟨48, true, (1213/5000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [106, 25, 85, 23, 105, 93, 57], ⟨47, true, (139761/1000000)⟩⟩, ⟨.polynomial 25, [98, 10, 96, 94, 20, 90, 66], ⟨468, true, (40529/250000)⟩⟩, ⟨.polynomial 69, [116, 84, 107, 100, 29, 88, 72], ⟨257, true, (115607/1000000)⟩⟩, ⟨.polynomial 27, [112, 85, 108, 96, 29, 89, 73], ⟨357, true, (39111/200000)⟩⟩, ⟨.polynomial 70, [1, 17, 20, 90, 22, 86, 68], ⟨578, true, (135861/1000000)⟩⟩, ⟨.polynomial 29, [43, 86, 81, 98, 13, 87, 60], ⟨379, true, (5843/50000)⟩⟩, ⟨.polynomial 71, [119, 4, 17, 103, 117, 20, 66], ⟨46, true, (92469/500000)⟩⟩, ⟨.polynomial 72, [98, 9, 14, 96, 114, 21, 81], ⟨168, true, (37049/200000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (37049/200000)⟩, ⟨46, true, (92469/500000)⟩, ⟨379, true, (5843/50000)⟩, ⟨578, true, (135861/1000000)⟩, ⟨357, true, (39111/200000)⟩, ⟨257, true, (115607/1000000)⟩, ⟨468, true, (40529/250000)⟩, ⟨47, true, (139761/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [117, 85, 28, 2, 31, 37, 65], ⟨79, true, (157203/1000000)⟩⟩, ⟨.polynomial 73, [118, 85, 60, 0, 116, 38, 77], ⟨379, true, (122297/1000000)⟩⟩, ⟨.polynomial 33, [108, 86, 27, 90, 29, 87, 65], ⟨279, true, (41697/250000)⟩⟩, ⟨.polynomial 36, [119, 13, 100], ⟨13, true, (348531/1000000)⟩⟩, ⟨.polynomial 38, [11, 40, 94], ⟨14, true, (197553/500000)⟩⟩, ⟨.polynomial 39, [12, 4, 93], ⟨49, true, (97491/250000)⟩⟩, ⟨.polynomial 40, [119, 5, 43], ⟨59, true, (46913/125000)⟩⟩, ⟨.polynomial 41, [112, 110, 13], ⟨248, true, (87029/250000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (87029/250000)⟩, ⟨59, true, (46913/125000)⟩, ⟨49, true, (97491/250000)⟩, ⟨14, true, (197553/500000)⟩, ⟨13, true, (348531/1000000)⟩, ⟨279, true, (41697/250000)⟩, ⟨379, true, (122297/1000000)⟩, ⟨79, true, (157203/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨248, true, (87029/250000)⟩, ⟨59, true, (46913/125000)⟩, ⟨49, true, (97491/250000)⟩, ⟨14, true, (197553/500000)⟩, ⟨13, true, (348531/1000000)⟩, ⟨279, true, (41697/250000)⟩, ⟨379, true, (122297/1000000)⟩, ⟨79, true, (157203/1000000)⟩, ⟨168, true, (37049/200000)⟩, ⟨46, true, (92469/500000)⟩, ⟨578, true, (135861/1000000)⟩, ⟨357, true, (39111/200000)⟩, ⟨257, true, (115607/1000000)⟩, ⟨47, true, (139761/1000000)⟩, ⟨346, true, (371/2500)⟩, ⟨178, true, (123559/1000000)⟩, ⟨16, true, (162531/1000000)⟩, ⟨126, true, (149749/1000000)⟩, ⟨256, true, (50693/500000)⟩, ⟨139, true, (32543/250000)⟩, ⟨389, true, (47983/250000)⟩, ⟨138, true, (9267/40000)⟩, ⟨24, true, (2869/12500)⟩, ⟨489, true, (87289/250000)⟩, ⟨278, true, (20931/62500)⟩, ⟨15, true, (69669/200000)⟩, ⟨39, true, (345981/1000000)⟩, ⟨137, true, (202843/1000000)⟩, ⟨37, true, (162831/500000)⟩, ⟨27, true, (139851/1000000)⟩, ⟨17, true, (32469/200000)⟩, ⟨579, true, (125101/1000000)⟩, ⟨478, true, (40789/250000)⟩, ⟨56, true, (1889/8000)⟩, ⟨568, true, (177319/1000000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨35, false, (174151/200000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17950201007/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 32, 36, 38, 41, 42, 43, 44, 45, 46, 53, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [18, 79, 34], ⟨258, true, (74341/200000)⟩⟩, ⟨.polynomial 44, [18, 80, 9], ⟨128, true, (213997/500000)⟩⟩, ⟨.polynomial 47, [13, 8, 33], ⟨359, true, (442953/1000000)⟩⟩, ⟨.polynomial 48, [69, 35, 18], ⟨148, true, (75943/200000)⟩⟩, ⟨.polynomial 74, [67, 14, 19], ⟨158, true, (17621/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 84, 91, 100, 8, 87, 1], ⟨146, true, (420471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 85, 92, 101, 13, 11, 66], ⟨679, true, (1896/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 42, 40, 98, 94, 26, 69], ⟨169, true, (2577/25000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (2577/25000)⟩, ⟨679, true, (1896/15625)⟩, ⟨146, true, (420471/1000000)⟩, ⟨158, true, (17621/50000)⟩, ⟨148, true, (75943/200000)⟩, ⟨359, true, (442953/1000000)⟩, ⟨128, true, (213997/500000)⟩, ⟨258, true, (74341/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 81, 24, 99, 97, 86, 78], ⟨456, true, (67901/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [64, 81, 95, 100, 34, 83, 4], ⟨156, true, (78867/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 76, 40, 23, 105, 91, 27], ⟨267, true, (103561/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 77, 41, 24, 12, 78, 73], ⟨579, true, (127959/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 75, 42, 100, 34, 95, 94], ⟨247, true, (243491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 76, 43, 101, 22, 4, 7], ⟨467, true, (7331/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,8, false⟩, [65, 2, 21, 102, 104, 50, 34], ⟨378, true, (154237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 29, 96, 100, 111, 19, 18], ⟨16, true, (172737/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (172737/1000000)⟩, ⟨378, true, (154237/1000000)⟩, ⟨467, true, (7331/40000)⟩, ⟨247, true, (243491/1000000)⟩, ⟨579, true, (127959/1000000)⟩, ⟨267, true, (103561/1000000)⟩, ⟨156, true, (78867/200000)⟩, ⟨456, true, (67901/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 30, 97, 101, 45, 44, 29], ⟨67, true, (166363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [67, 31, 98, 102, 110, 43, 19], ⟨69, true, (85819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 91, 35, 103, 18, 93, 14], ⟨468, true, (85029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 92, 36, 104, 18, 55, 14], ⟨568, true, (45293/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 93, 37, 105, 44, 5, 35], ⟨678, true, (502/3125)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [67, 9, 26, 33, 21, 89, 44], ⟨478, true, (5511/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 88, 49, 98, 19, 89, 84], ⟨579, true, (130289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 0, 29, 34, 27, 48, 110], ⟨17, true, (89691/500000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (89691/500000)⟩, ⟨579, true, (130289/1000000)⟩, ⟨478, true, (5511/31250)⟩, ⟨678, true, (502/3125)⟩, ⟨568, true, (45293/250000)⟩, ⟨468, true, (85029/500000)⟩, ⟨69, true, (85819/500000)⟩, ⟨67, true, (166363/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (89691/500000)⟩, ⟨579, true, (130289/1000000)⟩, ⟨478, true, (5511/31250)⟩, ⟨678, true, (502/3125)⟩, ⟨568, true, (45293/250000)⟩, ⟨468, true, (85029/500000)⟩, ⟨69, true, (85819/500000)⟩, ⟨67, true, (166363/1000000)⟩, ⟨16, true, (172737/1000000)⟩, ⟨467, true, (7331/40000)⟩, ⟨247, true, (243491/1000000)⟩, ⟨267, true, (103561/1000000)⟩, ⟨156, true, (78867/200000)⟩, ⟨456, true, (67901/500000)⟩, ⟨169, true, (2577/25000)⟩, ⟨679, true, (1896/15625)⟩, ⟨128, true, (213997/500000)⟩, ⟨279, true, (41697/250000)⟩, ⟨379, true, (122297/1000000)⟩, ⟨79, true, (157203/1000000)⟩, ⟨168, true, (37049/200000)⟩, ⟨578, true, (135861/1000000)⟩, ⟨257, true, (115607/1000000)⟩, ⟨47, true, (139761/1000000)⟩, ⟨178, true, (123559/1000000)⟩, ⟨256, true, (50693/500000)⟩, ⟨139, true, (32543/250000)⟩, ⟨138, true, (9267/40000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17950201007/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 22, 29, 30, 31, 32, 34, 36, 37, 39, 42, 43, 45, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [32, 52, 56, 2, 74, 16, 72], ⟨127, true, (12877/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [32, 25, 22, 56, 29, 66, 65], ⟨367, true, (103781/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [32, 54, 3, 23, 91, 88, 87], ⟨27, true, (28259/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 55, 4, 24, 69, 30, 29], ⟨137, true, (211289/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [34, 56, 5, 25, 16, 24, 18], ⟨167, true, (19953/125000)⟩⟩, ⟨.polynomial 52, [88, 13, 70], ⟨13, true, (358737/1000000)⟩⟩, ⟨.polynomial 75, [89, 13, 4], ⟨37, true, (45393/125000)⟩⟩, ⟨.polynomial 0, [90, 13, 70], ⟨39, true, (178819/500000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (178819/500000)⟩, ⟨37, true, (45393/125000)⟩, ⟨13, true, (358737/1000000)⟩, ⟨167, true, (19953/125000)⟩, ⟨137, true, (211289/1000000)⟩, ⟨27, true, (28259/200000)⟩, ⟨367, true, (103781/1000000)⟩, ⟨127, true, (12877/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [31, 8, 66], ⟨14, true, (412143/1000000)⟩⟩, ⟨.polynomial 54, [89, 9, 64], ⟨15, true, (182691/500000)⟩⟩, ⟨.polynomial 76, [90, 29, 11], ⟨59, true, (95123/250000)⟩⟩, ⟨.polynomial 55, [84, 82, 16], ⟨248, true, (178029/500000)⟩⟩, ⟨.polynomial 77, [22, 29, 68], ⟨249, true, (503279/1000000)⟩⟩, ⟨.polynomial 78, [35, 12, 68], ⟨125, true, (414639/1000000)⟩⟩, ⟨.polynomial 56, [39, 85, 18], ⟨258, true, (187779/500000)⟩⟩, ⟨.polynomial 58, [26, 86, 18], ⟨278, true, (357201/1000000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (357201/1000000)⟩, ⟨258, true, (187779/500000)⟩, ⟨125, true, (414639/1000000)⟩, ⟨249, true, (503279/1000000)⟩, ⟨248, true, (178029/500000)⟩, ⟨59, true, (95123/250000)⟩, ⟨15, true, (182691/500000)⟩, ⟨14, true, (412143/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [74, 25, 11], ⟨146, true, (435899/1000000)⟩⟩, ⟨.polynomial 61, [75, 19, 41], ⟨148, true, (392911/1000000)⟩⟩, ⟨.polynomial 79, [27, 74, 33], ⟨469, true, (397619/1000000)⟩⟩, ⟨.polynomial 4, [107, 7, 105, 93, 56], ⟨24, true, (230713/1000000)⟩⟩, ⟨.polynomial 80, [108, 5, 106, 6, 57], ⟨25, true, (182769/1000000)⟩⟩, ⟨.polynomial 7, [15, 88, 103, 90, 71], ⟨138, true, (7291/31250)⟩⟩, ⟨.polynomial 64, [2, 4, 13, 10, 63], ⟨48, true, (271339/1000000)⟩⟩, ⟨.polynomial 81, [17, 5, 14, 1, 59], ⟨18, true, (271669/1000000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (271669/1000000)⟩, ⟨48, true, (271339/1000000)⟩, ⟨138, true, (7291/31250)⟩, ⟨25, true, (182769/1000000)⟩, ⟨24, true, (230713/1000000)⟩, ⟨469, true, (397619/1000000)⟩, ⟨148, true, (392911/1000000)⟩, ⟨146, true, (435899/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [18, 78, 103, 90, 70], ⟨139, true, (26443/200000)⟩⟩, ⟨.polynomial 82, [41, 78, 97, 49, 63], ⟨189, true, (6857/62500)⟩⟩, ⟨.polynomial 66, [101, 109, 39, 116, 99, 110, 76], ⟨256, true, (10139/100000)⟩⟩, ⟨.polynomial 12, [101, 110, 10, 117, 100, 21, 77], ⟨126, true, (154713/1000000)⟩⟩, ⟨.polynomial 83, [101, 20, 9, 118, 15, 111, 78], ⟨269, true, (143447/1000000)⟩⟩, ⟨.polynomial 84, [87, 18, 82, 110, 86, 109, 75], ⟨479, true, (18703/200000)⟩⟩, ⟨.polynomial 67, [82, 104, 4, 40, 83, 18, 70], ⟨178, true, (25603/200000)⟩⟩, ⟨.polynomial 68, [100, 102, 14, 107, 96, 19, 68], ⟨346, true, (152887/1000000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (152887/1000000)⟩, ⟨178, true, (25603/200000)⟩, ⟨479, true, (18703/200000)⟩, ⟨269, true, (143447/1000000)⟩, ⟨126, true, (154713/1000000)⟩, ⟨256, true, (10139/100000)⟩, ⟨189, true, (6857/62500)⟩, ⟨139, true, (26443/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [113, 28, 93, 26, 112, 101, 67], ⟨47, true, (3577/25000)⟩⟩, ⟨.polynomial 69, [12, 91, 113, 107, 30, 95, 80], ⟨257, true, (3633/31250)⟩⟩, ⟨.polynomial 27, [118, 92, 114, 103, 27, 96, 81], ⟨357, true, (12619/62500)⟩⟩, ⟨.polynomial 70, [1, 17, 19, 97, 20, 93, 76], ⟨578, true, (144067/1000000)⟩⟩, ⟨.polynomial 71, [124, 41, 12, 109, 122, 19, 73], ⟨46, true, (98717/500000)⟩⟩, ⟨.polynomial 72, [104, 45, 14, 102, 119, 20, 87], ⟨168, true, (39933/200000)⟩⟩, ⟨.polynomial 85, [105, 44, 15, 101, 120, 19, 88], ⟨689, true, (186451/1000000)⟩⟩, ⟨.polynomial 32, [123, 92, 29, 57, 33, 40, 74], ⟨79, true, (41493/250000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (41493/250000)⟩, ⟨689, true, (186451/1000000)⟩, ⟨168, true, (39933/200000)⟩, ⟨46, true, (98717/500000)⟩, ⟨578, true, (144067/1000000)⟩, ⟨357, true, (12619/62500)⟩, ⟨257, true, (3633/31250)⟩, ⟨47, true, (3577/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨79, true, (41493/250000)⟩, ⟨689, true, (186451/1000000)⟩, ⟨168, true, (39933/200000)⟩, ⟨46, true, (98717/500000)⟩, ⟨578, true, (144067/1000000)⟩, ⟨357, true, (12619/62500)⟩, ⟨257, true, (3633/31250)⟩, ⟨47, true, (3577/25000)⟩, ⟨346, true, (152887/1000000)⟩, ⟨178, true, (25603/200000)⟩, ⟨479, true, (18703/200000)⟩, ⟨269, true, (143447/1000000)⟩, ⟨126, true, (154713/1000000)⟩, ⟨256, true, (10139/100000)⟩, ⟨189, true, (6857/62500)⟩, ⟨139, true, (26443/200000)⟩, ⟨138, true, (7291/31250)⟩, ⟨25, true, (182769/1000000)⟩, ⟨24, true, (230713/1000000)⟩, ⟨146, true, (435899/1000000)⟩, ⟨248, true, (178029/500000)⟩, ⟨15, true, (182691/500000)⟩, ⟨39, true, (178819/500000)⟩, ⟨37, true, (45393/125000)⟩, ⟨137, true, (211289/1000000)⟩, ⟨27, true, (28259/200000)⟩, ⟨17, true, (89691/500000)⟩, ⟨579, true, (130289/1000000)⟩, ⟨478, true, (5511/31250)⟩, ⟨568, true, (45293/250000)⟩, ⟨16, true, (172737/1000000)⟩, ⟨128, true, (213997/500000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 28, 30, 32, 33, 36, 37, 40, 41, 42, 44, 48, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [87, 56, 33, 0, 85, 27, 49], ⟨379, true, (25019/200000)⟩⟩, ⟨.polynomial 33, [78, 57, 32, 11, 21, 58, 38], ⟨279, true, (34839/200000)⟩⟩, ⟨.polynomial 38, [9, 28, 63], ⟨14, true, (207731/500000)⟩⟩, ⟨.polynomial 39, [10, 3, 13], ⟨49, true, (402567/1000000)⟩⟩, ⟨.polynomial 42, [17, 78, 33], ⟨258, true, (187781/500000)⟩⟩, ⟨.polynomial 44, [17, 79, 7], ⟨128, true, (223689/500000)⟩⟩, ⟨.polynomial 45, [80, 17, 7], ⟨289, true, (211449/500000)⟩⟩, ⟨.polynomial 47, [12, 6, 34], ⟨359, true, (57161/125000)⟩⟩]
def state23 : List Endpoint := [⟨359, true, (57161/125000)⟩, ⟨289, true, (211449/500000)⟩, ⟨128, true, (223689/500000)⟩, ⟨258, true, (187781/500000)⟩, ⟨49, true, (402567/1000000)⟩, ⟨14, true, (207731/500000)⟩, ⟨279, true, (34839/200000)⟩, ⟨379, true, (25019/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [69, 36, 17], ⟨148, true, (397367/1000000)⟩⟩, ⟨.polynomial 49, [37, 19, 65], ⟨489, true, (362867/1000000)⟩⟩, ⟨.polynomial 74, [69, 14, 19], ⟨158, true, (182541/500000)⟩⟩, ⟨.polynomial 86, [32], ⟨13, true, (182691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [67, 86, 93, 102, 12, 10, 68], ⟨679, true, (62333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [66, 81, 43, 99, 97, 86, 78], ⟨456, true, (135833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 81, 95, 100, 35, 83, 3], ⟨156, true, (40691/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 82, 96, 101, 97, 30, 29], ⟨169, true, (104347/1000000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (104347/1000000)⟩, ⟨156, true, (40691/100000)⟩, ⟨456, true, (135833/1000000)⟩, ⟨679, true, (62333/500000)⟩, ⟨13, true, (182691/500000)⟩, ⟨158, true, (182541/500000)⟩, ⟨489, true, (362867/1000000)⟩, ⟨148, true, (397367/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 75, 42, 99, 34, 94, 93], ⟨247, true, (12183/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 76, 43, 100, 20, 3, 36], ⟨467, true, (46817/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 26, 94, 98, 109, 6, 15], ⟨16, true, (89029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 27, 95, 99, 44, 42, 26], ⟨67, true, (21659/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [67, 28, 96, 100, 108, 42, 16], ⟨69, true, (175107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 89, 33, 101, 41, 91, 12], ⟨468, true, (86849/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 90, 34, 102, 17, 55, 11], ⟨568, true, (183521/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [66, 50, 21, 29, 43, 86, 13], ⟨478, true, (18089/100000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (18089/100000)⟩, ⟨568, true, (183521/1000000)⟩, ⟨468, true, (86849/500000)⟩, ⟨69, true, (175107/1000000)⟩, ⟨67, true, (21659/125000)⟩, ⟨16, true, (89029/500000)⟩, ⟨467, true, (46817/250000)⟩, ⟨247, true, (12183/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 85, 48, 95, 16, 86, 82], ⟨579, true, (16477/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 0, 24, 30, 13, 46, 107], ⟨17, true, (2917/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [62, 82, 36, 2, 103, 20, 101], ⟨127, true, (209031/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 36, 31, 86, 59, 95, 94], ⟨367, true, (10417/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [62, 84, 3, 32, 45, 117, 116], ⟨27, true, (71087/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 85, 4, 33, 98, 45, 44], ⟨137, true, (533/2500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [64, 86, 5, 34, 15, 32, 14], ⟨167, true, (165247/1000000)⟩⟩, ⟨.polynomial 75, [117, 11, 3], ⟨37, true, (185221/500000)⟩⟩]
def state26 : List Endpoint := [⟨37, true, (185221/500000)⟩, ⟨167, true, (165247/1000000)⟩, ⟨137, true, (533/2500)⟩, ⟨27, true, (71087/500000)⟩, ⟨367, true, (10417/100000)⟩, ⟨127, true, (209031/1000000)⟩, ⟨17, true, (2917/15625)⟩, ⟨579, true, (16477/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨37, true, (185221/500000)⟩, ⟨167, true, (165247/1000000)⟩, ⟨137, true, (533/2500)⟩, ⟨27, true, (71087/500000)⟩, ⟨127, true, (209031/1000000)⟩, ⟨17, true, (2917/15625)⟩, ⟨579, true, (16477/125000)⟩, ⟨478, true, (18089/100000)⟩, ⟨568, true, (183521/1000000)⟩, ⟨468, true, (86849/500000)⟩, ⟨69, true, (175107/1000000)⟩, ⟨16, true, (89029/500000)⟩, ⟨467, true, (46817/250000)⟩, ⟨247, true, (12183/50000)⟩, ⟨456, true, (135833/1000000)⟩, ⟨679, true, (62333/500000)⟩, ⟨13, true, (182691/500000)⟩, ⟨289, true, (211449/500000)⟩, ⟨128, true, (223689/500000)⟩, ⟨279, true, (34839/200000)⟩, ⟨379, true, (25019/200000)⟩, ⟨79, true, (41493/250000)⟩, ⟨257, true, (3633/31250)⟩, ⟨47, true, (3577/25000)⟩, ⟨178, true, (25603/200000)⟩, ⟨479, true, (18703/200000)⟩, ⟨256, true, (10139/100000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (239367274933/1000000000000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 25, 26, 30, 31, 32, 38, 39, 41, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [81, 10, 61], ⟨39, true, (361107/1000000)⟩⟩, ⟨.polynomial 53, [24, 6, 57], ⟨14, true, (26423/62500)⟩⟩, ⟨.polynomial 54, [80, 7, 56], ⟨15, true, (23293/62500)⟩⟩, ⟨.polynomial 76, [81, 24, 9], ⟨59, true, (97697/250000)⟩⟩, ⟨.polynomial 55, [75, 73, 13], ⟨248, true, (179849/500000)⟩⟩, ⟨.polynomial 77, [18, 24, 30], ⟨249, true, (51137/100000)⟩⟩, ⟨.polynomial 78, [28, 10, 60], ⟨125, true, (418287/1000000)⟩⟩, ⟨.polynomial 56, [33, 76, 15], ⟨258, true, (377911/1000000)⟩⟩]
def state27 : List Endpoint := [⟨258, true, (377911/1000000)⟩, ⟨125, true, (418287/1000000)⟩, ⟨249, true, (51137/100000)⟩, ⟨248, true, (179849/500000)⟩, ⟨59, true, (97697/250000)⟩, ⟨15, true, (23293/62500)⟩, ⟨14, true, (26423/62500)⟩, ⟨39, true, (361107/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 60, [64, 20, 9], ⟨146, true, (89103/200000)⟩⟩, ⟨.polynomial 61, [65, 16, 33], ⟨148, true, (80381/200000)⟩⟩, ⟨.polynomial 79, [22, 35, 25], ⟨469, true, (405449/1000000)⟩⟩, ⟨.polynomial 62, [18, 36, 62], ⟨489, true, (73481/200000)⟩⟩, ⟨.polynomial 4, [98, 7, 96, 84, 48], ⟨24, true, (231123/1000000)⟩⟩, ⟨.polynomial 80, [99, 5, 97, 6, 49], ⟨25, true, (184269/1000000)⟩⟩, ⟨.polynomial 7, [30, 79, 94, 81, 63], ⟨138, true, (234069/1000000)⟩⟩, ⟨.polynomial 64, [2, 5, 13, 10, 55], ⟨48, true, (139991/500000)⟩⟩]
def state28 : List Endpoint := [⟨48, true, (139991/500000)⟩, ⟨138, true, (234069/1000000)⟩, ⟨25, true, (184269/1000000)⟩, ⟨24, true, (231123/1000000)⟩, ⟨489, true, (73481/200000)⟩, ⟨469, true, (405449/1000000)⟩, ⟨148, true, (80381/200000)⟩, ⟨146, true, (89103/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [32, 6, 14, 1, 51], ⟨18, true, (8801/31250)⟩⟩, ⟨.polynomial 11, [33, 70, 94, 81, 62], ⟨139, true, (3329/25000)⟩⟩, ⟨.polynomial 82, [36, 70, 88, 42, 55], ⟨189, true, (57227/500000)⟩⟩, ⟨.polynomial 66, [92, 100, 33, 106, 90, 101, 68], ⟨256, true, (101393/1000000)⟩⟩, ⟨.polynomial 12, [92, 101, 11, 107, 91, 36, 69], ⟨126, true, (78283/500000)⟩⟩, ⟨.polynomial 83, [92, 20, 10, 108, 15, 102, 70], ⟨269, true, (145657/1000000)⟩⟩, ⟨.polynomial 84, [78, 18, 74, 101, 77, 100, 67], ⟨479, true, (4749/50000)⟩⟩, ⟨.polynomial 67, [74, 95, 4, 36, 75, 18, 62], ⟨178, true, (129741/1000000)⟩⟩]
def state29 : List Endpoint := [⟨178, true, (129741/1000000)⟩, ⟨479, true, (4749/50000)⟩, ⟨269, true, (145657/1000000)⟩, ⟨126, true, (78283/500000)⟩, ⟨256, true, (101393/1000000)⟩, ⟨189, true, (57227/500000)⟩, ⟨139, true, (3329/25000)⟩, ⟨18, true, (8801/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 68, [91, 93, 15, 98, 87, 19, 60], ⟨346, true, (154383/1000000)⟩⟩, ⟨.polynomial 24, [104, 27, 84, 41, 103, 92, 59], ⟨47, true, (72097/500000)⟩⟩, ⟨.polynomial 69, [12, 82, 104, 98, 29, 86, 72], ⟨257, true, (116591/1000000)⟩⟩, ⟨.polynomial 27, [109, 83, 105, 94, 27, 87, 73], ⟨357, true, (10157/50000)⟩⟩, ⟨.polynomial 71, [114, 37, 11, 99, 112, 19, 64], ⟨46, true, (8089/40000)⟩⟩, ⟨.polynomial 87, [24, 35, 17, 2, 46, 88, 68], ⟨578, true, (73947/500000)⟩⟩, ⟨.polynomial 72, [95, 41, 14, 93, 110, 21, 79], ⟨168, true, (40909/200000)⟩⟩, ⟨.polynomial 85, [96, 41, 15, 92, 111, 20, 80], ⟨689, true, (190509/1000000)⟩⟩]
def state30 : List Endpoint := [⟨689, true, (190509/1000000)⟩, ⟨168, true, (40909/200000)⟩, ⟨578, true, (73947/500000)⟩, ⟨46, true, (8089/40000)⟩, ⟨357, true, (10157/50000)⟩, ⟨257, true, (116591/1000000)⟩, ⟨47, true, (72097/500000)⟩, ⟨346, true, (154383/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [114, 84, 29, 52, 48, 38, 66], ⟨79, true, (16983/100000)⟩⟩, ⟨.polynomial 73, [115, 84, 61, 0, 113, 39, 77], ⟨379, true, (394/3125)⟩⟩, ⟨.polynomial 33, [106, 85, 52, 11, 29, 86, 66], ⟨279, true, (178091/1000000)⟩⟩, ⟨.polynomial 35, [116, 6, 10], ⟨34, true, (56201/125000)⟩⟩, ⟨.polynomial 38, [10, 41, 92], ⟨14, true, (211941/500000)⟩⟩, ⟨.polynomial 39, [11, 4, 14], ⟨49, true, (102251/250000)⟩⟩, ⟨.polynomial 42, [18, 107, 46], ⟨258, true, (188957/500000)⟩⟩, ⟨.polynomial 44, [18, 108, 8], ⟨128, true, (454111/1000000)⟩⟩]
def state31 : List Endpoint := [⟨128, true, (454111/1000000)⟩, ⟨258, true, (188957/500000)⟩, ⟨49, true, (102251/250000)⟩, ⟨14, true, (211941/500000)⟩, ⟨34, true, (56201/125000)⟩, ⟨279, true, (178091/1000000)⟩, ⟨379, true, (394/3125)⟩, ⟨79, true, (16983/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [109, 18, 8], ⟨289, true, (214583/500000)⟩⟩, ⟨.polynomial 46, [107, 7, 18], ⟨349, true, (460427/1000000)⟩⟩, ⟨.polynomial 47, [14, 8, 48], ⟨359, true, (115259/250000)⟩⟩, ⟨.polynomial 48, [99, 50, 19], ⟨148, true, (403631/1000000)⟩⟩, ⟨.polynomial 49, [51, 21, 95], ⟨489, true, (36887/100000)⟩⟩, ⟨.polynomial 74, [99, 15, 21], ⟨158, true, (74127/200000)⟩⟩, ⟨.polynomial 86, [43], ⟨13, true, (23293/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [97, 116, 123, 132, 14, 12, 98], ⟨679, true, (126259/1000000)⟩⟩]
def state32 : List Endpoint := [⟨679, true, (126259/1000000)⟩, ⟨13, true, (23293/62500)⟩, ⟨158, true, (74127/200000)⟩, ⟨489, true, (36887/100000)⟩, ⟨148, true, (403631/1000000)⟩, ⟨359, true, (115259/250000)⟩, ⟨349, true, (460427/1000000)⟩, ⟨289, true, (214583/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨679, true, (126259/1000000)⟩, ⟨13, true, (23293/62500)⟩, ⟨158, true, (74127/200000)⟩, ⟨489, true, (36887/100000)⟩, ⟨148, true, (403631/1000000)⟩, ⟨359, true, (115259/250000)⟩, ⟨349, true, (460427/1000000)⟩, ⟨289, true, (214583/500000)⟩, ⟨128, true, (454111/1000000)⟩, ⟨258, true, (188957/500000)⟩, ⟨49, true, (102251/250000)⟩, ⟨14, true, (211941/500000)⟩, ⟨34, true, (56201/125000)⟩, ⟨279, true, (178091/1000000)⟩, ⟨379, true, (394/3125)⟩, ⟨79, true, (16983/100000)⟩, ⟨168, true, (40909/200000)⟩, ⟨578, true, (73947/500000)⟩, ⟨46, true, (8089/40000)⟩, ⟨357, true, (10157/50000)⟩, ⟨257, true, (116591/1000000)⟩, ⟨47, true, (72097/500000)⟩, ⟨346, true, (154383/1000000)⟩, ⟨178, true, (129741/1000000)⟩, ⟨479, true, (4749/50000)⟩, ⟨126, true, (78283/500000)⟩, ⟨256, true, (101393/1000000)⟩, ⟨189, true, (57227/500000)⟩, ⟨139, true, (3329/25000)⟩, ⟨138, true, (234069/1000000)⟩, ⟨25, true, (184269/1000000)⟩, ⟨24, true, (231123/1000000)⟩, ⟨146, true, (89103/200000)⟩, ⟨248, true, (179849/500000)⟩, ⟨15, true, (23293/62500)⟩, ⟨39, true, (361107/1000000)⟩, ⟨37, true, (185221/500000)⟩, ⟨137, true, (533/2500)⟩, ⟨27, true, (71087/500000)⟩, ⟨17, true, (2917/15625)⟩, ⟨579, true, (16477/125000)⟩, ⟨16, true, (89029/500000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 34, 35, 39, 43, 45, 47, 48, 50, 51, 53, 54, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 78, 41, 95, 93, 82, 75], ⟨456, true, (2717/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [63, 78, 91, 96, 35, 80, 3], ⟨156, true, (102923/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 79, 92, 97, 93, 30, 29], ⟨169, true, (105501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 72, 42, 95, 34, 90, 89], ⟨247, true, (243719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 73, 43, 96, 22, 3, 36], ⟨467, true, (189329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [63, 45, 20, 97, 17, 87, 11], ⟨347, true, (240923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 28, 91, 95, 106, 7, 17], ⟨16, true, (90153/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 29, 92, 96, 45, 43, 28], ⟨67, true, (175103/1000000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (175103/1000000)⟩, ⟨16, true, (90153/500000)⟩, ⟨347, true, (240923/1000000)⟩, ⟨467, true, (189329/1000000)⟩, ⟨247, true, (243719/1000000)⟩, ⟨169, true, (105501/1000000)⟩, ⟨156, true, (102923/250000)⟩, ⟨456, true, (2717/20000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [65, 30, 93, 97, 105, 43, 18], ⟨69, true, (176523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 87, 34, 98, 42, 89, 13], ⟨468, true, (87553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [66, 88, 35, 99, 19, 53, 12], ⟨568, true, (36929/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [64, 51, 24, 31, 44, 84, 14], ⟨478, true, (22891/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 83, 49, 6, 17, 84, 80], ⟨579, true, (16527/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 0, 27, 32, 14, 47, 104], ⟨17, true, (4743/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [60, 80, 38, 2, 100, 22, 98], ⟨127, true, (210781/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 38, 32, 84, 57, 93, 92], ⟨367, true, (104321/1000000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (104321/1000000)⟩, ⟨127, true, (210781/1000000)⟩, ⟨17, true, (4743/25000)⟩, ⟨579, true, (16527/125000)⟩, ⟨478, true, (22891/125000)⟩, ⟨568, true, (36929/200000)⟩, ⟨468, true, (87553/500000)⟩, ⟨69, true, (176523/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [60, 82, 3, 33, 46, 114, 113], ⟨27, true, (71247/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 83, 4, 34, 96, 46, 45], ⟨137, true, (53509/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [62, 84, 5, 35, 16, 34, 15], ⟨167, true, (167699/1000000)⟩⟩, ⟨.polynomial 75, [114, 11, 3], ⟨37, true, (46553/125000)⟩⟩, ⟨.polynomial 0, [115, 11, 96], ⟨39, true, (362523/1000000)⟩⟩, ⟨.polynomial 53, [42, 7, 92], ⟨14, true, (213457/500000)⟩⟩, ⟨.polynomial 54, [114, 8, 91], ⟨15, true, (9393/25000)⟩⟩, ⟨.polynomial 76, [115, 38, 10], ⟨59, true, (197523/500000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (197523/500000)⟩, ⟨15, true, (9393/25000)⟩, ⟨14, true, (213457/500000)⟩, ⟨39, true, (362523/1000000)⟩, ⟨37, true, (46553/125000)⟩, ⟨167, true, (167699/1000000)⟩, ⟨137, true, (53509/250000)⟩, ⟨27, true, (71247/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨59, true, (197523/500000)⟩, ⟨15, true, (9393/25000)⟩, ⟨14, true, (213457/500000)⟩, ⟨39, true, (362523/1000000)⟩, ⟨37, true, (46553/125000)⟩, ⟨167, true, (167699/1000000)⟩, ⟨137, true, (53509/250000)⟩, ⟨27, true, (71247/500000)⟩, ⟨127, true, (210781/1000000)⟩, ⟨17, true, (4743/25000)⟩, ⟨579, true, (16527/125000)⟩, ⟨478, true, (22891/125000)⟩, ⟨568, true, (36929/200000)⟩, ⟨468, true, (87553/500000)⟩, ⟨69, true, (176523/1000000)⟩, ⟨16, true, (90153/500000)⟩, ⟨347, true, (240923/1000000)⟩, ⟨467, true, (189329/1000000)⟩, ⟨247, true, (243719/1000000)⟩, ⟨456, true, (2717/20000)⟩, ⟨679, true, (126259/1000000)⟩, ⟨13, true, (23293/62500)⟩, ⟨289, true, (214583/500000)⟩, ⟨128, true, (454111/1000000)⟩, ⟨279, true, (178091/1000000)⟩, ⟨379, true, (394/3125)⟩, ⟨257, true, (116591/1000000)⟩, ⟨178, true, (129741/1000000)⟩, ⟨479, true, (4749/50000)⟩, ⟨256, true, (101393/1000000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25, 31, 32, 37, 38, 44, 47, 48, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [73, 71, 13], ⟨248, true, (180553/500000)⟩⟩, ⟨.polynomial 77, [19, 25, 29], ⟨249, true, (51679/100000)⟩⟩, ⟨.polynomial 78, [28, 10, 59], ⟨125, true, (105093/250000)⟩⟩, ⟨.polynomial 56, [32, 74, 15], ⟨258, true, (189519/500000)⟩⟩, ⟨.polynomial 60, [63, 21, 9], ⟨146, true, (112507/250000)⟩⟩, ⟨.polynomial 61, [64, 16, 32], ⟨148, true, (405869/1000000)⟩⟩, ⟨.polynomial 79, [23, 34, 26], ⟨469, true, (51321/125000)⟩⟩, ⟨.polynomial 62, [18, 35, 61], ⟨489, true, (92777/250000)⟩⟩]
def state36 : List Endpoint := [⟨489, true, (92777/250000)⟩, ⟨469, true, (51321/125000)⟩, ⟨148, true, (405869/1000000)⟩, ⟨146, true, (112507/250000)⟩, ⟨258, true, (189519/500000)⟩, ⟨125, true, (105093/250000)⟩, ⟨249, true, (51679/100000)⟩, ⟨248, true, (180553/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [96, 7, 94, 82, 47], ⟨24, true, (115641/500000)⟩⟩, ⟨.polynomial 80, [97, 5, 95, 6, 48], ⟨25, true, (185103/1000000)⟩⟩, ⟨.polynomial 7, [31, 78, 92, 79, 62], ⟨138, true, (117451/500000)⟩⟩, ⟨.polynomial 64, [2, 5, 13, 10, 54], ⟨48, true, (141747/500000)⟩⟩, ⟨.polynomial 81, [33, 6, 14, 1, 50], ⟨18, true, (18013/62500)⟩⟩, ⟨.polynomial 11, [34, 69, 92, 80, 61], ⟨139, true, (134199/1000000)⟩⟩, ⟨.polynomial 82, [37, 69, 86, 41, 54], ⟨189, true, (116137/1000000)⟩⟩, ⟨.polynomial 66, [90, 98, 34, 104, 88, 99, 67], ⟨256, true, (20279/200000)⟩⟩]
def state37 : List Endpoint := [⟨256, true, (20279/200000)⟩, ⟨189, true, (116137/1000000)⟩, ⟨139, true, (134199/1000000)⟩, ⟨18, true, (18013/62500)⟩, ⟨48, true, (141747/500000)⟩, ⟨138, true, (117451/500000)⟩, ⟨25, true, (185103/1000000)⟩, ⟨24, true, (115641/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 12, [90, 99, 11, 105, 89, 37, 68], ⟨126, true, (157913/1000000)⟩⟩, ⟨.polynomial 83, [90, 20, 10, 106, 15, 100, 69], ⟨269, true, (147019/1000000)⟩⟩, ⟨.polynomial 84, [77, 18, 73, 99, 76, 98, 66], ⟨479, true, (19117/200000)⟩⟩, ⟨.polynomial 67, [73, 93, 4, 37, 74, 18, 61], ⟨178, true, (130367/1000000)⟩⟩, ⟨.polynomial 68, [89, 91, 15, 96, 86, 19, 59], ⟨346, true, (38763/250000)⟩⟩, ⟨.polynomial 24, [102, 27, 83, 42, 101, 90, 58], ⟨47, true, (145151/1000000)⟩⟩, ⟨.polynomial 69, [12, 81, 102, 96, 29, 85, 71], ⟨257, true, (29187/250000)⟩⟩, ⟨.polynomial 27, [107, 82, 103, 92, 27, 86, 72], ⟨357, true, (50869/250000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (50869/250000)⟩, ⟨257, true, (29187/250000)⟩, ⟨47, true, (145151/1000000)⟩, ⟨346, true, (38763/250000)⟩, ⟨178, true, (130367/1000000)⟩, ⟨479, true, (19117/200000)⟩, ⟨269, true, (147019/1000000)⟩, ⟨126, true, (157913/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 71, [112, 37, 11, 97, 110, 19, 63], ⟨46, true, (102327/500000)⟩⟩, ⟨.polynomial 87, [24, 35, 17, 2, 47, 87, 67], ⟨578, true, (29899/200000)⟩⟩, ⟨.polynomial 72, [94, 41, 14, 92, 108, 21, 78], ⟨168, true, (41349/200000)⟩⟩, ⟨.polynomial 85, [95, 41, 15, 91, 109, 20, 79], ⟨689, true, (192821/1000000)⟩⟩, ⟨.polynomial 32, [112, 83, 29, 53, 49, 38, 65], ⟨79, true, (2687/15625)⟩⟩, ⟨.polynomial 73, [113, 83, 60, 0, 111, 39, 76], ⟨379, true, (63241/500000)⟩⟩, ⟨.polynomial 33, [104, 84, 53, 11, 29, 85, 65], ⟨279, true, (89771/500000)⟩⟩, ⟨.polynomial 35, [114, 6, 10], ⟨34, true, (226353/500000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (226353/500000)⟩, ⟨279, true, (89771/500000)⟩, ⟨379, true, (63241/500000)⟩, ⟨79, true, (2687/15625)⟩, ⟨689, true, (192821/1000000)⟩, ⟨168, true, (41349/200000)⟩, ⟨578, true, (29899/200000)⟩, ⟨46, true, (102327/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [10, 41, 91], ⟨14, true, (427871/1000000)⟩⟩, ⟨.polynomial 39, [11, 4, 14], ⟨49, true, (12897/31250)⟩⟩, ⟨.polynomial 42, [18, 105, 46], ⟨258, true, (2369/6250)⟩⟩, ⟨.polynomial 44, [18, 106, 8], ⟨128, true, (228829/500000)⟩⟩, ⟨.polynomial 45, [107, 18, 8], ⟨289, true, (10821/25000)⟩⟩, ⟨.polynomial 46, [53, 7, 18], ⟨349, true, (46299/100000)⟩⟩, ⟨.polynomial 47, [14, 8, 48], ⟨359, true, (231087/500000)⟩⟩, ⟨.polynomial 48, [98, 50, 19], ⟨148, true, (81299/200000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (81299/200000)⟩, ⟨359, true, (231087/500000)⟩, ⟨349, true, (46299/100000)⟩, ⟨289, true, (10821/25000)⟩, ⟨128, true, (228829/500000)⟩, ⟨258, true, (2369/6250)⟩, ⟨49, true, (12897/31250)⟩, ⟨14, true, (427871/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [51, 21, 94], ⟨489, true, (371713/1000000)⟩⟩, ⟨.polynomial 74, [98, 15, 21], ⟨158, true, (186431/500000)⟩⟩, ⟨.polynomial 86, [43], ⟨13, true, (9393/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [96, 114, 121, 130, 14, 12, 97], ⟨679, true, (31749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [95, 110, 59, 127, 125, 114, 107], ⟨456, true, (135857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [95, 110, 123, 128, 124, 31, 30], ⟨169, true, (53027/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [94, 103, 55, 126, 37, 121, 120], ⟨247, true, (243741/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [95, 104, 56, 127, 22, 2, 42], ⟨467, true, (190321/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (190321/1000000)⟩, ⟨247, true, (243741/1000000)⟩, ⟨169, true, (53027/500000)⟩, ⟨456, true, (135857/1000000)⟩, ⟨679, true, (31749/250000)⟩, ⟨13, true, (9393/25000)⟩, ⟨158, true, (186431/500000)⟩, ⟨489, true, (371713/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨467, true, (190321/1000000)⟩, ⟨247, true, (243741/1000000)⟩, ⟨169, true, (53027/500000)⟩, ⟨456, true, (135857/1000000)⟩, ⟨679, true, (31749/250000)⟩, ⟨13, true, (9393/25000)⟩, ⟨158, true, (186431/500000)⟩, ⟨489, true, (371713/1000000)⟩, ⟨148, true, (81299/200000)⟩, ⟨359, true, (231087/500000)⟩, ⟨349, true, (46299/100000)⟩, ⟨289, true, (10821/25000)⟩, ⟨128, true, (228829/500000)⟩, ⟨258, true, (2369/6250)⟩, ⟨49, true, (12897/31250)⟩, ⟨14, true, (427871/1000000)⟩, ⟨34, true, (226353/500000)⟩, ⟨279, true, (89771/500000)⟩, ⟨379, true, (63241/500000)⟩, ⟨79, true, (2687/15625)⟩, ⟨168, true, (41349/200000)⟩, ⟨578, true, (29899/200000)⟩, ⟨357, true, (50869/250000)⟩, ⟨257, true, (29187/250000)⟩, ⟨47, true, (145151/1000000)⟩, ⟨346, true, (38763/250000)⟩, ⟨178, true, (130367/1000000)⟩, ⟨479, true, (19117/200000)⟩, ⟨126, true, (157913/1000000)⟩, ⟨256, true, (20279/200000)⟩, ⟨139, true, (134199/1000000)⟩, ⟨138, true, (117451/500000)⟩, ⟨25, true, (185103/1000000)⟩, ⟨146, true, (112507/250000)⟩, ⟨248, true, (180553/500000)⟩, ⟨15, true, (9393/25000)⟩, ⟨39, true, (362523/1000000)⟩, ⟨37, true, (46553/125000)⟩, ⟨137, true, (53509/250000)⟩, ⟨27, true, (71247/500000)⟩, ⟨579, true, (16527/125000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 34, 37, 38, 43, 47, 49, 51, 52, 54, 55, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [57, 40, 19, 91, 16, 81, 10], ⟨347, true, (242109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 26, 85, 89, 100, 6, 16], ⟨16, true, (18131/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 27, 86, 90, 41, 39, 26], ⟨67, true, (21969/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [59, 28, 87, 91, 99, 39, 17], ⟨69, true, (35451/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 81, 32, 92, 38, 83, 12], ⟨468, true, (87857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [60, 82, 33, 93, 18, 47, 11], ⟨568, true, (92561/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [58, 46, 23, 29, 40, 78, 13], ⟨478, true, (184023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 77, 45, 6, 16, 78, 74], ⟨579, true, (132337/1000000)⟩⟩]
def state42 : List Endpoint := [⟨579, true, (132337/1000000)⟩, ⟨478, true, (184023/1000000)⟩, ⟨568, true, (92561/500000)⟩, ⟨468, true, (87857/500000)⟩, ⟨69, true, (35451/200000)⟩, ⟨67, true, (21969/125000)⟩, ⟨16, true, (18131/100000)⟩, ⟨347, true, (242109/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 0, 26, 30, 13, 43, 98], ⟨17, true, (95483/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [54, 74, 36, 2, 94, 21, 92], ⟨127, true, (211623/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 75, 37, 3, 43, 30, 12], ⟨167, true, (21113/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 37, 32, 79, 52, 88, 87], ⟨367, true, (167/1600)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [55, 77, 4, 33, 44, 109, 108], ⟨27, true, (35661/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 78, 5, 34, 91, 44, 43], ⟨137, true, (53727/250000)⟩⟩, ⟨.polynomial 75, [108, 11, 2], ⟨37, true, (373127/1000000)⟩⟩, ⟨.polynomial 0, [109, 11, 90], ⟨39, true, (72651/200000)⟩⟩]
def state43 : List Endpoint := [⟨39, true, (72651/200000)⟩, ⟨37, true, (373127/1000000)⟩, ⟨137, true, (53727/250000)⟩, ⟨27, true, (35661/250000)⟩, ⟨367, true, (167/1600)⟩, ⟨167, true, (21113/125000)⟩, ⟨127, true, (211623/1000000)⟩, ⟨17, true, (95483/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [40, 7, 86], ⟨14, true, (429117/1000000)⟩⟩, ⟨.polynomial 54, [108, 8, 85], ⟨15, true, (188483/500000)⟩⟩, ⟨.polynomial 76, [109, 37, 10], ⟨59, true, (79461/200000)⟩⟩, ⟨.polynomial 55, [103, 101, 14], ⟨248, true, (180857/500000)⟩⟩, ⟨.polynomial 77, [21, 37, 47], ⟨249, true, (129717/250000)⟩⟩, ⟨.polynomial 78, [44, 11, 89], ⟨125, true, (421371/1000000)⟩⟩, ⟨.polynomial 56, [51, 104, 16], ⟨258, true, (379517/1000000)⟩⟩, ⟨.polynomial 60, [93, 23, 12], ⟨146, true, (18089/40000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (18089/40000)⟩, ⟨258, true, (379517/1000000)⟩, ⟨125, true, (421371/1000000)⟩, ⟨249, true, (129717/250000)⟩, ⟨248, true, (180857/500000)⟩, ⟨59, true, (79461/200000)⟩, ⟨15, true, (188483/500000)⟩, ⟨14, true, (429117/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨146, true, (18089/40000)⟩, ⟨258, true, (379517/1000000)⟩, ⟨125, true, (421371/1000000)⟩, ⟨249, true, (129717/250000)⟩, ⟨248, true, (180857/500000)⟩, ⟨59, true, (79461/200000)⟩, ⟨15, true, (188483/500000)⟩, ⟨14, true, (429117/1000000)⟩, ⟨39, true, (72651/200000)⟩, ⟨37, true, (373127/1000000)⟩, ⟨137, true, (53727/250000)⟩, ⟨27, true, (35661/250000)⟩, ⟨17, true, (95483/500000)⟩, ⟨579, true, (132337/1000000)⟩, ⟨478, true, (184023/1000000)⟩, ⟨568, true, (92561/500000)⟩, ⟨468, true, (87857/500000)⟩, ⟨69, true, (35451/200000)⟩, ⟨16, true, (18131/100000)⟩, ⟨347, true, (242109/1000000)⟩, ⟨467, true, (190321/1000000)⟩, ⟨247, true, (243741/1000000)⟩, ⟨456, true, (135857/1000000)⟩, ⟨679, true, (31749/250000)⟩, ⟨13, true, (9393/25000)⟩, ⟨289, true, (10821/25000)⟩, ⟨128, true, (228829/500000)⟩, ⟨379, true, (63241/500000)⟩, ⟨178, true, (130367/1000000)⟩, ⟨479, true, (19117/200000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 35, 36, 42, 50, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [59, 14, 28], ⟨148, true, (40739/100000)⟩⟩, ⟨.polynomial 79, [21, 30, 24], ⟨469, true, (206451/500000)⟩⟩, ⟨.polynomial 62, [16, 31, 56], ⟨489, true, (5822/15625)⟩⟩, ⟨.polynomial 4, [91, 7, 89, 77, 42], ⟨24, true, (231351/1000000)⟩⟩, ⟨.polynomial 80, [92, 5, 90, 6, 43], ⟨25, true, (37099/200000)⟩⟩, ⟨.polynomial 7, [29, 73, 87, 74, 57], ⟨138, true, (14703/62500)⟩⟩, ⟨.polynomial 64, [2, 5, 13, 10, 49], ⟨48, true, (17821/62500)⟩⟩, ⟨.polynomial 81, [31, 6, 14, 1, 45], ⟨18, true, (72759/250000)⟩⟩]
def state45 : List Endpoint := [⟨18, true, (72759/250000)⟩, ⟨48, true, (17821/62500)⟩, ⟨138, true, (14703/62500)⟩, ⟨25, true, (37099/200000)⟩, ⟨24, true, (231351/1000000)⟩, ⟨489, true, (5822/15625)⟩, ⟨469, true, (206451/500000)⟩, ⟨148, true, (40739/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 11, [32, 64, 87, 75, 56], ⟨139, true, (13463/100000)⟩⟩, ⟨.polynomial 82, [35, 64, 81, 37, 49], ⟨189, true, (116967/1000000)⟩⟩, ⟨.polynomial 66, [85, 93, 32, 99, 83, 94, 62], ⟨256, true, (25349/250000)⟩⟩, ⟨.polynomial 12, [85, 94, 11, 100, 84, 35, 63], ⟨126, true, (158509/1000000)⟩⟩, ⟨.polynomial 83, [85, 20, 10, 101, 15, 95, 64], ⟨269, true, (73803/500000)⟩⟩, ⟨.polynomial 84, [72, 18, 68, 94, 71, 93, 61], ⟨479, true, (95907/1000000)⟩⟩, ⟨.polynomial 67, [68, 88, 4, 35, 69, 18, 56], ⟨178, true, (26133/200000)⟩⟩, ⟨.polynomial 68, [84, 86, 15, 91, 81, 19, 54], ⟨346, true, (19421/125000)⟩⟩]
def state46 : List Endpoint := [⟨346, true, (19421/125000)⟩, ⟨178, true, (26133/200000)⟩, ⟨479, true, (95907/1000000)⟩, ⟨269, true, (73803/500000)⟩, ⟨126, true, (158509/1000000)⟩, ⟨256, true, (25349/250000)⟩, ⟨189, true, (116967/1000000)⟩, ⟨139, true, (13463/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 24, [97, 26, 78, 40, 96, 85, 53], ⟨47, true, (145659/1000000)⟩⟩, ⟨.polynomial 69, [12, 76, 97, 91, 28, 80, 66], ⟨257, true, (58411/500000)⟩⟩, ⟨.polynomial 27, [102, 77, 98, 87, 27, 81, 67], ⟨357, true, (40719/200000)⟩⟩, ⟨.polynomial 71, [107, 35, 11, 92, 105, 19, 58], ⟨46, true, (102893/500000)⟩⟩, ⟨.polynomial 87, [24, 33, 17, 2, 45, 82, 62], ⟨578, true, (75129/500000)⟩⟩, ⟨.polynomial 72, [89, 39, 14, 87, 103, 21, 73], ⟨168, true, (103899/500000)⟩⟩, ⟨.polynomial 85, [90, 39, 15, 86, 104, 20, 74], ⟨689, true, (193889/1000000)⟩⟩, ⟨.polynomial 32, [107, 78, 29, 50, 47, 36, 60], ⟨79, true, (34567/200000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (34567/200000)⟩, ⟨689, true, (193889/1000000)⟩, ⟨168, true, (103899/500000)⟩, ⟨578, true, (75129/500000)⟩, ⟨46, true, (102893/500000)⟩, ⟨357, true, (40719/200000)⟩, ⟨257, true, (58411/500000)⟩, ⟨47, true, (145659/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [108, 78, 55, 0, 106, 37, 71], ⟨379, true, (126631/1000000)⟩⟩, ⟨.polynomial 33, [99, 79, 51, 11, 29, 80, 60], ⟨279, true, (22537/125000)⟩⟩, ⟨.polynomial 35, [109, 6, 10], ⟨34, true, (227077/500000)⟩⟩, ⟨.polynomial 38, [10, 39, 86], ⟨14, true, (3437/8000)⟩⟩, ⟨.polynomial 39, [11, 4, 14], ⟨49, true, (414401/1000000)⟩⟩, ⟨.polynomial 42, [18, 100, 44], ⟨258, true, (189759/500000)⟩⟩, ⟨.polynomial 44, [18, 101, 8], ⟨128, true, (459307/1000000)⟩⟩, ⟨.polynomial 45, [102, 18, 8], ⟨289, true, (86899/200000)⟩⟩]
def state48 : List Endpoint := [⟨289, true, (86899/200000)⟩, ⟨128, true, (459307/1000000)⟩, ⟨258, true, (189759/500000)⟩, ⟨49, true, (414401/1000000)⟩, ⟨14, true, (3437/8000)⟩, ⟨34, true, (227077/500000)⟩, ⟨279, true, (22537/125000)⟩, ⟨379, true, (126631/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 46, [51, 7, 18], ⟨349, true, (464647/1000000)⟩⟩, ⟨.polynomial 47, [14, 8, 46], ⟨359, true, (462563/1000000)⟩⟩, ⟨.polynomial 48, [93, 48, 19], ⟨148, true, (50961/125000)⟩⟩, ⟨.polynomial 49, [49, 21, 89], ⟨489, true, (37293/100000)⟩⟩, ⟨.polynomial 74, [93, 15, 21], ⟨158, true, (373923/1000000)⟩⟩, ⟨.polynomial 86, [43], ⟨13, true, (188483/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [91, 109, 116, 125, 14, 12, 92], ⟨679, true, (127329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [90, 105, 57, 122, 120, 109, 102], ⟨456, true, (6793/50000)⟩⟩]
def state49 : List Endpoint := [⟨456, true, (6793/50000)⟩, ⟨679, true, (127329/1000000)⟩, ⟨13, true, (188483/500000)⟩, ⟨158, true, (373923/1000000)⟩, ⟨489, true, (37293/100000)⟩, ⟨148, true, (50961/125000)⟩, ⟨359, true, (462563/1000000)⟩, ⟨349, true, (464647/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [90, 105, 118, 123, 119, 31, 30], ⟨169, true, (10631/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [89, 98, 53, 121, 37, 116, 115], ⟨247, true, (243751/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [90, 99, 54, 122, 22, 2, 42], ⟨467, true, (190797/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [89, 56, 19, 123, 16, 113, 10], ⟨347, true, (121349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [89, 28, 117, 121, 132, 6, 16], ⟨16, true, (181739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [90, 29, 118, 122, 56, 54, 28], ⟨67, true, (5501/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [91, 30, 119, 123, 131, 54, 17], ⟨69, true, (88801/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [91, 113, 35, 124, 51, 115, 12], ⟨468, true, (17597/100000)⟩⟩]
def state50 : List Endpoint := [⟨468, true, (17597/100000)⟩, ⟨69, true, (88801/500000)⟩, ⟨67, true, (5501/31250)⟩, ⟨16, true, (181739/1000000)⟩, ⟨347, true, (121349/500000)⟩, ⟨467, true, (190797/1000000)⟩, ⟨247, true, (243751/1000000)⟩, ⟨169, true, (10631/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨468, true, (17597/100000)⟩, ⟨69, true, (88801/500000)⟩, ⟨67, true, (5501/31250)⟩, ⟨16, true, (181739/1000000)⟩, ⟨347, true, (121349/500000)⟩, ⟨467, true, (190797/1000000)⟩, ⟨247, true, (243751/1000000)⟩, ⟨169, true, (10631/100000)⟩, ⟨679, true, (127329/1000000)⟩, ⟨13, true, (188483/500000)⟩, ⟨158, true, (373923/1000000)⟩, ⟨489, true, (37293/100000)⟩, ⟨359, true, (462563/1000000)⟩, ⟨289, true, (86899/200000)⟩, ⟨128, true, (459307/1000000)⟩, ⟨258, true, (189759/500000)⟩, ⟨279, true, (22537/125000)⟩, ⟨379, true, (126631/1000000)⟩, ⟨79, true, (34567/200000)⟩, ⟨168, true, (103899/500000)⟩, ⟨578, true, (75129/500000)⟩, ⟨357, true, (40719/200000)⟩, ⟨257, true, (58411/500000)⟩, ⟨47, true, (145659/1000000)⟩, ⟨178, true, (26133/200000)⟩, ⟨479, true, (95907/1000000)⟩, ⟨126, true, (158509/1000000)⟩, ⟨256, true, (25349/250000)⟩, ⟨139, true, (13463/100000)⟩, ⟨138, true, (14703/62500)⟩, ⟨25, true, (37099/200000)⟩, ⟨146, true, (18089/40000)⟩, ⟨248, true, (180857/500000)⟩, ⟨15, true, (188483/500000)⟩, ⟨137, true, (53727/250000)⟩, ⟨579, true, (132337/1000000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 22, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 48, 52, 54, 58, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [50, 72, 26, 83, 15, 37, 10], ⟨568, true, (185341/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [48, 36, 17, 23, 33, 68, 12], ⟨478, true, (23049/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 67, 36, 6, 14, 68, 64], ⟨579, true, (66189/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 0, 20, 24, 12, 36, 88], ⟨17, true, (19147/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [44, 64, 29, 2, 84, 18, 82], ⟨127, true, (212039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [45, 65, 30, 3, 36, 24, 12], ⟨167, true, (169597/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 30, 26, 69, 42, 78, 77], ⟨367, true, (104401/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [45, 67, 4, 27, 37, 99, 98], ⟨27, true, (14271/100000)⟩⟩]
def state51 : List Endpoint := [⟨27, true, (14271/100000)⟩, ⟨367, true, (104401/1000000)⟩, ⟨167, true, (169597/1000000)⟩, ⟨127, true, (212039/1000000)⟩, ⟨17, true, (19147/100000)⟩, ⟨579, true, (66189/500000)⟩, ⟨478, true, (23049/125000)⟩, ⟨568, true, (185341/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 68, 5, 28, 81, 37, 36], ⟨137, true, (215269/1000000)⟩⟩, ⟨.polynomial 75, [98, 11, 2], ⟨37, true, (373433/1000000)⟩⟩, ⟨.polynomial 0, [99, 11, 80], ⟨39, true, (181801/500000)⟩⟩, ⟨.polynomial 53, [34, 7, 76], ⟨14, true, (430129/1000000)⟩⟩, ⟨.polynomial 54, [98, 8, 75], ⟨15, true, (37747/100000)⟩⟩, ⟨.polynomial 76, [99, 31, 10], ⟨59, true, (398213/1000000)⟩⟩, ⟨.polynomial 55, [93, 91, 14], ⟨248, true, (36197/100000)⟩⟩, ⟨.polynomial 77, [21, 31, 40], ⟨249, true, (259977/500000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (259977/500000)⟩, ⟨248, true, (36197/100000)⟩, ⟨59, true, (398213/1000000)⟩, ⟨15, true, (37747/100000)⟩, ⟨14, true, (430129/1000000)⟩, ⟨39, true, (181801/500000)⟩, ⟨37, true, (373433/1000000)⟩, ⟨137, true, (215269/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [38, 11, 79], ⟨125, true, (421861/1000000)⟩⟩, ⟨.polynomial 56, [44, 94, 16], ⟨258, true, (379737/1000000)⟩⟩, ⟨.polynomial 60, [83, 23, 12], ⟨146, true, (226697/500000)⟩⟩, ⟨.polynomial 61, [84, 17, 43], ⟨148, true, (408057/1000000)⟩⟩, ⟨.polynomial 79, [25, 45, 28], ⟨469, true, (414033/1000000)⟩⟩, ⟨.polynomial 62, [19, 46, 81], ⟨489, true, (373299/1000000)⟩⟩, ⟨.polynomial 4, [116, 7, 114, 102, 67], ⟨24, true, (11569/50000)⟩⟩, ⟨.polynomial 80, [117, 5, 115, 6, 68], ⟨25, true, (92843/500000)⟩⟩]
def state53 : List Endpoint := [⟨25, true, (92843/500000)⟩, ⟨24, true, (11569/50000)⟩, ⟨489, true, (373299/1000000)⟩, ⟨469, true, (414033/1000000)⟩, ⟨148, true, (408057/1000000)⟩, ⟨146, true, (226697/500000)⟩, ⟨258, true, (379737/1000000)⟩, ⟨125, true, (421861/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 7, [33, 98, 112, 99, 82], ⟨138, true, (23539/100000)⟩⟩, ⟨.polynomial 64, [2, 5, 13, 10, 74], ⟨48, true, (28587/100000)⟩⟩, ⟨.polynomial 81, [35, 6, 14, 1, 70], ⟨18, true, (292249/1000000)⟩⟩, ⟨.polynomial 11, [36, 89, 112, 100, 81], ⟨139, true, (134807/1000000)⟩⟩, ⟨.polynomial 82, [42, 89, 106, 52, 74], ⟨189, true, (58677/500000)⟩⟩, ⟨.polynomial 12, [109, 118, 10, 124, 108, 38, 87], ⟨126, true, (31757/200000)⟩⟩, ⟨.polynomial 83, [109, 19, 9, 125, 14, 119, 88], ⟨269, true, (73949/500000)⟩⟩, ⟨.polynomial 84, [96, 17, 92, 118, 95, 117, 85], ⟨479, true, (24009/250000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (24009/250000)⟩, ⟨269, true, (73949/500000)⟩, ⟨126, true, (31757/200000)⟩, ⟨189, true, (58677/500000)⟩, ⟨139, true, (134807/1000000)⟩, ⟨18, true, (292249/1000000)⟩, ⟨48, true, (28587/100000)⟩, ⟨138, true, (23539/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨479, true, (24009/250000)⟩, ⟨269, true, (73949/500000)⟩, ⟨126, true, (31757/200000)⟩, ⟨189, true, (58677/500000)⟩, ⟨139, true, (134807/1000000)⟩, ⟨18, true, (292249/1000000)⟩, ⟨48, true, (28587/100000)⟩, ⟨138, true, (23539/100000)⟩, ⟨25, true, (92843/500000)⟩, ⟨24, true, (11569/50000)⟩, ⟨489, true, (373299/1000000)⟩, ⟨469, true, (414033/1000000)⟩, ⟨146, true, (226697/500000)⟩, ⟨258, true, (379737/1000000)⟩, ⟨248, true, (36197/100000)⟩, ⟨15, true, (37747/100000)⟩, ⟨39, true, (181801/500000)⟩, ⟨37, true, (373433/1000000)⟩, ⟨137, true, (215269/1000000)⟩, ⟨27, true, (14271/100000)⟩, ⟨17, true, (19147/100000)⟩, ⟨579, true, (66189/500000)⟩, ⟨478, true, (23049/125000)⟩, ⟨468, true, (17597/100000)⟩, ⟨69, true, (88801/500000)⟩, ⟨16, true, (181739/1000000)⟩, ⟨347, true, (121349/500000)⟩, ⟨247, true, (243751/1000000)⟩, ⟨13, true, (188483/500000)⟩, ⟨289, true, (86899/200000)⟩, ⟨128, true, (459307/1000000)⟩, ⟨379, true, (126631/1000000)⟩, ⟨256, true, (25349/250000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨28, false, (452760789881/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 21, 22, 23, 24, 28, 29, 30, 32, 33, 35, 36, 38, 41, 45, 46, 49, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 67, [57, 77, 3, 27, 58, 14, 45], ⟨178, true, (130801/1000000)⟩⟩, ⟨.polynomial 68, [73, 75, 13, 80, 70, 15, 43], ⟨346, true, (155529/1000000)⟩⟩, ⟨.polynomial 24, [86, 20, 67, 30, 85, 74, 42], ⟨47, true, (36467/250000)⟩⟩, ⟨.polynomial 69, [11, 65, 86, 80, 22, 69, 55], ⟨257, true, (116857/1000000)⟩⟩, ⟨.polynomial 27, [91, 66, 87, 76, 21, 70, 56], ⟨357, true, (203647/1000000)⟩⟩, ⟨.polynomial 71, [96, 28, 10, 81, 94, 17, 47], ⟨46, true, (51587/250000)⟩⟩, ⟨.polynomial 87, [20, 27, 16, 2, 35, 71, 51], ⟨578, true, (37649/250000)⟩⟩, ⟨.polynomial 72, [78, 32, 13, 76, 92, 19, 62], ⟨168, true, (20833/100000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (20833/100000)⟩, ⟨578, true, (37649/250000)⟩, ⟨46, true, (51587/250000)⟩, ⟨357, true, (203647/1000000)⟩, ⟨257, true, (116857/1000000)⟩, ⟨47, true, (36467/250000)⟩, ⟨346, true, (155529/1000000)⟩, ⟨178, true, (130801/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 85, [79, 32, 14, 75, 93, 19, 63], ⟨689, true, (194399/1000000)⟩⟩, ⟨.polynomial 32, [96, 67, 24, 40, 37, 30, 49], ⟨79, true, (8659/50000)⟩⟩, ⟨.polynomial 73, [97, 67, 44, 0, 95, 31, 60], ⟨379, true, (3959/31250)⟩⟩, ⟨.polynomial 33, [88, 68, 41, 11, 25, 69, 49], ⟨279, true, (180631/1000000)⟩⟩, ⟨.polynomial 35, [98, 6, 10], ⟨34, true, (454877/1000000)⟩⟩, ⟨.polynomial 38, [10, 33, 75], ⟨14, true, (215169/500000)⟩⟩, ⟨.polynomial 39, [11, 4, 14], ⟨49, true, (103771/250000)⟩⟩, ⟨.polynomial 44, [17, 89, 7], ⟨128, true, (92023/200000)⟩⟩]
def state56 : List Endpoint := [⟨128, true, (92023/200000)⟩, ⟨49, true, (103771/250000)⟩, ⟨14, true, (215169/500000)⟩, ⟨34, true, (454877/1000000)⟩, ⟨279, true, (180631/1000000)⟩, ⟨379, true, (3959/31250)⟩, ⟨79, true, (8659/50000)⟩, ⟨689, true, (194399/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [90, 17, 7], ⟨289, true, (435297/1000000)⟩⟩, ⟨.polynomial 46, [43, 6, 17], ⟨349, true, (232711/500000)⟩⟩, ⟨.polynomial 47, [13, 7, 39], ⟨359, true, (462713/1000000)⟩⟩, ⟨.polynomial 48, [81, 41, 18], ⟨148, true, (408193/1000000)⟩⟩, ⟨.polynomial 49, [42, 20, 77], ⟨489, true, (93357/250000)⟩⟩, ⟨.polynomial 74, [81, 14, 20], ⟨158, true, (374397/1000000)⟩⟩, ⟨.polynomial 86, [37], ⟨13, true, (37747/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [79, 97, 104, 113, 13, 11, 80], ⟨679, true, (127469/1000000)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (127469/1000000)⟩, ⟨13, true, (37747/100000)⟩, ⟨158, true, (374397/1000000)⟩, ⟨489, true, (93357/250000)⟩, ⟨148, true, (408193/1000000)⟩, ⟨359, true, (462713/1000000)⟩, ⟨349, true, (232711/500000)⟩, ⟨289, true, (435297/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 93, 49, 110, 108, 97, 90], ⟨456, true, (135861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [78, 93, 106, 111, 107, 29, 28], ⟨169, true, (13303/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 86, 46, 109, 35, 104, 103], ⟨247, true, (48751/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [78, 87, 47, 110, 21, 2, 39], ⟨467, true, (47761/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [77, 49, 18, 111, 15, 101, 10], ⟨347, true, (9719/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 27, 105, 109, 120, 6, 15], ⟨16, true, (181913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 28, 106, 110, 49, 47, 27], ⟨67, true, (176153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [79, 29, 107, 111, 119, 47, 16], ⟨69, true, (177749/1000000)⟩⟩]
def state58 : List Endpoint := [⟨69, true, (177749/1000000)⟩, ⟨67, true, (176153/1000000)⟩, ⟨16, true, (181913/1000000)⟩, ⟨347, true, (9719/40000)⟩, ⟨467, true, (47761/250000)⟩, ⟨247, true, (48751/200000)⟩, ⟨169, true, (13303/125000)⟩, ⟨456, true, (135861/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [79, 101, 34, 112, 46, 103, 12], ⟨468, true, (88039/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [80, 102, 35, 113, 46, 67, 11], ⟨568, true, (185439/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [78, 55, 22, 30, 48, 98, 13], ⟨478, true, (184543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 97, 53, 6, 16, 98, 94], ⟨579, true, (66197/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [75, 0, 25, 31, 13, 51, 118], ⟨17, true, (191673/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [74, 94, 37, 2, 114, 21, 112], ⟨127, true, (53057/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [75, 95, 38, 3, 50, 30, 12], ⟨167, true, (8497/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 38, 32, 99, 72, 108, 107], ⟨367, true, (104413/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (104413/1000000)⟩, ⟨167, true, (8497/50000)⟩, ⟨127, true, (53057/250000)⟩, ⟨17, true, (191673/1000000)⟩, ⟨579, true, (66197/500000)⟩, ⟨478, true, (184543/1000000)⟩, ⟨568, true, (185439/1000000)⟩, ⟨468, true, (88039/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨367, true, (104413/1000000)⟩, ⟨167, true, (8497/50000)⟩, ⟨127, true, (53057/250000)⟩, ⟨17, true, (191673/1000000)⟩, ⟨579, true, (66197/500000)⟩, ⟨478, true, (184543/1000000)⟩, ⟨568, true, (185439/1000000)⟩, ⟨468, true, (88039/500000)⟩, ⟨69, true, (177749/1000000)⟩, ⟨67, true, (176153/1000000)⟩, ⟨16, true, (181913/1000000)⟩, ⟨347, true, (9719/40000)⟩, ⟨467, true, (47761/250000)⟩, ⟨247, true, (48751/200000)⟩, ⟨679, true, (127469/1000000)⟩, ⟨13, true, (37747/100000)⟩, ⟨289, true, (435297/1000000)⟩, ⟨128, true, (92023/200000)⟩, ⟨279, true, (180631/1000000)⟩, ⟨379, true, (3959/31250)⟩, ⟨79, true, (8659/50000)⟩, ⟨578, true, (37649/250000)⟩, ⟨257, true, (116857/1000000)⟩, ⟨47, true, (36467/250000)⟩, ⟨178, true, (130801/1000000)⟩, ⟨479, true, (24009/250000)⟩, ⟨139, true, (134807/1000000)⟩, ⟨138, true, (23539/100000)⟩, ⟨25, true, (92843/500000)⟩, ⟨256, true, (25349/250000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 23, 24, 28, 29, 30, 33, 36, 37, 39, 40, 44, 47, 48, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [32, 53, 4, 21, 28, 85, 84], ⟨27, true, (142741/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 54, 5, 22, 67, 28, 27], ⟨137, true, (215417/1000000)⟩⟩, ⟨.polynomial 75, [84, 11, 2], ⟨37, true, (186783/500000)⟩⟩, ⟨.polynomial 0, [85, 11, 66], ⟨39, true, (363749/1000000)⟩⟩, ⟨.polynomial 53, [27, 7, 62], ⟨14, true, (430541/1000000)⟩⟩, ⟨.polynomial 54, [84, 8, 61], ⟨15, true, (377673/1000000)⟩⟩, ⟨.polynomial 76, [85, 26, 10], ⟨59, true, (199287/500000)⟩⟩, ⟨.polynomial 55, [79, 77, 14], ⟨248, true, (181039/500000)⟩⟩]
def state60 : List Endpoint := [⟨248, true, (181039/500000)⟩, ⟨59, true, (199287/500000)⟩, ⟨15, true, (377673/1000000)⟩, ⟨14, true, (430541/1000000)⟩, ⟨39, true, (363749/1000000)⟩, ⟨37, true, (186783/500000)⟩, ⟨137, true, (215417/1000000)⟩, ⟨27, true, (142741/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [21, 26, 33], ⟨249, true, (260211/500000)⟩⟩, ⟨.polynomial 78, [31, 11, 65], ⟨125, true, (84417/200000)⟩⟩, ⟨.polynomial 56, [39, 80, 16], ⟨258, true, (75967/200000)⟩⟩, ⟨.polynomial 60, [69, 23, 12], ⟨146, true, (14187/31250)⟩⟩, ⟨.polynomial 61, [70, 17, 36], ⟨148, true, (51043/125000)⟩⟩, ⟨.polynomial 79, [25, 38, 27], ⟨469, true, (414549/1000000)⟩⟩, ⟨.polynomial 62, [19, 39, 67], ⟨489, true, (373579/1000000)⟩⟩, ⟨.polynomial 4, [101, 7, 100, 88, 54], ⟨24, true, (7231/31250)⟩⟩]
def state61 : List Endpoint := [⟨24, true, (7231/31250)⟩, ⟨489, true, (373579/1000000)⟩, ⟨469, true, (414549/1000000)⟩, ⟨148, true, (51043/125000)⟩, ⟨146, true, (14187/31250)⟩, ⟨258, true, (75967/200000)⟩, ⟨125, true, (84417/200000)⟩, ⟨249, true, (260211/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 80, [102, 5, 101, 6, 55], ⟨25, true, (185773/1000000)⟩⟩, ⟨.polynomial 7, [32, 84, 98, 85, 69], ⟨138, true, (235447/1000000)⟩⟩, ⟨.polynomial 64, [2, 5, 13, 10, 61], ⟨48, true, (11447/40000)⟩⟩, ⟨.polynomial 81, [34, 6, 14, 1, 57], ⟨18, true, (73187/250000)⟩⟩, ⟨.polynomial 11, [35, 75, 98, 86, 68], ⟨139, true, (134879/1000000)⟩⟩, ⟨.polynomial 82, [38, 75, 92, 45, 61], ⟨189, true, (58771/500000)⟩⟩, ⟨.polynomial 12, [95, 104, 10, 109, 94, 37, 74], ⟨126, true, (158909/1000000)⟩⟩, ⟨.polynomial 83, [95, 19, 9, 110, 14, 105, 75], ⟨269, true, (148027/1000000)⟩⟩]
def state62 : List Endpoint := [⟨269, true, (148027/1000000)⟩, ⟨126, true, (158909/1000000)⟩, ⟨189, true, (58771/500000)⟩, ⟨139, true, (134879/1000000)⟩, ⟨18, true, (73187/250000)⟩, ⟨48, true, (11447/40000)⟩, ⟨138, true, (235447/1000000)⟩, ⟨25, true, (185773/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 84, [82, 17, 78, 104, 81, 103, 72], ⟨479, true, (96087/1000000)⟩⟩, ⟨.polynomial 67, [78, 98, 3, 38, 79, 17, 67], ⟨178, true, (26173/200000)⟩⟩, ⟨.polynomial 68, [94, 96, 14, 101, 91, 18, 65], ⟨346, true, (19451/125000)⟩⟩, ⟨.polynomial 24, [107, 25, 88, 42, 106, 95, 64], ⟨47, true, (145953/1000000)⟩⟩, ⟨.polynomial 88, [83, 110, 106, 58, 21, 93, 76], ⟨369, true, (18601/200000)⟩⟩, ⟨.polynomial 69, [12, 87, 108, 102, 28, 91, 78], ⟨257, true, (116873/1000000)⟩⟩, ⟨.polynomial 27, [113, 88, 109, 98, 27, 92, 79], ⟨357, true, (20367/100000)⟩⟩, ⟨.polynomial 71, [117, 38, 11, 103, 116, 19, 70], ⟨46, true, (25827/125000)⟩⟩]
def state63 : List Endpoint := [⟨46, true, (25827/125000)⟩, ⟨357, true, (20367/100000)⟩, ⟨257, true, (116873/1000000)⟩, ⟨369, true, (18601/200000)⟩, ⟨47, true, (145953/1000000)⟩, ⟨346, true, (19451/125000)⟩, ⟨178, true, (26173/200000)⟩, ⟨479, true, (96087/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 87, [24, 36, 17, 2, 48, 93, 74], ⟨578, true, (150749/1000000)⟩⟩, ⟨.polynomial 72, [100, 43, 14, 98, 114, 21, 85], ⟨168, true, (104293/500000)⟩⟩, ⟨.polynomial 85, [101, 42, 15, 5, 115, 20, 86], ⟨689, true, (194629/1000000)⟩⟩, ⟨.polynomial 32, [118, 89, 29, 54, 50, 39, 72], ⟨79, true, (86659/500000)⟩⟩, ⟨.polynomial 73, [119, 89, 67, 0, 117, 40, 83], ⟨379, true, (126711/1000000)⟩⟩, ⟨.polynomial 33, [110, 90, 54, 12, 29, 91, 72], ⟨279, true, (36157/200000)⟩⟩, ⟨.polynomial 35, [120, 6, 11], ⟨34, true, (56903/125000)⟩⟩, ⟨.polynomial 38, [11, 42, 97], ⟨14, true, (215313/500000)⟩⟩]
def state64 : List Endpoint := [⟨14, true, (215313/500000)⟩, ⟨34, true, (56903/125000)⟩, ⟨279, true, (36157/200000)⟩, ⟨379, true, (126711/1000000)⟩, ⟨79, true, (86659/500000)⟩, ⟨689, true, (194629/1000000)⟩, ⟨168, true, (104293/500000)⟩, ⟨578, true, (150749/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨14, true, (215313/500000)⟩, ⟨34, true, (56903/125000)⟩, ⟨279, true, (36157/200000)⟩, ⟨379, true, (126711/1000000)⟩, ⟨79, true, (86659/500000)⟩, ⟨689, true, (194629/1000000)⟩, ⟨168, true, (104293/500000)⟩, ⟨578, true, (150749/1000000)⟩, ⟨46, true, (25827/125000)⟩, ⟨357, true, (20367/100000)⟩, ⟨257, true, (116873/1000000)⟩, ⟨47, true, (145953/1000000)⟩, ⟨346, true, (19451/125000)⟩, ⟨178, true, (26173/200000)⟩, ⟨479, true, (96087/1000000)⟩, ⟨269, true, (148027/1000000)⟩, ⟨126, true, (158909/1000000)⟩, ⟨189, true, (58771/500000)⟩, ⟨139, true, (134879/1000000)⟩, ⟨138, true, (235447/1000000)⟩, ⟨25, true, (185773/1000000)⟩, ⟨24, true, (7231/31250)⟩, ⟨146, true, (14187/31250)⟩, ⟨258, true, (75967/200000)⟩, ⟨248, true, (181039/500000)⟩, ⟨15, true, (377673/1000000)⟩, ⟨37, true, (186783/500000)⟩, ⟨137, true, (215417/1000000)⟩, ⟨27, true, (142741/1000000)⟩, ⟨17, true, (191673/1000000)⟩, ⟨579, true, (66197/500000)⟩, ⟨478, true, (184543/1000000)⟩, ⟨16, true, (181913/1000000)⟩, ⟨347, true, (9719/40000)⟩, ⟨256, true, (25349/250000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨489, false, (662114043247/1000000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨259, false, (746919/1000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨38, false, (91667898309/200000000000)⟩, ⟨13, false, (32696327797/50000000000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨245, true, (1142603347/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 28, 29, 32, 34, 37, 38, 39, 43, 44, 45, 50, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 44, [16, 74, 6], ⟨128, true, (92099/200000)⟩⟩, ⟨.polynomial 45, [75, 16, 6], ⟨289, true, (54457/125000)⟩⟩, ⟨.polynomial 46, [35, 5, 16], ⟨349, true, (465773/1000000)⟩⟩, ⟨.polynomial 47, [12, 6, 33], ⟨359, true, (18511/40000)⟩⟩, ⟨.polynomial 48, [67, 35, 17], ⟨148, true, (51051/125000)⟩⟩, ⟨.polynomial 49, [36, 19, 63], ⟨489, true, (37363/100000)⟩⟩, ⟨.polynomial 74, [67, 13, 19], ⟨158, true, (187307/500000)⟩⟩, ⟨.polynomial 86, [32], ⟨13, true, (377673/1000000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (377673/1000000)⟩, ⟨158, true, (187307/500000)⟩, ⟨489, true, (37363/100000)⟩, ⟨148, true, (51051/125000)⟩, ⟨359, true, (18511/40000)⟩, ⟨349, true, (465773/1000000)⟩, ⟨289, true, (54457/125000)⟩, ⟨128, true, (92099/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 77, 40, 94, 92, 81, 75], ⟨456, true, (67931/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 77, 90, 95, 91, 27, 26], ⟨169, true, (106477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 71, 39, 93, 31, 88, 87], ⟨247, true, (243757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 72, 40, 94, 19, 2, 33], ⟨467, true, (191167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [63, 42, 16, 95, 13, 85, 9], ⟨347, true, (243103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 25, 89, 93, 103, 5, 13], ⟨16, true, (5687/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 26, 90, 94, 42, 40, 25], ⟨67, true, (88103/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [64, 84, 31, 95, 39, 86, 10], ⟨468, true, (44031/250000)⟩⟩]
def state66 : List Endpoint := [⟨468, true, (44031/250000)⟩, ⟨67, true, (88103/500000)⟩, ⟨16, true, (5687/31250)⟩, ⟨347, true, (243103/1000000)⟩, ⟨467, true, (191167/1000000)⟩, ⟨247, true, (243757/1000000)⟩, ⟨169, true, (106477/1000000)⟩, ⟨456, true, (67931/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [65, 85, 32, 96, 39, 52, 9], ⟨568, true, (46371/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [63, 47, 19, 27, 41, 82, 11], ⟨478, true, (92303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 81, 45, 5, 14, 82, 78], ⟨579, true, (132401/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 0, 22, 28, 11, 44, 101], ⟨17, true, (38351/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 78, 34, 2, 97, 19, 95], ⟨127, true, (212311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 79, 35, 3, 43, 27, 11], ⟨167, true, (34021/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 35, 29, 83, 57, 91, 90], ⟨367, true, (104419/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [60, 81, 4, 30, 43, 112, 111], ⟨27, true, (28551/200000)⟩⟩]
def state67 : List Endpoint := [⟨27, true, (28551/200000)⟩, ⟨367, true, (104419/1000000)⟩, ⟨167, true, (34021/200000)⟩, ⟨127, true, (212311/1000000)⟩, ⟨17, true, (38351/200000)⟩, ⟨579, true, (132401/1000000)⟩, ⟨478, true, (92303/500000)⟩, ⟨568, true, (46371/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨27, true, (28551/200000)⟩, ⟨367, true, (104419/1000000)⟩, ⟨167, true, (34021/200000)⟩, ⟨127, true, (212311/1000000)⟩, ⟨17, true, (38351/200000)⟩, ⟨579, true, (132401/1000000)⟩, ⟨478, true, (92303/500000)⟩, ⟨568, true, (46371/250000)⟩, ⟨468, true, (44031/250000)⟩, ⟨67, true, (88103/500000)⟩, ⟨16, true, (5687/31250)⟩, ⟨347, true, (243103/1000000)⟩, ⟨467, true, (191167/1000000)⟩, ⟨247, true, (243757/1000000)⟩, ⟨13, true, (377673/1000000)⟩, ⟨289, true, (54457/125000)⟩, ⟨128, true, (92099/200000)⟩, ⟨379, true, (126711/1000000)⟩, ⟨79, true, (86659/500000)⟩, ⟨578, true, (150749/1000000)⟩, ⟨257, true, (116873/1000000)⟩, ⟨47, true, (145953/1000000)⟩, ⟨178, true, (26173/200000)⟩, ⟨479, true, (96087/1000000)⟩, ⟨139, true, (134879/1000000)⟩, ⟨138, true, (235447/1000000)⟩, ⟨256, true, (25349/250000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨589, false, (334177189791/500000000000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨127, false, (233766840251/500000000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨124, false, (218726785299/250000000000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570931/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 22, 23, 27, 28, 31, 34, 35, 37, 38, 42, 43, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [29, 46, 5, 19, 57, 25, 24], ⟨137, true, (215477/1000000)⟩⟩, ⟨.polynomial 75, [73, 10, 2], ⟨37, true, (2989/8000)⟩⟩, ⟨.polynomial 53, [23, 6, 53], ⟨14, true, (107677/250000)⟩⟩, ⟨.polynomial 54, [72, 7, 52], ⟨15, true, (75551/200000)⟩⟩, ⟨.polynomial 76, [73, 22, 9], ⟨59, true, (398719/1000000)⟩⟩, ⟨.polynomial 55, [68, 66, 13], ⟨248, true, (90531/250000)⟩⟩, ⟨.polynomial 78, [26, 9, 55], ⟨125, true, (52773/125000)⟩⟩, ⟨.polynomial 56, [33, 68, 14], ⟨258, true, (9497/25000)⟩⟩]
def state68 : List Endpoint := [⟨258, true, (9497/25000)⟩, ⟨125, true, (52773/125000)⟩, ⟨248, true, (90531/250000)⟩, ⟨59, true, (398719/1000000)⟩, ⟨15, true, (75551/200000)⟩, ⟨14, true, (107677/250000)⟩, ⟨37, true, (2989/8000)⟩, ⟨137, true, (215477/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 60, [59, 20, 10], ⟨146, true, (7098/15625)⟩⟩, ⟨.polynomial 61, [60, 15, 31], ⟨148, true, (408471/1000000)⟩⟩, ⟨.polynomial 62, [16, 33, 56], ⟨489, true, (373693/1000000)⟩⟩, ⟨.polynomial 4, [86, 5, 85, 75, 46], ⟨24, true, (231397/1000000)⟩⟩, ⟨.polynomial 80, [87, 4, 86, 5, 47], ⟨25, true, (185811/1000000)⟩⟩, ⟨.polynomial 7, [27, 71, 84, 72, 58], ⟨138, true, (23547/100000)⟩⟩, ⟨.polynomial 64, [2, 4, 11, 8, 52], ⟨48, true, (286303/1000000)⟩⟩, ⟨.polynomial 81, [29, 5, 12, 1, 49], ⟨18, true, (146477/500000)⟩⟩]
def state69 : List Endpoint := [⟨18, true, (146477/500000)⟩, ⟨48, true, (286303/1000000)⟩, ⟨138, true, (23547/100000)⟩, ⟨25, true, (185811/1000000)⟩, ⟨24, true, (231397/1000000)⟩, ⟨489, true, (373693/1000000)⟩, ⟨148, true, (408471/1000000)⟩, ⟨146, true, (7098/15625)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 82, [32, 63, 78, 38, 52], ⟨189, true, (117631/1000000)⟩⟩, ⟨.polynomial 12, [81, 89, 8, 93, 80, 31, 62], ⟨126, true, (31793/200000)⟩⟩, ⟨.polynomial 84, [69, 13, 65, 88, 68, 87, 61], ⟨479, true, (24027/250000)⟩⟩, ⟨.polynomial 67, [65, 83, 2, 32, 66, 13, 56], ⟨178, true, (26179/200000)⟩⟩, ⟨.polynomial 68, [79, 81, 11, 85, 76, 14, 55], ⟨346, true, (31129/200000)⟩⟩, ⟨.polynomial 24, [91, 20, 74, 35, 90, 80, 54], ⟨47, true, (36497/250000)⟩⟩, ⟨.polynomial 69, [9, 73, 91, 86, 22, 76, 66], ⟨257, true, (1461/12500)⟩⟩, ⟨.polynomial 27, [96, 74, 92, 82, 21, 77, 67], ⟨357, true, (1273/6250)⟩⟩]
def state70 : List Endpoint := [⟨357, true, (1273/6250)⟩, ⟨257, true, (1461/12500)⟩, ⟨47, true, (36497/250000)⟩, ⟨346, true, (31129/200000)⟩, ⟨178, true, (26179/200000)⟩, ⟨479, true, (24027/250000)⟩, ⟨126, true, (31793/200000)⟩, ⟨189, true, (117631/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨357, true, (1273/6250)⟩, ⟨257, true, (1461/12500)⟩, ⟨47, true, (36497/250000)⟩, ⟨346, true, (31129/200000)⟩, ⟨178, true, (26179/200000)⟩, ⟨479, true, (24027/250000)⟩, ⟨126, true, (31793/200000)⟩, ⟨18, true, (146477/500000)⟩, ⟨48, true, (286303/1000000)⟩, ⟨489, true, (373693/1000000)⟩, ⟨146, true, (7098/15625)⟩, ⟨248, true, (90531/250000)⟩, ⟨15, true, (75551/200000)⟩, ⟨37, true, (2989/8000)⟩, ⟨137, true, (215477/1000000)⟩, ⟨27, true, (28551/200000)⟩, ⟨579, true, (132401/1000000)⟩, ⟨478, true, (92303/500000)⟩, ⟨468, true, (44031/250000)⟩, ⟨16, true, (5687/31250)⟩, ⟨347, true, (243103/1000000)⟩, ⟨13, true, (377673/1000000)⟩, ⟨289, true, (54457/125000)⟩, ⟨379, true, (126711/1000000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨359, false, (746919/1000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨134, false, (872788357991/1000000000000)⟩, ⟨128, false, (41202533403/50000000000)⟩, ⟨249, false, (219041/250000)⟩, ⟨123, false, (326961551493/500000000000)⟩, ⟨234, false, (130076690769/200000000000)⟩, ⟨59, false, (326961551493/500000000000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨34, false, (32637506877/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨345, true, (25849/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 15, 18, 20, 22, 23, 24, 29, 30, 32, 34, 35, 38, 39, 41, 51, 52, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 71, [66, 18, 7, 55, 65, 10, 31], ⟨46, true, (103371/500000)⟩⟩, ⟨.polynomial 87, [12, 17, 10, 2, 23, 48, 33], ⟨578, true, (30163/200000)⟩⟩, ⟨.polynomial 72, [53, 21, 10, 52, 64, 12, 41], ⟨168, true, (208707/1000000)⟩⟩, ⟨.polynomial 32, [67, 44, 15, 26, 24, 19, 32], ⟨79, true, (86687/500000)⟩⟩, ⟨.polynomial 73, [68, 44, 29, 0, 66, 20, 40], ⟨379, true, (396/3125)⟩⟩, ⟨.polynomial 35, [68, 4, 8], ⟨34, true, (455387/1000000)⟩⟩, ⟨.polynomial 44, [12, 60, 3], ⟨128, true, (7198/15625)⟩⟩, ⟨.polynomial 46, [27, 2, 12], ⟨349, true, (465931/1000000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (465931/1000000)⟩, ⟨128, true, (7198/15625)⟩, ⟨34, true, (455387/1000000)⟩, ⟨379, true, (396/3125)⟩, ⟨79, true, (86687/500000)⟩, ⟨168, true, (208707/1000000)⟩, ⟨578, true, (30163/200000)⟩, ⟨46, true, (103371/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 47, [8, 3, 24], ⟨359, true, (462801/1000000)⟩⟩, ⟨.polynomial 48, [54, 26, 13], ⟨148, true, (408501/1000000)⟩⟩, ⟨.polynomial 86, [22], ⟨13, true, (75551/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [46, 27, 7, 71, 5, 64, 3], ⟨347, true, (121581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 15, 67, 69, 27, 25, 14], ⟨67, true, (176229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 63, 19, 70, 24, 64, 3], ⟨468, true, (11009/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 59, 28, 2, 5, 60, 56], ⟨579, true, (33101/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 0, 10, 15, 4, 27, 74], ⟨17, true, (47947/250000)⟩⟩]
def state72 : List Endpoint := [⟨17, true, (47947/250000)⟩, ⟨579, true, (33101/250000)⟩, ⟨468, true, (11009/62500)⟩, ⟨67, true, (176229/1000000)⟩, ⟨347, true, (121581/500000)⟩, ⟨13, true, (75551/200000)⟩, ⟨148, true, (408501/1000000)⟩, ⟨359, true, (462801/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨17, true, (47947/250000)⟩, ⟨579, true, (33101/250000)⟩, ⟨468, true, (11009/62500)⟩, ⟨67, true, (176229/1000000)⟩, ⟨13, true, (75551/200000)⟩, ⟨128, true, (7198/15625)⟩, ⟨379, true, (396/3125)⟩, ⟨79, true, (86687/500000)⟩, ⟨578, true, (30163/200000)⟩, ⟨178, true, (26179/200000)⟩, ⟨356, true, (162393/1000000)⟩, ⟨358, true, (27317/250000)⟩, ⟨158, false, (159046740063/200000000000)⟩, ⟨148, false, (144059592793/200000000000)⟩, ⟨135, false, (174151/200000)⟩, ⟨58, false, (430003462847/500000000000)⟩, ⟨15, false, (32696327797/50000000000)⟩, ⟨14, false, (187747/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (127211642009/1000000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112549/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112549/200000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (7362493123/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (570931/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 9, 11, 12, 14, 20, 40, 41, 42, 43, 45, 52, 53, 54, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [12, 9, 8, 21, 10, 26, 25], ⟨367, true, (52211/500000)⟩⟩, ⟨.polynomial 75, [39, 4, 0], ⟨37, true, (373651/1000000)⟩⟩, ⟨.polynomial 54, [37, 2, 23], ⟨15, true, (94447/250000)⟩⟩, ⟨.polynomial 76, [38, 10, 4], ⟨59, true, (199389/500000)⟩⟩, ⟨.polynomial 55, [34, 33, 6], ⟨248, true, (11317/31250)⟩⟩, ⟨.polynomial 84, [28, 1, 24, 41, 27, 40, 21], ⟨479, true, (24029/250000)⟩⟩, ⟨.polynomial 27, [45, 29, 41, 34, 4, 30, 23], ⟨357, true, (50921/250000)⟩⟩, ⟨.polynomial 32, [46, 26, 4, 13, 11, 8, 21], ⟨79, true, (43349/250000)⟩⟩]
def state73 : List Endpoint := [⟨79, true, (43349/250000)⟩, ⟨357, true, (50921/250000)⟩, ⟨479, true, (24029/250000)⟩, ⟨248, true, (11317/31250)⟩, ⟨59, true, (199389/500000)⟩, ⟨15, true, (94447/250000)⟩, ⟨37, true, (373651/1000000)⟩, ⟨367, true, (52211/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 73, [47, 26, 19, 0, 45, 9, 23], ⟨379, true, (31681/250000)⟩⟩, ⟨.polynomial 33, [40, 27, 14, 3, 4, 28, 22], ⟨279, true, (180887/1000000)⟩⟩, ⟨.polynomial 40, [45, 2, 11], ⟨59, true, (997/2500)⟩⟩, ⟨.polynomial 47, [4, 2, 12], ⟨359, true, (115703/250000)⟩⟩, ⟨.polynomial 86, [9], ⟨13, true, (94447/250000)⟩⟩]
def state74 : List Endpoint := [⟨13, true, (94447/250000)⟩, ⟨359, true, (115703/250000)⟩, ⟨59, true, (997/2500)⟩, ⟨279, true, (180887/1000000)⟩, ⟨379, true, (31681/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-94447/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-997/2500),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-11317/31250),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-115703/250000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-180887/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-31681/250000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
  · have he := hb (⟨13, true, (94447/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((94447/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (997/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((997/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨248, true, (11317/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((11317/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (115703/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((115703/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨279, true, (180887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((180887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨379, true, (31681/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((31681/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((659/5000),(440173/1000000)), ((62579/500000),(451807/1000000)), ((73019/125000),(217073/250000)), ((1802/3125),(217073/250000)), ((73019/125000),(217073/250000)), ((1802/3125),(874859/1000000)), ((35819/100000),(637811/1000000)), ((125141/1000000),(5571/15625)), ((15301/50000),(541601/1000000)), ((10893/20000),(780067/1000000)), ((383909/500000),1), ((162699/1000000),(28429/62500)), ((62579/500000),(394451/1000000)), ((743529/1000000),1)]

def box0 : Box := [((63527/500000),(13801/31250)), ((62129/500000),(456259/1000000)), ((570931/1000000),(174151/200000)), ((566557/1000000),(174151/200000)), ((580679/1000000),(174151/200000)), ((112549/200000),(437747/500000)), ((5559/15625),(640717/1000000)), ((62253/500000),(90561/250000)), ((147143/500000),(547349/1000000)), ((526947/1000000),(4883/6250)), ((150413/200000),1), ((153029/1000000),(457227/1000000)), ((62129/500000),(51447/125000)), ((365789/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63527/500000)⟩, ⟨1,1,true,(62129/500000)⟩, ⟨2,11,true,(153029/1000000)⟩, ⟨3,0,false,(13801/31250)⟩, ⟨4,4,true,(580679/1000000)⟩, ⟨5,12,true,(62129/500000)⟩, ⟨6,3,true,(566557/1000000)⟩, ⟨6,11,false,(457227/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63527/500000),(13801/31250)), ((62129/500000),(456259/1000000)), ((570931/1000000),(34817/40000)), ((566557/1000000),(174151/200000)), ((580679/1000000),(174151/200000)), ((112549/200000),(875419/1000000)), ((5559/15625),(320133/500000)), ((31159/250000),(90561/250000)), ((61029/200000),(547349/1000000)), ((526947/1000000),(4883/6250)), ((37657/50000),1), ((153029/1000000),(457227/1000000)), ((62129/500000),(407943/1000000)), ((146389/200000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(34817/40000)⟩, ⟨7,10,true,(37657/50000)⟩, ⟨8,12,false,(407943/1000000)⟩, ⟨9,5,false,(875419/1000000)⟩, ⟨9,13,true,(146389/200000)⟩, ⟨10,7,true,(31159/250000)⟩, ⟨11,6,false,(320133/500000)⟩, ⟨12,8,true,(61029/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63527/500000),(13801/31250)), ((62129/500000),(455529/1000000)), ((570931/1000000),(34817/40000)), ((566557/1000000),(174151/200000)), ((580679/1000000),(174151/200000)), ((566557/1000000),(875419/1000000)), ((356411/1000000),(320133/500000)), ((31159/250000),(358617/1000000)), ((61029/200000),(109153/200000)), ((53977/100000),(195249/250000)), ((37657/50000),1), ((153029/1000000),(457227/1000000)), ((62129/500000),(403897/1000000)), ((146389/200000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(195249/250000)⟩, ⟨14,8,false,(109153/200000)⟩, ⟨14,9,true,(53977/100000)⟩, ⟨15,7,false,(358617/1000000)⟩, ⟨16,1,false,(455529/1000000)⟩, ⟨16,6,true,(356411/1000000)⟩, ⟨17,12,false,(403897/1000000)⟩, ⟨18,5,true,(566557/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((129887/1000000),(13801/31250)), ((7797/62500),(455529/1000000)), ((580679/1000000),(34817/40000)), ((566557/1000000),(34817/40000)), ((580679/1000000),(34817/40000)), ((566557/1000000),(218841/250000)), ((356411/1000000),(320133/500000)), ((31159/250000),(358617/1000000)), ((61029/200000),(109153/200000)), ((53977/100000),(195249/250000)), ((37657/50000),1), ((153029/1000000),(457227/1000000)), ((3107/25000),(403897/1000000)), ((146389/200000),1)]
def cutGroup3 : List Cut := [⟨19,2,true,(580679/1000000)⟩, ⟨19,4,false,(34817/40000)⟩, ⟨20,5,false,(218841/250000)⟩, ⟨21,12,true,(3107/25000)⟩, ⟨22,1,true,(3107/25000)⟩, ⟨23,3,false,(34817/40000)⟩, ⟨0,0,true,(129887/1000000)⟩, ⟨1,1,true,(7797/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129887/1000000),(441337/1000000)), ((7797/62500),(455529/1000000)), ((580679/1000000),(173761/200000)), ((14383/25000),(34817/40000)), ((582611/1000000),(34817/40000)), ((566557/1000000),(218841/250000)), ((356411/1000000),(320133/500000)), ((31159/250000),(358617/1000000)), ((61029/200000),(109153/200000)), ((53977/100000),(195249/250000)), ((765353/1000000),1), ((161559/1000000),(57083/125000)), ((7797/62500),(403897/1000000)), ((146389/200000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(161559/1000000)⟩, ⟨3,0,false,(441337/1000000)⟩, ⟨4,4,true,(582611/1000000)⟩, ⟨5,12,true,(7797/62500)⟩, ⟨6,3,true,(14383/25000)⟩, ⟨6,11,false,(57083/125000)⟩, ⟨7,2,false,(173761/200000)⟩, ⟨7,10,true,(765353/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129887/1000000),(441337/1000000)), ((7797/62500),(455529/1000000)), ((580679/1000000),(173761/200000)), ((14383/25000),(34817/40000)), ((582611/1000000),(34817/40000)), ((566557/1000000),(875281/1000000)), ((356411/1000000),(79811/125000)), ((124991/1000000),(358617/1000000)), ((305639/1000000),(544261/1000000)), ((27113/50000),(780797/1000000)), ((765353/1000000),1), ((161559/1000000),(57083/125000)), ((7797/62500),(403897/1000000)), ((735523/1000000),1)]
def cutGroup5 : List Cut := [⟨9,5,false,(875281/1000000)⟩, ⟨9,13,true,(735523/1000000)⟩, ⟨10,7,true,(124991/1000000)⟩, ⟨11,6,false,(79811/125000)⟩, ⟨12,8,true,(305639/1000000)⟩, ⟨13,9,false,(780797/1000000)⟩, ⟨14,8,false,(544261/1000000)⟩, ⟨14,9,true,(27113/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129887/1000000),(441337/1000000)), ((7797/62500),(56639/125000)), ((582611/1000000),(173761/200000)), ((14383/25000),(34817/40000)), ((582611/1000000),(173761/200000)), ((14383/25000),(875009/1000000)), ((357279/1000000),(79811/125000)), ((124991/1000000),(89531/250000)), ((305639/1000000),(544261/1000000)), ((27113/50000),(780797/1000000)), ((765353/1000000),1), ((161559/1000000),(57083/125000)), ((7797/62500),(400779/1000000)), ((735523/1000000),1)]
def cutGroup6 : List Cut := [⟨15,7,false,(89531/250000)⟩, ⟨16,1,false,(56639/125000)⟩, ⟨16,6,true,(357279/1000000)⟩, ⟨17,12,false,(400779/1000000)⟩, ⟨18,5,true,(14383/25000)⟩, ⟨19,2,true,(582611/1000000)⟩, ⟨19,4,false,(173761/200000)⟩, ⟨20,5,false,(875009/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((659/5000),(440173/1000000)), ((125133/1000000),(56639/125000)), ((582611/1000000),(173761/200000)), ((14383/25000),(173761/200000)), ((73019/125000),(173761/200000)), ((14383/25000),(875009/1000000)), ((357279/1000000),(79811/125000)), ((124991/1000000),(89531/250000)), ((305639/1000000),(544261/1000000)), ((27113/50000),(780797/1000000)), ((765353/1000000),1), ((162699/1000000),(57083/125000)), ((124811/1000000),(400779/1000000)), ((735523/1000000),1)]
def cutGroup7 : List Cut := [⟨21,12,true,(124811/1000000)⟩, ⟨22,1,true,(124811/1000000)⟩, ⟨23,3,false,(173761/200000)⟩, ⟨0,0,true,(659/5000)⟩, ⟨1,1,true,(125133/1000000)⟩, ⟨2,11,true,(162699/1000000)⟩, ⟨3,0,false,(440173/1000000)⟩, ⟨4,4,true,(73019/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((659/5000),(440173/1000000)), ((125133/1000000),(56639/125000)), ((582611/1000000),(217073/250000)), ((1802/3125),(173761/200000)), ((73019/125000),(173761/200000)), ((14383/25000),(174989/200000)), ((357279/1000000),(79811/125000)), ((125141/1000000),(89531/250000)), ((305639/1000000),(544261/1000000)), ((27113/50000),(780797/1000000)), ((383909/500000),1), ((162699/1000000),(28429/62500)), ((125133/1000000),(400779/1000000)), ((743529/1000000),1)]
def cutGroup8 : List Cut := [⟨5,12,true,(125133/1000000)⟩, ⟨6,3,true,(1802/3125)⟩, ⟨6,11,false,(28429/62500)⟩, ⟨7,2,false,(217073/250000)⟩, ⟨7,10,true,(383909/500000)⟩, ⟨9,5,false,(174989/200000)⟩, ⟨9,13,true,(743529/1000000)⟩, ⟨10,7,true,(125141/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((659/5000),(440173/1000000)), ((125133/1000000),(451807/1000000)), ((582611/1000000),(217073/250000)), ((1802/3125),(173761/200000)), ((73019/125000),(173761/200000)), ((14383/25000),(174989/200000)), ((35819/100000),(637811/1000000)), ((125141/1000000),(5571/15625)), ((15301/50000),(541601/1000000)), ((10893/20000),(780067/1000000)), ((383909/500000),1), ((162699/1000000),(28429/62500)), ((125133/1000000),(400779/1000000)), ((743529/1000000),1)]
def cutGroup9 : List Cut := [⟨11,6,false,(637811/1000000)⟩, ⟨12,8,true,(15301/50000)⟩, ⟨13,9,false,(780067/1000000)⟩, ⟨14,8,false,(541601/1000000)⟩, ⟨14,9,true,(10893/20000)⟩, ⟨15,7,false,(5571/15625)⟩, ⟨16,1,false,(451807/1000000)⟩, ⟨16,6,true,(35819/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨17,12,false,(394451/1000000)⟩, ⟨18,5,true,(1802/3125)⟩, ⟨19,2,true,(73019/125000)⟩, ⟨19,4,false,(217073/250000)⟩, ⟨20,5,false,(874859/1000000)⟩, ⟨21,12,true,(62579/500000)⟩, ⟨22,1,true,(62579/500000)⟩, ⟨23,3,false,(217073/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-48933047491/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-59562962011/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14452532179/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((68508257837/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-14361071243/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-118533613517/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-65635666567/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3439/15625))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7748970909/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-150971629/4000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31795148157/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4906446189/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨459, false, (87098123177/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (87098123177/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((87098123177/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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

def factor0 : Polynomial := [(1,[13]), ((-186151876823/250000000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor3 : Polynomial := [(1,[5]),(-1,[3])]
def factor4 : Polynomial := [(1,[2]),(-1,[4])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[0]), ((440173/1000000),[])]
def factor17 : Polynomial := [(-1,[2]), ((217073/250000),[])]
def factor18 : Polynomial := [(-1,[1]), ((451807/1000000),[])]
def factor19 : Polynomial := [(-1,[3]), ((217073/250000),[])]
def factor20 : Polynomial := [(-1,[4]), ((217073/250000),[])]
def factor21 : Polynomial := [(1,[1]), ((-62579/500000),[])]
def factor22 : Polynomial := [(1,[7]), ((-125141/1000000),[])]
def factor23 : Polynomial := [(1,[0]), ((-659/5000),[])]
def factor24 : Polynomial := [(-1,[8]), ((541601/1000000),[])]
def factor25 : Polynomial := [(-1,[11]), ((28429/62500),[])]
def factor26 : Polynomial := [(1,[11]), ((-162699/1000000),[])]
def factor27 : Polynomial := [(-1,[10]), (1,[])]
def factor28 : Polynomial := [(1,[6]), ((-35819/100000),[])]
def factor29 : Polynomial := [(1,[8]), ((-15301/50000),[])]
def factor30 : Polynomial := [(1,[3]), ((-1802/3125),[])]
def factor31 : Polynomial := [(-1,[5]), ((874859/1000000),[])]
def factor32 : Polynomial := [(1,[4]), ((-73019/125000),[])]
def factor33 : Polynomial := [(-1,[9]), ((780067/1000000),[])]
def factor34 : Polynomial := [(1,[12]), ((-62579/500000),[])]
def factor35 : Polynomial := [(-1,[6]), ((637811/1000000),[])]
def factor36 : Polynomial := [(1,[9]), ((-10893/20000),[])]
def factor37 : Polynomial := [(-1,[13]), (1,[])]
def factor38 : Polynomial := [(-1,[12]), ((394451/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38], [(95,[16, 17]), (37,[18, 19]), (38,[16, 20]), (52,[21, 22]), (38,[23, 24]), (84,[21, 25]), (6,[18, 26]), (95,[23, 27]), (14,[17, 19]), (57,[17, 22]), (14,[17, 26]), (37,[19, 28]), (36,[19, 29]), (14,[30, 27]), (13,[20, 31]), (38,[32, 33]), (94,[31, 24]), (71,[31, 34]), (5,[35, 26]), (11,[29, 26]), (30,[24, 25]), (36,[36, 27]), (100,[29, 37]), (41,[36, 34]), (59,[33, 38]), (42,[27, 37]), (42,[25, 34]), (13,[0, 20]), (38,[1, 31]), (5,[2, 27]), (9,[3]), (11,[4]), (95,[5]), (38,[6]), (95,[7]), (37,[8]), (89,[9]), (14,[10]), (38,[11]), (36,[12]), (13,[13]), (58,[14]), (42,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (87098123177/250000000000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((87098123177/250000000000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (440173/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (217073/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (451807/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (217073/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (217073/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (62579/500000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (125141/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (659/5000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (541601/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (28429/62500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (162699/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (35819/100000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (15301/50000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (1802/3125) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (874859/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (73019/125000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (780067/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (62579/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (637811/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (10893/20000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (394451/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmpmm
