module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppmmppm

/-! The scalar contradiction of the BC/SH route Rpmppmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmppmm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,2) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3563569532263/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-26482467120747/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8618457799/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-220752961/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1850851893081/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22325456057619/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-55550057/625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-178988323/1250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2619847551/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-199311176259/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4190130002583/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3436819693081/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-23809494983/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-38035019740783/1968781250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨169, false, (85031993723/200000000000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨369, false, (22706099053729/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (132453459/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨24, false, (162131992202673/251000000000000)⟩, ⟨23, false, (87709419/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (199311176259/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1439794721/12600200000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (135624097399/1000000000000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (17626572787943/50200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (85031993723/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((85031993723/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (22706099053729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((22706099053729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (132453459/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((132453459/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (129891977/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((129891977/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51831319847/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51831319847/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52638162861/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52638162861/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52010936451/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52010936451/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (120374171433/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((120374171433/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (162131992202673/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((162131992202673/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (87709419/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((87709419/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (199311176259/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-199311176259/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1439794721/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1439794721/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (138765501/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138765501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (65862345033749/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-65862345033749/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (135624097399/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-135624097399/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (23508609/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23508609/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (17626572787943/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-17626572787943/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (6433750125464093/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6433750125464093/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3939088467/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3939088467/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (-1,[167, 29]), (1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,9)]), (1,[(3,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(-1,[136, 389]), (1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (8,4,5,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(-1,[23, 69]), (1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(-1,[36, 679]), (1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 6 0 2 7 9
def clause : Clause := [[(1,[27, 369]), (-1,[279, 36]), (-1,[79, 236]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (1,[689, 37]), (-1,[89, 367]), (-1,[69, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(1,[36]), (-1,[68]), (-1,[38]), (1,[368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 3) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 65, 53], ⟨27, false, (295497/1000000)⟩⟩, ⟨.polynomial 1, [22, 78, 66], ⟨379, false, (28843/62500)⟩⟩, ⟨.polynomial 2, [61, 59, 42], ⟨245, true, (300267/1000000)⟩⟩, ⟨.polynomial 3, [62, 57, 38], ⟨249, true, (385311/1000000)⟩⟩, ⟨.polynomial 4, [86, 68, 83, 80, 25], ⟨28, true, (5581/50000)⟩⟩, ⟨.polynomial 5, [81, 71, 80, 72, 19], ⟨36, true, (106143/1000000)⟩⟩, ⟨.polynomial 6, [66, 63, 65, 64, 16], ⟨126, true, (2201/15625)⟩⟩, ⟨.polynomial 7, [83, 56, 82, 57, 31], ⟨389, true, (55319/500000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (55319/500000)⟩, ⟨126, true, (2201/15625)⟩, ⟨36, true, (106143/1000000)⟩, ⟨28, true, (5581/50000)⟩, ⟨249, true, (385311/1000000)⟩, ⟨245, true, (300267/1000000)⟩, ⟨379, false, (28843/62500)⟩, ⟨27, false, (295497/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 54, 2, 56, 30], ⟨356, true, (88861/500000)⟩⟩, ⟨.polynomial 9, [57, 51, 56, 55, 13], ⟨138, true, (113821/1000000)⟩⟩, ⟨.polynomial 10, [70, 43, 66, 51, 17], ⟨149, true, (60167/500000)⟩⟩, ⟨.polynomial 11, [71, 42, 4, 47, 12], ⟨127, true, (117641/1000000)⟩⟩, ⟨.polynomial 12, [6, 42, 78, 58, 14], ⟨16, true, (122837/1000000)⟩⟩, ⟨.polynomial 13, [90, 66, 78, 75, 11], ⟨27, true, (112449/1000000)⟩⟩, ⟨.polynomial 14, [87, 46, 78, 53, 31], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 15, [87, 68, 80, 11, 40], ⟨479, true, (12831/100000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (12831/100000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨27, true, (112449/1000000)⟩, ⟨16, true, (122837/1000000)⟩, ⟨127, true, (117641/1000000)⟩, ⟨149, true, (60167/500000)⟩, ⟨138, true, (113821/1000000)⟩, ⟨356, true, (88861/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [91, 54, 86, 65, 35], ⟨359, true, (16487/100000)⟩⟩, ⟨.polynomial 17, [87, 2, 81, 55, 36], ⟨589, true, (55861/500000)⟩⟩, ⟨.polynomial 18, [15, 87, 59, 4, 78, 89, 25], ⟨47, true, (64637/500000)⟩⟩, ⟨.polynomial 19, [65, 83, 49, 95, 63, 86, 35], ⟨369, true, (158011/1000000)⟩⟩, ⟨.polynomial 20, [3, 100, 90, 83, 95, 77, 43], ⟨269, true, (120733/1000000)⟩⟩, ⟨.polynomial 21, [99, 74, 4, 7, 91, 83, 42], ⟨257, true, (92979/500000)⟩⟩, ⟨.polynomial 22, [9, 75, 53, 101, 91, 1, 28], ⟨67, true, (93911/1000000)⟩⟩, ⟨.polynomial 23, [60, 76, 54, 19, 59, 2, 29], ⟨467, true, (3527/25000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (3527/25000)⟩, ⟨67, true, (93911/1000000)⟩, ⟨257, true, (92979/500000)⟩, ⟨269, true, (120733/1000000)⟩, ⟨369, true, (158011/1000000)⟩, ⟨47, true, (64637/500000)⟩, ⟨589, true, (55861/500000)⟩, ⟨359, true, (16487/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 14, 91, 76, 97, 70, 46], ⟨468, true, (121341/1000000)⟩⟩, ⟨.polynomial 25, [92, 69, 89, 71, 91, 15, 47], ⟨689, true, (92611/500000)⟩⟩, ⟨.polynomial 26, [23, 72, 83, 78, 85, 74, 38], ⟨456, true, (93101/500000)⟩⟩, ⟨.polynomial 27, [10, 101, 97, 78, 102, 0, 50], ⟨469, true, (208097/1000000)⟩⟩, ⟨.polynomial 28, [81, 15, 93, 21, 107, 59, 28], ⟨27, true, (118711/1000000)⟩⟩, ⟨.polynomial 29, [105, 57, 21, 6, 93, 72, 50], ⟨678, true, (6331/62500)⟩⟩, ⟨.polynomial 30, [1, 95, 83], ⟨29, true, (304711/1000000)⟩⟩, ⟨.polynomial 31, [25, 8, 74], ⟨37, true, (146527/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (146527/500000)⟩, ⟨29, true, (304711/1000000)⟩, ⟨678, true, (6331/62500)⟩, ⟨27, true, (118711/1000000)⟩, ⟨469, true, (208097/1000000)⟩, ⟨456, true, (93101/500000)⟩, ⟨689, true, (92611/500000)⟩, ⟨468, true, (121341/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [106, 99, 7], ⟨48, true, (307341/1000000)⟩⟩, ⟨.polynomial 33, [14, 98, 17], ⟨49, true, (43823/125000)⟩⟩, ⟨.polynomial 34, [11, 99, 62], ⟨69, true, (279911/1000000)⟩⟩, ⟨.polynomial 35, [98, 92, 26], ⟨235, true, (181861/500000)⟩⟩, ⟨.polynomial 36, [99, 15, 16], ⟨239, true, (11617/31250)⟩⟩, ⟨.polynomial 37, [96, 94, 10], ⟨245, true, (186101/500000)⟩⟩, ⟨.polynomial 38, [97, 17, 10], ⟨249, true, (42183/100000)⟩⟩, ⟨.polynomial 39, [17, 27, 73], ⟨125, true, (396599/1000000)⟩⟩]
def state4 : List Endpoint := [⟨125, true, (396599/1000000)⟩, ⟨249, true, (42183/100000)⟩, ⟨245, true, (186101/500000)⟩, ⟨239, true, (11617/31250)⟩, ⟨235, true, (181861/500000)⟩, ⟨69, true, (279911/1000000)⟩, ⟨49, true, (43823/125000)⟩, ⟨48, true, (307341/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨125, true, (396599/1000000)⟩, ⟨249, true, (42183/100000)⟩, ⟨245, true, (186101/500000)⟩, ⟨239, true, (11617/31250)⟩, ⟨235, true, (181861/500000)⟩, ⟨69, true, (279911/1000000)⟩, ⟨49, true, (43823/125000)⟩, ⟨48, true, (307341/1000000)⟩, ⟨37, true, (146527/500000)⟩, ⟨29, true, (304711/1000000)⟩, ⟨678, true, (6331/62500)⟩, ⟨27, true, (118711/1000000)⟩, ⟨456, true, (93101/500000)⟩, ⟨689, true, (92611/500000)⟩, ⟨467, true, (3527/25000)⟩, ⟨67, true, (93911/1000000)⟩, ⟨257, true, (92979/500000)⟩, ⟨269, true, (120733/1000000)⟩, ⟨47, true, (64637/500000)⟩, ⟨589, true, (55861/500000)⟩, ⟨359, true, (16487/100000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨149, true, (60167/500000)⟩, ⟨138, true, (113821/1000000)⟩, ⟨389, true, (55319/500000)⟩, ⟨126, true, (2201/15625)⟩, ⟨36, true, (106143/1000000)⟩, ⟨28, true, (5581/50000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨169, false, (85031993723/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨24, false, (162131992202673/251000000000000)⟩, ⟨23, false, (87709419/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 29, 30, 32, 33, 34, 35, 39, 40, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 73, 74, 76, 78, 79, 81, 83, 85, 86, 87, 88, 89, 90, 92, 93, 95, 97, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 111, 114, 115, 116, 118, 120, 121, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [71, 17, 13], ⟨289, true, (79791/200000)⟩⟩, ⟨.polynomial 41, [59, 15, 56], ⟨146, true, (8177/25000)⟩⟩, ⟨.polynomial 42, [9, 54], ⟨248, true, (113279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [54, 73, 81, 14, 93, 50], ⟨37, false, (493553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [55, 74, 82, 15, 31, 44], ⟨78, false, (10327/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [56, 75, 83, 16, 58, 42], ⟨237, false, (264803/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [57, 76, 84, 17, 93, 10, 26], ⟨357, true, (58633/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [58, 77, 85, 18, 92, 10], ⟨379, true, (102923/500000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (102923/500000)⟩, ⟨357, true, (58633/200000)⟩, ⟨237, false, (264803/500000)⟩, ⟨78, false, (10327/20000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨248, true, (113279/1000000)⟩, ⟨146, true, (8177/25000)⟩, ⟨289, true, (79791/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [59, 78, 86, 19, 15, 5, 29], ⟨478, true, (723/5000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [60, 79, 87, 20, 15, 10], ⟨479, true, (14919/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [61, 80, 88, 21, 87, 9], ⟨789, true, (211101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [7, 73, 26, 37, 98, 4], ⟨356, true, (90903/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [8, 74, 27, 38, 97, 4], ⟨369, true, (175039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 75, 28, 39, 20, 81, 4], ⟨468, true, (28897/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [10, 76, 29, 40, 91, 38, 3], ⟨689, true, (121083/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 73, 96, 33, 97, 74, 71], ⟨579, true, (28993/250000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨689, true, (121083/500000)⟩, ⟨468, true, (28897/200000)⟩, ⟨369, true, (175039/1000000)⟩, ⟨356, true, (90903/500000)⟩, ⟨789, true, (211101/1000000)⟩, ⟨479, true, (14919/100000)⟩, ⟨478, true, (723/5000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 73, 97, 99, 104, 88, 41], ⟨267, true, (3117/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 27, 96, 32, 107, 93, 92], ⟨236, true, (253/2000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [58, 3, 23, 97, 104, 103], ⟨36, true, (106249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 7, 91, 1, 30, 27, 102], ⟨67, true, (30979/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [59, 8, 92, 2, 29, 105, 102], ⟨69, true, (336463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [60, 9, 93, 3, 91, 13, 5], ⟨679, true, (27699/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [16, 84, 5, 4, 23, 89, 12], ⟨469, true, (218387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [59, 35, 95, 96, 97, 23], ⟨126, true, (146993/1000000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (146993/1000000)⟩, ⟨469, true, (218387/1000000)⟩, ⟨679, true, (27699/250000)⟩, ⟨69, true, (336463/1000000)⟩, ⟨67, true, (30979/250000)⟩, ⟨36, true, (106249/1000000)⟩, ⟨236, true, (253/2000)⟩, ⟨267, true, (3117/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [60, 36, 96, 97, 59, 85], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 23, 1, 98, 100, 93, 48], ⟨368, true, (95209/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 81, 40, 84, 100, 2], ⟨127, true, (5017/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [56, 5, 81, 82, 116, 115, 36], ⟨27, true, (139309/1000000)⟩⟩, ⟨.polynomial 43, [90, 6], ⟨39, true, (355323/500000)⟩⟩, ⟨.polynomial 44, [39, 7], ⟨89, true, (359471/500000)⟩⟩, ⟨.polynomial 45, [13, 85], ⟨124, true, (349797/500000)⟩⟩, ⟨.polynomial 0, [3, 109, 101], ⟨29, true, (325309/1000000)⟩⟩]
def state8 : List Endpoint := [⟨29, true, (325309/1000000)⟩, ⟨124, true, (349797/500000)⟩, ⟨89, true, (359471/500000)⟩, ⟨39, true, (355323/500000)⟩, ⟨27, true, (139309/1000000)⟩, ⟨127, true, (5017/40000)⟩, ⟨368, true, (95209/1000000)⟩, ⟨146, false, (77947/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨29, true, (325309/1000000)⟩, ⟨124, true, (349797/500000)⟩, ⟨89, true, (359471/500000)⟩, ⟨39, true, (355323/500000)⟩, ⟨127, true, (5017/40000)⟩, ⟨368, true, (95209/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨469, true, (218387/1000000)⟩, ⟨679, true, (27699/250000)⟩, ⟨69, true, (336463/1000000)⟩, ⟨67, true, (30979/250000)⟩, ⟨36, true, (106249/1000000)⟩, ⟨236, true, (253/2000)⟩, ⟨267, true, (3117/31250)⟩, ⟨579, true, (28993/250000)⟩, ⟨468, true, (28897/200000)⟩, ⟨369, true, (175039/1000000)⟩, ⟨479, true, (14919/100000)⟩, ⟨379, true, (102923/500000)⟩, ⟨357, true, (58633/200000)⟩, ⟨237, false, (264803/500000)⟩, ⟨78, false, (10327/20000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨146, true, (8177/25000)⟩, ⟨245, true, (186101/500000)⟩, ⟨257, true, (92979/500000)⟩, ⟨269, true, (120733/1000000)⟩, ⟨47, true, (64637/500000)⟩, ⟨589, true, (55861/500000)⟩, ⟨149, true, (60167/500000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨169, false, (85031993723/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 26, 27, 28, 30, 34, 48, 49, 50, 51, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 110, 111, 112, 113, 115, 116, 118, 119, 120, 121, 122] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [11, 10, 61], ⟨37, true, (64633/200000)⟩⟩, ⟨.polynomial 47, [50, 12, 10], ⟨369, false, (48847/125000)⟩⟩, ⟨.polynomial 1, [51, 1, 75], ⟨379, false, (417323/1000000)⟩⟩, ⟨.polynomial 48, [81, 77, 18], ⟨48, true, (66097/200000)⟩⟩, ⟨.polynomial 49, [31, 77, 21], ⟨49, true, (46433/125000)⟩⟩, ⟨.polynomial 50, [82, 78, 19], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 51, [18, 19, 67], ⟨237, true, (79811/250000)⟩⟩, ⟨.polynomial 52, [19, 33, 23], ⟨239, true, (6598/15625)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (6598/15625)⟩, ⟨237, true, (79811/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨49, true, (46433/125000)⟩, ⟨48, true, (66097/200000)⟩, ⟨379, false, (417323/1000000)⟩, ⟨369, false, (48847/125000)⟩, ⟨37, true, (64633/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [79, 34, 15], ⟨249, true, (10803/25000)⟩⟩, ⟨.polynomial 53, [34, 13, 66], ⟨125, true, (404383/1000000)⟩⟩, ⟨.polynomial 54, [14, 79, 64], ⟨129, true, (12457/40000)⟩⟩, ⟨.polynomial 55, [73, 29, 65], ⟨139, true, (195923/500000)⟩⟩, ⟨.polynomial 4, [95, 14, 12, 91, 61], ⟨28, true, (30019/250000)⟩⟩, ⟨.polynomial 5, [92, 22, 16, 87, 55], ⟨36, true, (28651/250000)⟩⟩, ⟨.polynomial 6, [15, 84, 85, 4, 52], ⟨126, true, (37199/250000)⟩⟩, ⟨.polynomial 7, [94, 81, 18, 82, 67], ⟨389, true, (112513/1000000)⟩⟩]
def state10 : List Endpoint := [⟨389, true, (112513/1000000)⟩, ⟨126, true, (37199/250000)⟩, ⟨36, true, (28651/250000)⟩, ⟨28, true, (30019/250000)⟩, ⟨139, true, (195923/500000)⟩, ⟨129, true, (12457/40000)⟩, ⟨125, true, (404383/1000000)⟩, ⟨249, true, (10803/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [96, 77, 2, 35, 38], ⟨356, true, (11677/62500)⟩⟩, ⟨.polynomial 57, [80, 1, 5, 22, 15], ⟨138, true, (61123/500000)⟩⟩, ⟨.polynomial 58, [42, 47, 19, 77, 54], ⟨145, true, (125329/1000000)⟩⟩, ⟨.polynomial 10, [20, 75, 8, 0, 54], ⟨149, true, (31631/250000)⟩⟩, ⟨.polynomial 11, [21, 75, 5, 78, 26], ⟨127, true, (1977/15625)⟩⟩, ⟨.polynomial 13, [20, 90, 94, 14, 18], ⟨27, true, (3579/25000)⟩⟩, ⟨.polynomial 14, [18, 50, 24, 82, 67], ⟨489, true, (14801/125000)⟩⟩, ⟨.polynomial 59, [26, 92, 96, 15, 76], ⟨379, true, (10941/50000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (10941/50000)⟩, ⟨489, true, (14801/125000)⟩, ⟨27, true, (3579/25000)⟩, ⟨127, true, (1977/15625)⟩, ⟨149, true, (31631/250000)⟩, ⟨145, true, (125329/1000000)⟩, ⟨138, true, (61123/500000)⟩, ⟨356, true, (11677/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [19, 93, 97, 15, 77], ⟨479, true, (15521/100000)⟩⟩, ⟨.polynomial 16, [28, 84, 19, 91, 72], ⟨359, true, (173937/1000000)⟩⟩, ⟨.polynomial 17, [20, 3, 28, 85, 73], ⟨589, true, (122819/1000000)⟩⟩, ⟨.polynomial 18, [51, 103, 8, 5, 28, 104, 62], ⟨47, true, (71483/500000)⟩⟩, ⟨.polynomial 60, [96, 102, 51, 107, 91, 24, 72], ⟨346, true, (28603/200000)⟩⟩, ⟨.polynomial 61, [90, 31, 37, 108, 5, 103, 50], ⟨369, true, (190813/1000000)⟩⟩, ⟨.polynomial 20, [4, 111, 24, 42, 33, 100, 81], ⟨269, true, (859/6250)⟩⟩, ⟨.polynomial 21, [111, 100, 5, 9, 25, 24, 80], ⟨257, true, (10793/50000)⟩⟩]
def state12 : List Endpoint := [⟨257, true, (10793/50000)⟩, ⟨269, true, (859/6250)⟩, ⟨369, true, (190813/1000000)⟩, ⟨346, true, (28603/200000)⟩, ⟨47, true, (71483/500000)⟩, ⟨589, true, (122819/1000000)⟩, ⟨359, true, (173937/1000000)⟩, ⟨479, true, (15521/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [55, 101, 87, 23, 90, 1, 66], ⟨467, true, (32227/200000)⟩⟩, ⟨.polynomial 26, [57, 96, 103, 101, 104, 98, 73], ⟨456, true, (196339/1000000)⟩⟩, ⟨.polynomial 27, [8, 112, 28, 5, 37, 0, 85], ⟨469, true, (45383/200000)⟩⟩, ⟨.polynomial 29, [114, 43, 19, 45, 37, 96, 84], ⟨678, true, (110521/1000000)⟩⟩, ⟨.polynomial 30, [14, 109, 105], ⟨29, true, (8229/25000)⟩⟩, ⟨.polynomial 31, [23, 47, 98], ⟨37, true, (1036/3125)⟩⟩, ⟨.polynomial 33, [10, 111, 13], ⟨49, true, (48897/125000)⟩⟩, ⟨.polynomial 35, [51, 109, 22], ⟨235, true, (101583/250000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (101583/250000)⟩, ⟨49, true, (48897/125000)⟩, ⟨37, true, (1036/3125)⟩, ⟨29, true, (8229/25000)⟩, ⟨678, true, (110521/1000000)⟩, ⟨469, true, (45383/200000)⟩, ⟨456, true, (196339/1000000)⟩, ⟨467, true, (32227/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨235, true, (101583/250000)⟩, ⟨49, true, (48897/125000)⟩, ⟨37, true, (1036/3125)⟩, ⟨29, true, (8229/25000)⟩, ⟨678, true, (110521/1000000)⟩, ⟨469, true, (45383/200000)⟩, ⟨456, true, (196339/1000000)⟩, ⟨467, true, (32227/200000)⟩, ⟨257, true, (10793/50000)⟩, ⟨269, true, (859/6250)⟩, ⟨369, true, (190813/1000000)⟩, ⟨47, true, (71483/500000)⟩, ⟨589, true, (122819/1000000)⟩, ⟨359, true, (173937/1000000)⟩, ⟨489, true, (14801/125000)⟩, ⟨27, true, (3579/25000)⟩, ⟨127, true, (1977/15625)⟩, ⟨149, true, (31631/250000)⟩, ⟨145, true, (125329/1000000)⟩, ⟨138, true, (61123/500000)⟩, ⟨126, true, (37199/250000)⟩, ⟨36, true, (28651/250000)⟩, ⟨28, true, (30019/250000)⟩, ⟨237, true, (79811/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨48, true, (66097/200000)⟩, ⟨124, true, (349797/500000)⟩, ⟨39, true, (355323/500000)⟩, ⟨679, true, (27699/250000)⟩, ⟨67, true, (30979/250000)⟩, ⟨236, true, (253/2000)⟩, ⟨237, false, (264803/500000)⟩, ⟨78, false, (10327/20000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨169, false, (85031993723/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 25, 26, 27, 33, 34, 36, 41, 43, 48, 50, 52, 60, 61, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [30, 9, 10], ⟨239, true, (454753/1000000)⟩⟩, ⟨.polynomial 37, [75, 74, 7], ⟨245, true, (382339/1000000)⟩⟩, ⟨.polynomial 38, [76, 11, 7], ⟨249, true, (91471/200000)⟩⟩, ⟨.polynomial 39, [11, 19, 63], ⟨125, true, (108847/250000)⟩⟩, ⟨.polynomial 41, [65, 11, 62], ⟨146, true, (69427/200000)⟩⟩, ⟨.polynomial 62, [30, 37], ⟨478, true, (6547/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [62, 78, 82, 21, 28, 52], ⟨78, false, (128679/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [63, 79, 83, 22, 90, 7, 20], ⟨357, true, (3837/12500)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (3837/12500)⟩, ⟨78, false, (128679/250000)⟩, ⟨478, true, (6547/40000)⟩, ⟨146, true, (69427/200000)⟩, ⟨125, true, (108847/250000)⟩, ⟨249, true, (91471/200000)⟩, ⟨245, true, (382339/1000000)⟩, ⟨239, true, (454753/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [64, 80, 84, 23, 35, 7], ⟨379, true, (112547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [65, 81, 85, 24, 10, 6], ⟨479, true, (163891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,9, false⟩, [43, 74, 39, 31, 13, 53, 82], ⟨269, false, (1102/3125)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [44, 75, 40, 32, 94, 3], ⟨356, true, (38007/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [45, 76, 41, 33, 37, 82, 6], ⟨468, true, (1927/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [64, 74, 92, 24, 37, 75, 72], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 74, 93, 94, 98, 87, 34], ⟨267, true, (50431/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [62, 43, 91, 44, 40, 2, 29], ⟨478, true, (43749/250000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (43749/250000)⟩, ⟨267, true, (50431/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (1927/12500)⟩, ⟨356, true, (38007/200000)⟩, ⟨269, false, (1102/3125)⟩, ⟨479, true, (163891/1000000)⟩, ⟨379, true, (112547/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 20, 93, 45, 102, 39, 91], ⟨236, true, (66939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [62, 5, 90, 0, 32, 19, 97], ⟨67, true, (67559/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [63, 6, 91, 1, 21, 45, 42], ⟨69, true, (89827/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [64, 7, 92, 2, 91, 10, 5], ⟨679, true, (113903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [51, 84, 5, 3, 17, 89, 10], ⟨469, true, (29273/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [63, 27, 94, 95, 47, 17], ⟨126, true, (6119/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [64, 28, 95, 96, 63, 40], ⟨146, false, (62333/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 18, 1, 97, 98, 93, 42], ⟨368, true, (96103/1000000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (96103/1000000)⟩, ⟨146, false, (62333/100000)⟩, ⟨126, true, (6119/40000)⟩, ⟨469, true, (29273/125000)⟩, ⟨679, true, (113903/1000000)⟩, ⟨69, true, (89827/250000)⟩, ⟨67, true, (67559/500000)⟩, ⟨236, true, (66939/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 82, 31, 85, 50, 2], ⟨127, true, (63601/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [60, 5, 82, 83, 110, 109, 28], ⟨27, true, (144657/1000000)⟩⟩, ⟨.polynomial 43, [90, 6], ⟨39, true, (713753/1000000)⟩⟩, ⟨.polynomial 44, [31, 7], ⟨89, true, (365637/500000)⟩⟩, ⟨.polynomial 45, [13, 86], ⟨124, true, (87589/125000)⟩⟩, ⟨.polynomial 0, [3, 105, 101], ⟨29, true, (330657/1000000)⟩⟩, ⟨.polynomial 46, [51, 12, 94], ⟨37, true, (171361/500000)⟩⟩, ⟨.polynomial 47, [83, 52, 12], ⟨369, false, (44947/125000)⟩⟩]
def state17 : List Endpoint := [⟨369, false, (44947/125000)⟩, ⟨37, true, (171361/500000)⟩, ⟨29, true, (330657/1000000)⟩, ⟨124, true, (87589/125000)⟩, ⟨89, true, (365637/500000)⟩, ⟨39, true, (713753/1000000)⟩, ⟨27, true, (144657/1000000)⟩, ⟨127, true, (63601/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨369, false, (44947/125000)⟩, ⟨37, true, (171361/500000)⟩, ⟨29, true, (330657/1000000)⟩, ⟨124, true, (87589/125000)⟩, ⟨89, true, (365637/500000)⟩, ⟨39, true, (713753/1000000)⟩, ⟨127, true, (63601/500000)⟩, ⟨368, true, (96103/1000000)⟩, ⟨146, false, (62333/100000)⟩, ⟨469, true, (29273/125000)⟩, ⟨679, true, (113903/1000000)⟩, ⟨69, true, (89827/250000)⟩, ⟨67, true, (67559/500000)⟩, ⟨236, true, (66939/500000)⟩, ⟨478, true, (43749/250000)⟩, ⟨267, true, (50431/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (1927/12500)⟩, ⟨269, false, (1102/3125)⟩, ⟨479, true, (163891/1000000)⟩, ⟨379, true, (112547/500000)⟩, ⟨357, true, (3837/12500)⟩, ⟨78, false, (128679/250000)⟩, ⟨146, true, (69427/200000)⟩, ⟨245, true, (382339/1000000)⟩, ⟨257, true, (10793/50000)⟩, ⟨269, true, (859/6250)⟩, ⟨369, true, (190813/1000000)⟩, ⟨47, true, (71483/500000)⟩, ⟨589, true, (122819/1000000)⟩, ⟨149, true, (31631/250000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 30, 40, 41, 42, 43, 44, 49, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 1, [49, 1, 73], ⟨379, false, (198883/500000)⟩⟩, ⟨.polynomial 48, [79, 75, 18], ⟨48, true, (1063/3125)⟩⟩, ⟨.polynomial 49, [30, 75, 21], ⟨49, true, (399857/1000000)⟩⟩, ⟨.polynomial 50, [80, 76, 19], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 63, [47, 78, 15], ⟨689, false, (424187/1000000)⟩⟩, ⟨.polynomial 51, [18, 20, 66], ⟨237, true, (16387/50000)⟩⟩, ⟨.polynomial 52, [19, 32, 33], ⟨239, true, (462131/1000000)⟩⟩, ⟨.polynomial 3, [78, 33, 16], ⟨249, true, (29039/62500)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (29039/62500)⟩, ⟨239, true, (462131/1000000)⟩, ⟨237, true, (16387/50000)⟩, ⟨689, false, (424187/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨49, true, (399857/1000000)⟩, ⟨48, true, (1063/3125)⟩, ⟨379, false, (198883/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [33, 14, 65], ⟨125, true, (218031/500000)⟩⟩, ⟨.polynomial 54, [15, 78, 63], ⟨129, true, (156601/500000)⟩⟩, ⟨.polynomial 55, [72, 30, 64], ⟨139, true, (205547/500000)⟩⟩, ⟨.polynomial 64, [66, 65, 21], ⟨169, true, (299903/1000000)⟩⟩, ⟨.polynomial 4, [94, 16, 14, 91, 61], ⟨28, true, (30527/250000)⟩⟩, ⟨.polynomial 5, [92, 24, 18, 87, 56], ⟨36, true, (23519/200000)⟩⟩, ⟨.polynomial 6, [17, 84, 85, 5, 53], ⟨126, true, (153217/1000000)⟩⟩, ⟨.polynomial 7, [94, 81, 20, 82, 67], ⟨389, true, (112863/1000000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (112863/1000000)⟩, ⟨126, true, (153217/1000000)⟩, ⟨36, true, (23519/200000)⟩, ⟨28, true, (30527/250000)⟩, ⟨169, true, (299903/1000000)⟩, ⟨139, true, (205547/500000)⟩, ⟨129, true, (156601/500000)⟩, ⟨125, true, (218031/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [96, 77, 2, 37, 47], ⟨356, true, (38379/200000)⟩⟩, ⟨.polynomial 57, [80, 1, 6, 24, 17], ⟨138, true, (69531/500000)⟩⟩, ⟨.polynomial 58, [42, 48, 21, 77, 55], ⟨145, true, (6477/50000)⟩⟩, ⟨.polynomial 10, [22, 75, 9, 0, 55], ⟨149, true, (5141/40000)⟩⟩, ⟨.polynomial 11, [23, 75, 5, 78, 28], ⟨127, true, (25481/200000)⟩⟩, ⟨.polynomial 12, [7, 9, 32, 84, 21], ⟨16, true, (19101/100000)⟩⟩, ⟨.polynomial 65, [96, 49, 33, 29, 17], ⟨36, true, (61619/500000)⟩⟩, ⟨.polynomial 13, [24, 92, 96, 17, 22], ⟨27, true, (156757/1000000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (156757/1000000)⟩, ⟨36, true, (61619/500000)⟩, ⟨16, true, (19101/100000)⟩, ⟨127, true, (25481/200000)⟩, ⟨149, true, (5141/40000)⟩, ⟨145, true, (6477/50000)⟩, ⟨138, true, (69531/500000)⟩, ⟨356, true, (38379/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [22, 53, 28, 84, 69], ⟨489, true, (15657/125000)⟩⟩, ⟨.polynomial 59, [30, 94, 98, 18, 78], ⟨379, true, (227119/1000000)⟩⟩, ⟨.polynomial 15, [23, 95, 99, 18, 79], ⟨479, true, (41743/250000)⟩⟩, ⟨.polynomial 16, [32, 86, 23, 93, 74], ⟨359, true, (87587/500000)⟩⟩, ⟨.polynomial 17, [24, 3, 32, 87, 75], ⟨589, true, (31773/250000)⟩⟩, ⟨.polynomial 18, [53, 105, 10, 5, 32, 106, 65], ⟨47, true, (18389/125000)⟩⟩, ⟨.polynomial 61, [91, 34, 40, 109, 4, 104, 52], ⟨369, true, (195763/1000000)⟩⟩, ⟨.polynomial 20, [3, 112, 27, 44, 36, 101, 82], ⟨269, true, (35219/250000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (35219/250000)⟩, ⟨369, true, (195763/1000000)⟩, ⟨47, true, (18389/125000)⟩, ⟨589, true, (31773/250000)⟩, ⟨359, true, (87587/500000)⟩, ⟨479, true, (41743/250000)⟩, ⟨379, true, (227119/1000000)⟩, ⟨489, true, (15657/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [91, 113, 28, 103, 29, 102, 50], ⟨45, true, (52591/250000)⟩⟩, ⟨.polynomial 21, [113, 102, 5, 9, 29, 27, 82], ⟨257, true, (55781/250000)⟩⟩, ⟨.polynomial 23, [57, 103, 89, 26, 92, 2, 69], ⟨467, true, (85599/500000)⟩⟩, ⟨.polynomial 26, [59, 98, 105, 103, 106, 100, 76], ⟨456, true, (197767/1000000)⟩⟩, ⟨.polynomial 29, [115, 46, 20, 48, 40, 97, 85], ⟨678, true, (113847/1000000)⟩⟩, ⟨.polynomial 30, [13, 110, 106], ⟨29, true, (342757/1000000)⟩⟩, ⟨.polynomial 67, [15, 16, 101], ⟨13, true, (25453/62500)⟩⟩, ⟨.polynomial 31, [16, 51, 100], ⟨37, true, (87839/250000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (87839/250000)⟩, ⟨13, true, (25453/62500)⟩, ⟨29, true, (342757/1000000)⟩, ⟨678, true, (113847/1000000)⟩, ⟨456, true, (197767/1000000)⟩, ⟨467, true, (85599/500000)⟩, ⟨257, true, (55781/250000)⟩, ⟨45, true, (52591/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨37, true, (87839/250000)⟩, ⟨13, true, (25453/62500)⟩, ⟨29, true, (342757/1000000)⟩, ⟨678, true, (113847/1000000)⟩, ⟨456, true, (197767/1000000)⟩, ⟨467, true, (85599/500000)⟩, ⟨257, true, (55781/250000)⟩, ⟨45, true, (52591/250000)⟩, ⟨269, true, (35219/250000)⟩, ⟨369, true, (195763/1000000)⟩, ⟨47, true, (18389/125000)⟩, ⟨589, true, (31773/250000)⟩, ⟨359, true, (87587/500000)⟩, ⟨479, true, (41743/250000)⟩, ⟨489, true, (15657/125000)⟩, ⟨27, true, (156757/1000000)⟩, ⟨36, true, (61619/500000)⟩, ⟨127, true, (25481/200000)⟩, ⟨149, true, (5141/40000)⟩, ⟨145, true, (6477/50000)⟩, ⟨138, true, (69531/500000)⟩, ⟨356, true, (38379/200000)⟩, ⟨389, true, (112863/1000000)⟩, ⟨126, true, (153217/1000000)⟩, ⟨28, true, (30527/250000)⟩, ⟨237, true, (16387/50000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨48, true, (1063/3125)⟩, ⟨124, true, (87589/125000)⟩, ⟨39, true, (713753/1000000)⟩, ⟨469, true, (29273/125000)⟩, ⟨679, true, (113903/1000000)⟩, ⟨67, true, (67559/500000)⟩, ⟨236, true, (66939/500000)⟩, ⟨478, true, (43749/250000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 34, 36, 38, 43, 45, 49, 50, 52, 53, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [10, 77, 13], ⟨49, true, (101771/250000)⟩⟩, ⟨.polynomial 35, [34, 75, 22], ⟨235, true, (418773/1000000)⟩⟩, ⟨.polynomial 36, [35, 10, 11], ⟨239, true, (470517/1000000)⟩⟩, ⟨.polynomial 37, [78, 77, 7], ⟨245, true, (383767/1000000)⟩⟩, ⟨.polynomial 38, [79, 12, 34], ⟨249, true, (23403/50000)⟩⟩, ⟨.polynomial 39, [11, 22, 66], ⟨125, true, (443529/1000000)⟩⟩, ⟨.polynomial 41, [68, 11, 65], ⟨146, true, (178599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [64, 80, 84, 22, 31, 54], ⟨78, false, (128581/250000)⟩⟩]
def state23 : List Endpoint := [⟨78, false, (128581/250000)⟩, ⟨146, true, (178599/500000)⟩, ⟨125, true, (443529/1000000)⟩, ⟨249, true, (23403/50000)⟩, ⟨245, true, (383767/1000000)⟩, ⟨239, true, (470517/1000000)⟩, ⟨235, true, (418773/1000000)⟩, ⟨49, true, (101771/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [65, 81, 85, 23, 92, 6, 20], ⟨357, true, (155061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [66, 82, 86, 24, 38, 6], ⟨379, true, (228739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [67, 83, 87, 25, 17, 6, 73], ⟨457, true, (171829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [68, 84, 88, 26, 10, 6], ⟨479, true, (21129/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,9, false⟩, [47, 77, 44, 28, 14, 56, 85], ⟨269, false, (167639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [48, 78, 45, 29, 97, 4], ⟨356, true, (98097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [49, 79, 46, 30, 41, 85, 48], ⟨468, true, (80023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [50, 80, 47, 31, 14, 85, 3], ⟨469, true, (29931/125000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (29931/125000)⟩, ⟨468, true, (80023/500000)⟩, ⟨356, true, (98097/500000)⟩, ⟨269, false, (167639/500000)⟩, ⟨479, true, (21129/125000)⟩, ⟨457, true, (171829/1000000)⟩, ⟨379, true, (228739/1000000)⟩, ⟨357, true, (155061/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 78, 96, 26, 42, 79, 76], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 78, 97, 98, 102, 91, 40], ⟨267, true, (20297/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [66, 49, 95, 50, 45, 3, 32], ⟨478, true, (45931/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 22, 97, 51, 105, 44, 95], ⟨236, true, (27089/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [66, 6, 94, 0, 35, 20, 101], ⟨67, true, (141521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [67, 7, 95, 1, 23, 50, 47], ⟨69, true, (91301/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [68, 8, 96, 2, 95, 12, 5], ⟨679, true, (11447/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [66, 27, 97, 98, 51, 17], ⟨126, true, (154223/1000000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (154223/1000000)⟩, ⟨679, true, (11447/100000)⟩, ⟨69, true, (91301/250000)⟩, ⟨67, true, (141521/1000000)⟩, ⟨236, true, (27089/200000)⟩, ⟨478, true, (45931/250000)⟩, ⟨267, true, (20297/200000)⟩, ⟨579, true, (2979/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [67, 28, 98, 99, 66, 43], ⟨146, false, (311381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 18, 1, 100, 101, 96, 45], ⟨368, true, (97887/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 85, 31, 88, 54, 2], ⟨127, true, (127671/1000000)⟩⟩, ⟨.polynomial 43, [92, 4], ⟨39, true, (8929/12500)⟩⟩, ⟨.polynomial 44, [31, 5], ⟨89, true, (735167/1000000)⟩⟩, ⟨.polynomial 45, [11, 88], ⟨124, true, (140267/200000)⟩⟩, ⟨.polynomial 46, [46, 9, 95], ⟨37, true, (357759/1000000)⟩⟩, ⟨.polynomial 47, [84, 47, 9], ⟨369, false, (172523/500000)⟩⟩]
def state26 : List Endpoint := [⟨369, false, (172523/500000)⟩, ⟨37, true, (357759/1000000)⟩, ⟨124, true, (140267/200000)⟩, ⟨89, true, (735167/1000000)⟩, ⟨39, true, (8929/12500)⟩, ⟨127, true, (127671/1000000)⟩, ⟨368, true, (97887/1000000)⟩, ⟨146, false, (311381/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨369, false, (172523/500000)⟩, ⟨37, true, (357759/1000000)⟩, ⟨124, true, (140267/200000)⟩, ⟨89, true, (735167/1000000)⟩, ⟨39, true, (8929/12500)⟩, ⟨127, true, (127671/1000000)⟩, ⟨368, true, (97887/1000000)⟩, ⟨679, true, (11447/100000)⟩, ⟨69, true, (91301/250000)⟩, ⟨67, true, (141521/1000000)⟩, ⟨236, true, (27089/200000)⟩, ⟨478, true, (45931/250000)⟩, ⟨267, true, (20297/200000)⟩, ⟨579, true, (2979/25000)⟩, ⟨469, true, (29931/125000)⟩, ⟨468, true, (80023/500000)⟩, ⟨356, true, (98097/500000)⟩, ⟨269, false, (167639/500000)⟩, ⟨479, true, (21129/125000)⟩, ⟨457, true, (171829/1000000)⟩, ⟨379, true, (228739/1000000)⟩, ⟨78, false, (128581/250000)⟩, ⟨146, true, (178599/500000)⟩, ⟨245, true, (383767/1000000)⟩, ⟨13, true, (25453/62500)⟩, ⟨29, true, (342757/1000000)⟩, ⟨269, true, (35219/250000)⟩, ⟨369, true, (195763/1000000)⟩, ⟨47, true, (18389/125000)⟩, ⟨589, true, (31773/250000)⟩, ⟨36, true, (61619/500000)⟩, ⟨149, true, (5141/40000)⟩, ⟨389, true, (112863/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨125, false, (51831319847/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (6433750125464093/63001000000000000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 33, 34, 40, 41, 42, 43, 48, 50, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [51, 1, 75], ⟨379, false, (382729/1000000)⟩⟩, ⟨.polynomial 48, [81, 77, 16], ⟨48, true, (173023/500000)⟩⟩, ⟨.polynomial 49, [30, 77, 20], ⟨49, true, (51143/125000)⟩⟩, ⟨.polynomial 50, [82, 78, 16], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 63, [49, 80, 12], ⟨689, false, (418291/1000000)⟩⟩, ⟨.polynomial 68, [15, 77, 21], ⟨235, true, (424639/1000000)⟩⟩, ⟨.polynomial 51, [16, 18, 69], ⟨237, true, (32993/100000)⟩⟩, ⟨.polynomial 52, [17, 33, 34], ⟨239, true, (118021/250000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (118021/250000)⟩, ⟨237, true, (32993/100000)⟩, ⟨235, true, (424639/1000000)⟩, ⟨689, false, (418291/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨49, true, (51143/125000)⟩, ⟨48, true, (173023/500000)⟩, ⟨379, false, (382729/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 3, [81, 34, 22], ⟨249, true, (118331/250000)⟩⟩, ⟨.polynomial 54, [14, 80, 65], ⟨129, true, (313671/1000000)⟩⟩, ⟨.polynomial 55, [74, 30, 66], ⟨139, true, (414739/1000000)⟩⟩, ⟨.polynomial 64, [68, 67, 18], ⟨169, true, (30047/100000)⟩⟩, ⟨.polynomial 4, [96, 15, 37, 93, 63], ⟨28, true, (4961/40000)⟩⟩, ⟨.polynomial 69, [97, 45, 17, 87, 55], ⟨38, true, (102163/1000000)⟩⟩, ⟨.polynomial 7, [0, 82, 18, 83, 68], ⟨389, true, (112941/1000000)⟩⟩, ⟨.polynomial 57, [80, 0, 4, 21, 15], ⟨138, true, (148099/1000000)⟩⟩]
def state28 : List Endpoint := [⟨138, true, (148099/1000000)⟩, ⟨389, true, (112941/1000000)⟩, ⟨38, true, (102163/1000000)⟩, ⟨28, true, (4961/40000)⟩, ⟨169, true, (30047/100000)⟩, ⟨139, true, (414739/1000000)⟩, ⟨129, true, (313671/1000000)⟩, ⟨249, true, (118331/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [39, 47, 18, 77, 55], ⟨145, true, (2042/15625)⟩⟩, ⟨.polynomial 10, [19, 75, 7, 0, 55], ⟨149, true, (129107/1000000)⟩⟩, ⟨.polynomial 12, [48, 6, 26, 83, 18], ⟨16, true, (823/4000)⟩⟩, ⟨.polynomial 65, [95, 46, 27, 25, 14], ⟨36, true, (32247/250000)⟩⟩, ⟨.polynomial 70, [30, 8, 46, 85, 20], ⟨126, true, (155917/1000000)⟩⟩, ⟨.polynomial 13, [22, 92, 96, 14, 20], ⟨27, true, (83551/500000)⟩⟩, ⟨.polynomial 14, [20, 51, 25, 84, 69], ⟨489, true, (128181/1000000)⟩⟩, ⟨.polynomial 59, [27, 94, 98, 15, 78], ⟨379, true, (229151/1000000)⟩⟩]
def state29 : List Endpoint := [⟨379, true, (229151/1000000)⟩, ⟨489, true, (128181/1000000)⟩, ⟨27, true, (83551/500000)⟩, ⟨126, true, (155917/1000000)⟩, ⟨36, true, (32247/250000)⟩, ⟨16, true, (823/4000)⟩, ⟨149, true, (129107/1000000)⟩, ⟨145, true, (2042/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 15, [21, 95, 99, 15, 79], ⟨479, true, (85223/500000)⟩⟩, ⟨.polynomial 16, [29, 86, 21, 93, 74], ⟨359, true, (43837/250000)⟩⟩, ⟨.polynomial 17, [22, 3, 29, 87, 75], ⟨589, true, (64323/500000)⟩⟩, ⟨.polynomial 61, [90, 30, 34, 13, 3, 103, 48], ⟨369, true, (39421/200000)⟩⟩, ⟨.polynomial 20, [2, 111, 24, 38, 32, 100, 81], ⟨269, true, (70777/500000)⟩⟩, ⟨.polynomial 66, [90, 112, 25, 102, 26, 101, 46], ⟨45, true, (223931/1000000)⟩⟩, ⟨.polynomial 23, [52, 101, 87, 21, 90, 1, 67], ⟨467, true, (43673/250000)⟩⟩, ⟨.polynomial 71, [1, 95, 50, 55, 110, 101, 67], ⟨47, true, (76643/500000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (76643/500000)⟩, ⟨467, true, (43673/250000)⟩, ⟨45, true, (223931/1000000)⟩, ⟨269, true, (70777/500000)⟩, ⟨369, true, (39421/200000)⟩, ⟨589, true, (64323/500000)⟩, ⟨359, true, (43837/250000)⟩, ⟨479, true, (85223/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨47, true, (76643/500000)⟩, ⟨467, true, (43673/250000)⟩, ⟨45, true, (223931/1000000)⟩, ⟨269, true, (70777/500000)⟩, ⟨369, true, (39421/200000)⟩, ⟨589, true, (64323/500000)⟩, ⟨359, true, (43837/250000)⟩, ⟨479, true, (85223/500000)⟩, ⟨489, true, (128181/1000000)⟩, ⟨27, true, (83551/500000)⟩, ⟨126, true, (155917/1000000)⟩, ⟨36, true, (32247/250000)⟩, ⟨16, true, (823/4000)⟩, ⟨149, true, (129107/1000000)⟩, ⟨138, true, (148099/1000000)⟩, ⟨389, true, (112941/1000000)⟩, ⟨38, true, (102163/1000000)⟩, ⟨28, true, (4961/40000)⟩, ⟨237, true, (32993/100000)⟩, ⟨235, true, (424639/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨48, true, (173023/500000)⟩, ⟨89, true, (735167/1000000)⟩, ⟨39, true, (8929/12500)⟩, ⟨679, true, (11447/100000)⟩, ⟨69, true, (91301/250000)⟩, ⟨67, true, (141521/1000000)⟩, ⟨236, true, (27089/200000)⟩, ⟨478, true, (45931/250000)⟩, ⟨469, true, (29931/125000)⟩, ⟨245, true, (383767/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 25, 26, 28, 30, 35, 36, 39, 40, 41, 42, 43, 46, 55, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [30, 62, 69, 67, 70, 64, 40], ⟨456, true, (12373/62500)⟩⟩, ⟨.polynomial 29, [17, 25, 16, 27, 23, 61, 49], ⟨678, true, (115237/1000000)⟩⟩, ⟨.polynomial 30, [11, 74, 70], ⟨29, true, (176551/500000)⟩⟩, ⟨.polynomial 67, [14, 15, 65], ⟨13, true, (213869/500000)⟩⟩, ⟨.polynomial 31, [15, 30, 64], ⟨37, true, (363509/1000000)⟩⟩, ⟨.polynomial 33, [5, 77, 12], ⟨49, true, (104183/250000)⟩⟩, ⟨.polynomial 36, [33, 9, 10], ⟨239, true, (59263/125000)⟩⟩, ⟨.polynomial 37, [77, 76, 6], ⟨245, true, (11999/31250)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (11999/31250)⟩, ⟨239, true, (59263/125000)⟩, ⟨49, true, (104183/250000)⟩, ⟨37, true, (363509/1000000)⟩, ⟨13, true, (213869/500000)⟩, ⟨29, true, (176551/500000)⟩, ⟨678, true, (115237/1000000)⟩, ⟨456, true, (12373/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [78, 11, 37], ⟨249, true, (237001/500000)⟩⟩, ⟨.polynomial 41, [66, 10, 63], ⟨146, true, (90173/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [62, 78, 82, 19, 27, 52], ⟨78, false, (256977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [63, 79, 83, 20, 89, 30, 17], ⟨357, true, (155681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [64, 80, 84, 21, 35, 5], ⟨379, true, (229541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [65, 81, 85, 22, 15, 5, 71], ⟨457, true, (21811/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [66, 82, 86, 23, 8, 5], ⟨479, true, (172043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,9, false⟩, [46, 75, 41, 26, 12, 54, 83], ⟨269, false, (323473/1000000)⟩⟩]
def state32 : List Endpoint := [⟨269, false, (323473/1000000)⟩, ⟨479, true, (172043/1000000)⟩, ⟨457, true, (21811/125000)⟩, ⟨379, true, (229541/1000000)⟩, ⟨357, true, (155681/500000)⟩, ⟨78, false, (256977/500000)⟩, ⟨146, true, (90173/250000)⟩, ⟨249, true, (237001/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [47, 76, 42, 27, 94, 4], ⟨356, true, (200131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 77, 43, 28, 38, 83, 45], ⟨468, true, (164391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [49, 78, 44, 29, 12, 83, 3], ⟨469, true, (122029/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, false⟩, [67, 23, 44, 30, 98, 16], ⟨26, true, (47697/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [67, 77, 95, 20, 40, 78, 75], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 77, 96, 97, 1, 90, 31], ⟨267, true, (102203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [65, 46, 94, 48, 43, 4, 30], ⟨478, true, (1879/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 21, 96, 49, 102, 41, 94], ⟨236, true, (2123/15625)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (2123/15625)⟩, ⟨478, true, (1879/10000)⟩, ⟨267, true, (102203/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨26, true, (47697/500000)⟩, ⟨469, true, (122029/500000)⟩, ⟨468, true, (164391/1000000)⟩, ⟨356, true, (200131/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [65, 7, 93, 0, 33, 19, 100], ⟨67, true, (29221/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [66, 8, 94, 1, 22, 48, 45], ⟨69, true, (92109/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [67, 9, 95, 2, 94, 13, 5], ⟨679, true, (3581/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 17, 37, 97, 98, 93, 41], ⟨368, true, (49423/500000)⟩⟩, ⟨.polynomial 43, [88, 1], ⟨39, true, (357221/500000)⟩⟩, ⟨.polynomial 44, [27, 2], ⟨89, true, (736679/1000000)⟩⟩, ⟨.polynomial 45, [8, 84], ⟨124, true, (702053/1000000)⟩⟩, ⟨.polynomial 46, [42, 6, 91], ⟨37, true, (368093/1000000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (368093/1000000)⟩, ⟨124, true, (702053/1000000)⟩, ⟨89, true, (736679/1000000)⟩, ⟨39, true, (357221/500000)⟩, ⟨368, true, (49423/500000)⟩, ⟨679, true, (3581/31250)⟩, ⟨69, true, (92109/250000)⟩, ⟨67, true, (29221/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [80, 43, 6], ⟨369, false, (5251/15625)⟩⟩, ⟨.polynomial 1, [81, 1, 105], ⟨379, false, (74479/200000)⟩⟩, ⟨.polynomial 48, [111, 107, 16], ⟨48, true, (350391/1000000)⟩⟩, ⟨.polynomial 49, [35, 107, 20], ⟨49, true, (418329/1000000)⟩⟩, ⟨.polynomial 50, [112, 108, 15], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 63, [79, 110, 11], ⟨689, false, (415059/1000000)⟩⟩, ⟨.polynomial 68, [14, 107, 21], ⟨235, true, (429003/1000000)⟩⟩, ⟨.polynomial 51, [15, 17, 99], ⟨237, true, (13243/40000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (13243/40000)⟩, ⟨235, true, (429003/1000000)⟩, ⟨689, false, (415059/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨49, true, (418329/1000000)⟩, ⟨48, true, (350391/1000000)⟩, ⟨379, false, (74479/200000)⟩, ⟨369, false, (5251/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨237, true, (13243/40000)⟩, ⟨235, true, (429003/1000000)⟩, ⟨689, false, (415059/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨49, true, (418329/1000000)⟩, ⟨48, true, (350391/1000000)⟩, ⟨379, false, (74479/200000)⟩, ⟨369, false, (5251/15625)⟩, ⟨37, true, (368093/1000000)⟩, ⟨124, true, (702053/1000000)⟩, ⟨89, true, (736679/1000000)⟩, ⟨39, true, (357221/500000)⟩, ⟨368, true, (49423/500000)⟩, ⟨679, true, (3581/31250)⟩, ⟨69, true, (92109/250000)⟩, ⟨67, true, (29221/200000)⟩, ⟨236, true, (2123/15625)⟩, ⟨478, true, (1879/10000)⟩, ⟨469, true, (122029/500000)⟩, ⟨269, false, (323473/1000000)⟩, ⟨457, true, (21811/125000)⟩, ⟨379, true, (229541/1000000)⟩, ⟨78, false, (256977/500000)⟩, ⟨146, true, (90173/250000)⟩, ⟨245, true, (11999/31250)⟩, ⟨13, true, (213869/500000)⟩, ⟨29, true, (176551/500000)⟩, ⟨269, true, (70777/500000)⟩, ⟨369, true, (39421/200000)⟩, ⟨589, true, (64323/500000)⟩, ⟨36, true, (32247/250000)⟩, ⟨149, true, (129107/1000000)⟩, ⟨389, true, (112941/1000000)⟩, ⟨38, true, (102163/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 26, 27, 29, 30, 32, 36, 37, 43, 44, 45, 51, 53, 55, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [16, 27, 28], ⟨239, true, (474531/1000000)⟩⟩, ⟨.polynomial 3, [74, 28, 19], ⟨249, true, (119653/250000)⟩⟩, ⟨.polynomial 55, [66, 23, 58], ⟨139, true, (415541/1000000)⟩⟩, ⟨.polynomial 64, [60, 59, 16], ⟨169, true, (18787/62500)⟩⟩, ⟨.polynomial 72, [86, 18, 30, 34, 55], ⟨26, true, (47877/500000)⟩⟩, ⟨.polynomial 4, [87, 15, 31, 38, 56], ⟨28, true, (62739/500000)⟩⟩, ⟨.polynomial 69, [88, 38, 17, 80, 48], ⟨38, true, (25547/250000)⟩⟩, ⟨.polynomial 7, [0, 75, 18, 76, 61], ⟨389, true, (56481/500000)⟩⟩]
def state36 : List Endpoint := [⟨389, true, (56481/500000)⟩, ⟨38, true, (25547/250000)⟩, ⟨28, true, (62739/500000)⟩, ⟨26, true, (47877/500000)⟩, ⟨169, true, (18787/62500)⟩, ⟨139, true, (415541/1000000)⟩, ⟨249, true, (119653/250000)⟩, ⟨239, true, (474531/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [73, 0, 5, 20, 15], ⟨138, true, (76741/500000)⟩⟩, ⟨.polynomial 58, [33, 40, 18, 70, 48], ⟨145, true, (131049/1000000)⟩⟩, ⟨.polynomial 12, [40, 6, 24, 75, 17], ⟨16, true, (217331/1000000)⟩⟩, ⟨.polynomial 65, [87, 39, 25, 23, 13], ⟨36, true, (131907/1000000)⟩⟩, ⟨.polynomial 70, [28, 8, 39, 77, 19], ⟨126, true, (160703/1000000)⟩⟩, ⟨.polynomial 13, [21, 84, 88, 13, 19], ⟨27, true, (87303/500000)⟩⟩, ⟨.polynomial 14, [19, 43, 24, 76, 61], ⟨489, true, (129593/1000000)⟩⟩, ⟨.polynomial 59, [26, 86, 90, 14, 70], ⟨379, true, (229647/1000000)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (229647/1000000)⟩, ⟨489, true, (129593/1000000)⟩, ⟨27, true, (87303/500000)⟩, ⟨126, true, (160703/1000000)⟩, ⟨36, true, (131907/1000000)⟩, ⟨16, true, (217331/1000000)⟩, ⟨145, true, (131049/1000000)⟩, ⟨138, true, (76741/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 15, [20, 87, 91, 14, 71], ⟨479, true, (86621/500000)⟩⟩, ⟨.polynomial 16, [28, 78, 20, 85, 66], ⟨359, true, (1403/8000)⟩⟩, ⟨.polynomial 17, [21, 3, 28, 79, 67], ⟨589, true, (129337/1000000)⟩⟩, ⟨.polynomial 61, [82, 29, 32, 12, 3, 95, 41], ⟨369, true, (4941/25000)⟩⟩, ⟨.polynomial 20, [2, 15, 23, 36, 31, 92, 73], ⟨269, true, (35569/250000)⟩⟩, ⟨.polynomial 66, [82, 16, 24, 94, 25, 93, 40], ⟨45, true, (58887/250000)⟩⟩, ⟨.polynomial 23, [45, 93, 79, 20, 82, 1, 60], ⟨467, true, (441/2500)⟩⟩, ⟨.polynomial 71, [1, 87, 43, 48, 102, 93, 60], ⟨47, true, (159833/1000000)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (159833/1000000)⟩, ⟨467, true, (441/2500)⟩, ⟨45, true, (58887/250000)⟩, ⟨269, true, (35569/250000)⟩, ⟨369, true, (4941/25000)⟩, ⟨589, true, (129337/1000000)⟩, ⟨359, true, (1403/8000)⟩, ⟨479, true, (86621/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [48, 89, 96, 94, 97, 91, 67], ⟨456, true, (49499/250000)⟩⟩, ⟨.polynomial 29, [18, 38, 17, 40, 35, 88, 76], ⟨678, true, (116049/1000000)⟩⟩, ⟨.polynomial 30, [12, 101, 97], ⟨29, true, (180303/500000)⟩⟩, ⟨.polynomial 67, [15, 16, 92], ⟨13, true, (221119/500000)⟩⟩, ⟨.polynomial 31, [16, 43, 91], ⟨37, true, (92753/250000)⟩⟩, ⟨.polynomial 33, [5, 104, 12], ⟨49, true, (17043/40000)⟩⟩, ⟨.polynomial 36, [46, 9, 10], ⟨239, true, (118947/250000)⟩⟩, ⟨.polynomial 37, [104, 103, 6], ⟨245, true, (95999/250000)⟩⟩]
def state39 : List Endpoint := [⟨245, true, (95999/250000)⟩, ⟨239, true, (118947/250000)⟩, ⟨49, true, (17043/40000)⟩, ⟨37, true, (92753/250000)⟩, ⟨13, true, (221119/500000)⟩, ⟨29, true, (180303/500000)⟩, ⟨678, true, (116049/1000000)⟩, ⟨456, true, (49499/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨245, true, (95999/250000)⟩, ⟨239, true, (118947/250000)⟩, ⟨49, true, (17043/40000)⟩, ⟨37, true, (92753/250000)⟩, ⟨13, true, (221119/500000)⟩, ⟨29, true, (180303/500000)⟩, ⟨678, true, (116049/1000000)⟩, ⟨456, true, (49499/250000)⟩, ⟨47, true, (159833/1000000)⟩, ⟨467, true, (441/2500)⟩, ⟨45, true, (58887/250000)⟩, ⟨269, true, (35569/250000)⟩, ⟨369, true, (4941/25000)⟩, ⟨589, true, (129337/1000000)⟩, ⟨359, true, (1403/8000)⟩, ⟨489, true, (129593/1000000)⟩, ⟨27, true, (87303/500000)⟩, ⟨126, true, (160703/1000000)⟩, ⟨36, true, (131907/1000000)⟩, ⟨145, true, (131049/1000000)⟩, ⟨138, true, (76741/500000)⟩, ⟨389, true, (56481/500000)⟩, ⟨38, true, (25547/250000)⟩, ⟨28, true, (62739/500000)⟩, ⟨237, true, (13243/40000)⟩, ⟨235, true, (429003/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (350391/1000000)⟩, ⟨39, true, (357221/500000)⟩, ⟨679, true, (3581/31250)⟩, ⟨69, true, (92109/250000)⟩, ⟨67, true, (29221/200000)⟩, ⟨478, true, (1879/10000)⟩, ⟨469, true, (122029/500000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 32, 33, 35, 37, 43, 45, 46, 47, 49, 50, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [72, 11, 33], ⟨249, true, (239667/500000)⟩⟩, ⟨.polynomial 41, [60, 10, 57], ⟨146, true, (453/1250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [56, 72, 76, 18, 25, 46], ⟨78, false, (513673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [57, 73, 77, 19, 83, 28, 17], ⟨357, true, (312221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [58, 74, 78, 20, 32, 5], ⟨379, true, (22989/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [59, 75, 79, 21, 15, 5, 65], ⟨457, true, (88369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [60, 76, 80, 22, 8, 5], ⟨479, true, (174877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,9, false⟩, [41, 69, 38, 25, 12, 48, 77], ⟨269, false, (4954/15625)⟩⟩]
def state40 : List Endpoint := [⟨269, false, (4954/15625)⟩, ⟨479, true, (174877/1000000)⟩, ⟨457, true, (88369/500000)⟩, ⟨379, true, (22989/100000)⟩, ⟨357, true, (312221/1000000)⟩, ⟨78, false, (513673/1000000)⟩, ⟨146, true, (453/1250)⟩, ⟨249, true, (239667/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [42, 70, 39, 26, 88, 4], ⟨356, true, (101101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 71, 40, 27, 36, 77, 41], ⟨468, true, (166863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [44, 72, 41, 28, 12, 77, 3], ⟨469, true, (248119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, false⟩, [61, 23, 41, 29, 92, 16], ⟨26, true, (98179/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 71, 89, 20, 38, 72, 69], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 71, 90, 91, 1, 84, 30], ⟨267, true, (103269/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [59, 43, 88, 45, 41, 4, 29], ⟨478, true, (38057/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 21, 90, 46, 96, 39, 88], ⟨236, true, (136103/1000000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (136103/1000000)⟩, ⟨478, true, (38057/200000)⟩, ⟨267, true, (103269/1000000)⟩, ⟨579, true, (14901/125000)⟩, ⟨26, true, (98179/1000000)⟩, ⟨469, true, (248119/1000000)⟩, ⟨468, true, (166863/1000000)⟩, ⟨356, true, (101101/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 7, 87, 0, 32, 19, 94], ⟨67, true, (597/4000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [60, 8, 88, 1, 22, 45, 43], ⟨69, true, (5791/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [61, 9, 89, 2, 88, 13, 5], ⟨679, true, (28661/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [59, 26, 90, 91, 58, 38], ⟨146, false, (622559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 18, 37, 92, 93, 88, 40], ⟨368, true, (99417/1000000)⟩⟩, ⟨.polynomial 43, [83, 2], ⟨39, true, (357247/500000)⟩⟩, ⟨.polynomial 44, [28, 3], ⟨89, true, (737543/1000000)⟩⟩, ⟨.polynomial 45, [9, 79], ⟨124, true, (703119/1000000)⟩⟩]
def state42 : List Endpoint := [⟨124, true, (703119/1000000)⟩, ⟨89, true, (737543/1000000)⟩, ⟨39, true, (357247/500000)⟩, ⟨368, true, (99417/1000000)⟩, ⟨146, false, (622559/1000000)⟩, ⟨679, true, (28661/250000)⟩, ⟨69, true, (5791/15625)⟩, ⟨67, true, (597/4000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [42, 7, 86], ⟨37, true, (374157/1000000)⟩⟩, ⟨.polynomial 47, [75, 43, 7], ⟨369, false, (330957/1000000)⟩⟩, ⟨.polynomial 1, [76, 1, 100], ⟨379, false, (366331/1000000)⟩⟩, ⟨.polynomial 48, [106, 102, 17], ⟨48, true, (352863/1000000)⟩⟩, ⟨.polynomial 49, [36, 102, 21], ⟨49, true, (42771/100000)⟩⟩, ⟨.polynomial 50, [107, 103, 16], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 63, [74, 105, 12], ⟨689, false, (412871/1000000)⟩⟩, ⟨.polynomial 68, [15, 102, 22], ⟨235, true, (86261/200000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (86261/200000)⟩, ⟨689, false, (412871/1000000)⟩, ⟨59, true, (38151/125000)⟩, ⟨49, true, (42771/100000)⟩, ⟨48, true, (352863/1000000)⟩, ⟨379, false, (366331/1000000)⟩, ⟨369, false, (330957/1000000)⟩, ⟨37, true, (374157/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨235, true, (86261/200000)⟩, ⟨689, false, (412871/1000000)⟩, ⟨59, true, (38151/125000)⟩, ⟨49, true, (42771/100000)⟩, ⟨48, true, (352863/1000000)⟩, ⟨379, false, (366331/1000000)⟩, ⟨369, false, (330957/1000000)⟩, ⟨37, true, (374157/1000000)⟩, ⟨124, true, (703119/1000000)⟩, ⟨89, true, (737543/1000000)⟩, ⟨39, true, (357247/500000)⟩, ⟨368, true, (99417/1000000)⟩, ⟨146, false, (622559/1000000)⟩, ⟨679, true, (28661/250000)⟩, ⟨69, true, (5791/15625)⟩, ⟨236, true, (136103/1000000)⟩, ⟨478, true, (38057/200000)⟩, ⟨267, true, (103269/1000000)⟩, ⟨469, true, (248119/1000000)⟩, ⟨269, false, (4954/15625)⟩, ⟨457, true, (88369/500000)⟩, ⟨379, true, (22989/100000)⟩, ⟨146, true, (453/1250)⟩, ⟨245, true, (95999/250000)⟩, ⟨13, true, (221119/500000)⟩, ⟨29, true, (180303/500000)⟩, ⟨269, true, (35569/250000)⟩, ⟨369, true, (4941/25000)⟩, ⟨589, true, (129337/1000000)⟩, ⟨126, true, (160703/1000000)⟩, ⟨36, true, (131907/1000000)⟩, ⟨389, true, (56481/500000)⟩, ⟨38, true, (25547/250000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 24, 26, 27, 30, 32, 36, 37, 43, 44, 45, 49, 50, 53, 54, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 51, [15, 17, 60], ⟨237, true, (83093/250000)⟩⟩, ⟨.polynomial 3, [71, 27, 19], ⟨249, true, (96679/200000)⟩⟩, ⟨.polynomial 55, [63, 23, 55], ⟨139, true, (41589/100000)⟩⟩, ⟨.polynomial 64, [57, 56, 16], ⟨169, true, (75161/250000)⟩⟩, ⟨.polynomial 72, [83, 18, 29, 34, 52], ⟨26, true, (98423/1000000)⟩⟩, ⟨.polynomial 4, [84, 14, 30, 37, 53], ⟨28, true, (25301/200000)⟩⟩, ⟨.polynomial 69, [85, 37, 16, 77, 45], ⟨38, true, (102197/1000000)⟩⟩, ⟨.polynomial 7, [0, 72, 17, 73, 58], ⟨389, true, (112971/1000000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (112971/1000000)⟩, ⟨38, true, (102197/1000000)⟩, ⟨28, true, (25301/200000)⟩, ⟨26, true, (98423/1000000)⟩, ⟨169, true, (75161/250000)⟩, ⟨139, true, (41589/100000)⟩, ⟨249, true, (96679/200000)⟩, ⟨237, true, (83093/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [70, 0, 5, 19, 14], ⟨138, true, (6267/40000)⟩⟩, ⟨.polynomial 11, [17, 63, 38, 66, 21], ⟨127, true, (1613/12500)⟩⟩, ⟨.polynomial 12, [40, 6, 24, 72, 16], ⟨16, true, (223971/1000000)⟩⟩, ⟨.polynomial 73, [41, 24, 25, 71, 17], ⟨67, true, (149839/1000000)⟩⟩, ⟨.polynomial 65, [85, 39, 26, 23, 13], ⟨36, true, (66881/500000)⟩⟩, ⟨.polynomial 70, [28, 9, 39, 75, 19], ⟨126, true, (163617/1000000)⟩⟩, ⟨.polynomial 13, [21, 82, 86, 13, 19], ⟨27, true, (35873/200000)⟩⟩, ⟨.polynomial 14, [19, 43, 24, 74, 59], ⟨489, true, (5213/40000)⟩⟩]
def state45 : List Endpoint := [⟨489, true, (5213/40000)⟩, ⟨27, true, (35873/200000)⟩, ⟨126, true, (163617/1000000)⟩, ⟨36, true, (66881/500000)⟩, ⟨67, true, (149839/1000000)⟩, ⟨16, true, (223971/1000000)⟩, ⟨127, true, (1613/12500)⟩, ⟨138, true, (6267/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 15, [19, 84, 88, 14, 68], ⟨479, true, (175977/1000000)⟩⟩, ⟨.polynomial 16, [27, 75, 19, 82, 63], ⟨359, true, (87691/500000)⟩⟩, ⟨.polynomial 17, [20, 2, 27, 76, 64], ⟨589, true, (64851/500000)⟩⟩, ⟨.polynomial 20, [1, 14, 21, 34, 29, 88, 69], ⟨269, true, (71449/500000)⟩⟩, ⟨.polynomial 66, [78, 15, 22, 90, 23, 89, 39], ⟨45, true, (243851/1000000)⟩⟩, ⟨.polynomial 23, [43, 89, 75, 19, 78, 1, 58], ⟨467, true, (88839/500000)⟩⟩, ⟨.polynomial 71, [1, 83, 42, 46, 98, 89, 58], ⟨47, true, (2574/15625)⟩⟩, ⟨.polynomial 26, [46, 85, 92, 90, 93, 87, 63], ⟨456, true, (99/500)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (99/500)⟩, ⟨47, true, (2574/15625)⟩, ⟨467, true, (88839/500000)⟩, ⟨45, true, (243851/1000000)⟩, ⟨269, true, (71449/500000)⟩, ⟨589, true, (64851/500000)⟩, ⟨359, true, (87691/500000)⟩, ⟨479, true, (175977/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 74, [92, 11, 96, 39, 49, 84, 58], ⟨369, true, (24803/125000)⟩⟩, ⟨.polynomial 29, [18, 38, 17, 13, 34, 85, 73], ⟨678, true, (5833/50000)⟩⟩, ⟨.polynomial 30, [11, 98, 94], ⟨29, true, (73073/200000)⟩⟩, ⟨.polynomial 67, [14, 16, 89], ⟨13, true, (450733/1000000)⟩⟩, ⟨.polynomial 31, [15, 16, 88], ⟨37, true, (376601/1000000)⟩⟩, ⟨.polynomial 33, [6, 101, 12], ⟨49, true, (433713/1000000)⟩⟩, ⟨.polynomial 36, [45, 10, 5], ⟨239, true, (19097/40000)⟩⟩, ⟨.polynomial 37, [101, 100, 7], ⟨245, true, (48/125)⟩⟩]
def state47 : List Endpoint := [⟨245, true, (48/125)⟩, ⟨239, true, (19097/40000)⟩, ⟨49, true, (433713/1000000)⟩, ⟨37, true, (376601/1000000)⟩, ⟨13, true, (450733/1000000)⟩, ⟨29, true, (73073/200000)⟩, ⟨678, true, (5833/50000)⟩, ⟨369, true, (24803/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 75, [70, 102, 18], ⟨146, false, (309939/500000)⟩⟩, ⟨.polynomial 76, [103, 50, 11], ⟨247, true, (373947/1000000)⟩⟩, ⟨.polynomial 38, [104, 14, 52], ⟨249, true, (484017/1000000)⟩⟩, ⟨.polynomial 41, [92, 13, 89], ⟨146, true, (181839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [88, 104, 108, 21, 30, 78], ⟨78, false, (20539/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [89, 105, 109, 22, 115, 37, 19], ⟨357, true, (31267/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [90, 106, 110, 23, 48, 7], ⟨379, true, (28777/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [91, 107, 111, 24, 18, 7, 97], ⟨457, true, (89171/500000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (89171/500000)⟩, ⟨379, true, (28777/125000)⟩, ⟨357, true, (31267/100000)⟩, ⟨78, false, (20539/40000)⟩, ⟨146, true, (181839/500000)⟩, ⟨249, true, (484017/1000000)⟩, ⟨247, true, (373947/1000000)⟩, ⟨146, false, (309939/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨457, true, (89171/500000)⟩, ⟨379, true, (28777/125000)⟩, ⟨357, true, (31267/100000)⟩, ⟨78, false, (20539/40000)⟩, ⟨146, true, (181839/500000)⟩, ⟨249, true, (484017/1000000)⟩, ⟨247, true, (373947/1000000)⟩, ⟨146, false, (309939/500000)⟩, ⟨245, true, (48/125)⟩, ⟨49, true, (433713/1000000)⟩, ⟨37, true, (376601/1000000)⟩, ⟨13, true, (450733/1000000)⟩, ⟨29, true, (73073/200000)⟩, ⟨678, true, (5833/50000)⟩, ⟨369, true, (24803/125000)⟩, ⟨47, true, (2574/15625)⟩, ⟨269, true, (71449/500000)⟩, ⟨589, true, (64851/500000)⟩, ⟨489, true, (5213/40000)⟩, ⟨27, true, (35873/200000)⟩, ⟨126, true, (163617/1000000)⟩, ⟨36, true, (66881/500000)⟩, ⟨67, true, (149839/1000000)⟩, ⟨127, true, (1613/12500)⟩, ⟨138, true, (6267/40000)⟩, ⟨389, true, (112971/1000000)⟩, ⟨38, true, (102197/1000000)⟩, ⟨237, true, (83093/250000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (352863/1000000)⟩, ⟨39, true, (357247/500000)⟩, ⟨679, true, (28661/250000)⟩, ⟨69, true, (5791/15625)⟩, ⟨478, true, (38057/200000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 39, 42, 44, 50, 53, 54, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [53, 69, 73, 19, 9, 5], ⟨479, true, (177257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,9, false⟩, [35, 62, 23, 22, 13, 41, 70], ⟨269, false, (312979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [36, 63, 24, 23, 81, 4], ⟨356, true, (203497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 64, 25, 24, 32, 70, 36], ⟨468, true, (168331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [38, 65, 26, 25, 13, 70, 3], ⟨469, true, (251429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, false⟩, [54, 19, 37, 26, 85, 17], ⟨26, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 64, 82, 21, 34, 65, 62], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 64, 83, 84, 1, 77, 27], ⟨267, true, (20787/200000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (20787/200000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨26, true, (99989/1000000)⟩, ⟨469, true, (251429/1000000)⟩, ⟨468, true, (168331/1000000)⟩, ⟨356, true, (203497/1000000)⟩, ⟨269, false, (312979/1000000)⟩, ⟨479, true, (177257/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [52, 39, 81, 30, 37, 4, 26], ⟨478, true, (191607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 22, 83, 31, 89, 36, 81], ⟨236, true, (68177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 7, 80, 0, 29, 20, 87], ⟨67, true, (151367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [53, 8, 81, 1, 23, 41, 39], ⟨69, true, (74403/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [54, 9, 82, 2, 81, 13, 5], ⟨679, true, (114693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 17, 33, 84, 85, 80, 37], ⟨368, true, (24939/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 72, 37, 20, 86, 81, 38], ⟨378, true, (60083/500000)⟩⟩, ⟨.polynomial 43, [76, 2], ⟨39, true, (714543/1000000)⟩⟩]
def state50 : List Endpoint := [⟨39, true, (714543/1000000)⟩, ⟨378, true, (60083/500000)⟩, ⟨368, true, (24939/250000)⟩, ⟨679, true, (114693/1000000)⟩, ⟨69, true, (74403/200000)⟩, ⟨67, true, (151367/1000000)⟩, ⟨236, true, (68177/500000)⟩, ⟨478, true, (191607/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 44, [29, 3], ⟨89, true, (738203/1000000)⟩⟩, ⟨.polynomial 45, [9, 72], ⟨124, true, (140757/200000)⟩⟩, ⟨.polynomial 46, [39, 7, 79], ⟨37, true, (378129/1000000)⟩⟩, ⟨.polynomial 47, [68, 40, 7], ⟨369, false, (327711/1000000)⟩⟩, ⟨.polynomial 1, [69, 1, 93], ⟨379, false, (362359/1000000)⟩⟩, ⟨.polynomial 48, [99, 95, 17], ⟨48, true, (354331/1000000)⟩⟩, ⟨.polynomial 49, [37, 95, 21], ⟨49, true, (434993/1000000)⟩⟩, ⟨.polynomial 50, [100, 96, 16], ⟨59, true, (305209/1000000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (305209/1000000)⟩, ⟨49, true, (434993/1000000)⟩, ⟨48, true, (354331/1000000)⟩, ⟨379, false, (362359/1000000)⟩, ⟨369, false, (327711/1000000)⟩, ⟨37, true, (378129/1000000)⟩, ⟨124, true, (140757/200000)⟩, ⟨89, true, (738203/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [67, 98, 12], ⟨689, false, (10287/25000)⟩⟩, ⟨.polynomial 68, [15, 95, 22], ⟨235, true, (432851/1000000)⟩⟩, ⟨.polynomial 51, [16, 18, 87], ⟨237, true, (333289/1000000)⟩⟩, ⟨.polynomial 52, [17, 43, 41], ⟨239, true, (119419/250000)⟩⟩, ⟨.polynomial 3, [99, 44, 23], ⟨249, true, (487327/1000000)⟩⟩, ⟨.polynomial 55, [91, 30, 83], ⟨139, true, (52027/125000)⟩⟩, ⟨.polynomial 64, [85, 84, 17], ⟨169, true, (300693/1000000)⟩⟩, ⟨.polynomial 72, [111, 19, 43, 52, 80], ⟨26, true, (6259/62500)⟩⟩]
def state52 : List Endpoint := [⟨26, true, (6259/62500)⟩, ⟨169, true, (300693/1000000)⟩, ⟨139, true, (52027/125000)⟩, ⟨249, true, (487327/1000000)⟩, ⟨239, true, (119419/250000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨235, true, (432851/1000000)⟩, ⟨689, false, (10287/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [112, 15, 44, 58, 81], ⟨28, true, (63583/500000)⟩⟩, ⟨.polynomial 69, [113, 58, 17, 105, 73], ⟨38, true, (25551/250000)⟩⟩, ⟨.polynomial 7, [0, 100, 18, 101, 86], ⟨389, true, (112979/1000000)⟩⟩, ⟨.polynomial 57, [98, 0, 5, 21, 15], ⟨138, true, (158759/1000000)⟩⟩, ⟨.polynomial 11, [18, 91, 56, 94, 43], ⟨127, true, (26027/200000)⟩⟩, ⟨.polynomial 12, [58, 6, 25, 100, 17], ⟨16, true, (114153/500000)⟩⟩, ⟨.polynomial 73, [59, 25, 26, 99, 18], ⟨67, true, (152387/1000000)⟩⟩, ⟨.polynomial 65, [113, 53, 27, 25, 14], ⟨36, true, (67517/500000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (67517/500000)⟩, ⟨67, true, (152387/1000000)⟩, ⟨16, true, (114153/500000)⟩, ⟨127, true, (26027/200000)⟩, ⟨138, true, (158759/1000000)⟩, ⟨389, true, (112979/1000000)⟩, ⟨38, true, (25551/250000)⟩, ⟨28, true, (63583/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨36, true, (67517/500000)⟩, ⟨67, true, (152387/1000000)⟩, ⟨16, true, (114153/500000)⟩, ⟨127, true, (26027/200000)⟩, ⟨138, true, (158759/1000000)⟩, ⟨389, true, (112979/1000000)⟩, ⟨38, true, (25551/250000)⟩, ⟨28, true, (63583/500000)⟩, ⟨26, true, (6259/62500)⟩, ⟨169, true, (300693/1000000)⟩, ⟨249, true, (487327/1000000)⟩, ⟨239, true, (119419/250000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨235, true, (432851/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨49, true, (434993/1000000)⟩, ⟨48, true, (354331/1000000)⟩, ⟨379, false, (362359/1000000)⟩, ⟨369, false, (327711/1000000)⟩, ⟨37, true, (378129/1000000)⟩, ⟨89, true, (738203/1000000)⟩, ⟨39, true, (714543/1000000)⟩, ⟨378, true, (60083/500000)⟩, ⟨679, true, (114693/1000000)⟩, ⟨69, true, (74403/200000)⟩, ⟨236, true, (68177/500000)⟩, ⟨478, true, (191607/1000000)⟩, ⟨267, true, (20787/200000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨469, true, (251429/1000000)⟩, ⟨269, false, (312979/1000000)⟩, ⟨457, true, (89171/500000)⟩, ⟨146, true, (181839/500000)⟩, ⟨245, true, (48/125)⟩, ⟨13, true, (450733/1000000)⟩, ⟨29, true, (73073/200000)⟩, ⟨269, true, (71449/500000)⟩, ⟨589, true, (64851/500000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 31, 32, 33, 35, 38, 40, 44, 48, 51, 52, 56, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 70, [25, 9, 36, 66, 18], ⟨126, true, (5177/31250)⟩⟩, ⟨.polynomial 13, [20, 73, 77, 13, 18], ⟨27, true, (91293/500000)⟩⟩, ⟨.polynomial 14, [18, 39, 22, 65, 51], ⟨489, true, (130759/1000000)⟩⟩, ⟨.polynomial 59, [24, 75, 79, 14, 59], ⟨379, true, (115137/500000)⟩⟩, ⟨.polynomial 15, [19, 76, 80, 14, 60], ⟨479, true, (5567/31250)⟩⟩, ⟨.polynomial 16, [26, 67, 19, 74, 56], ⟨359, true, (43847/250000)⟩⟩, ⟨.polynomial 17, [20, 3, 26, 68, 57], ⟨589, true, (64967/500000)⟩⟩, ⟨.polynomial 20, [1, 15, 21, 32, 28, 80, 61], ⟨269, true, (28667/200000)⟩⟩]
def state54 : List Endpoint := [⟨269, true, (28667/200000)⟩, ⟨589, true, (64967/500000)⟩, ⟨359, true, (43847/250000)⟩, ⟨479, true, (5567/31250)⟩, ⟨379, true, (115137/500000)⟩, ⟨489, true, (130759/1000000)⟩, ⟨27, true, (91293/500000)⟩, ⟨126, true, (5177/31250)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [70, 16, 22, 82, 23, 81, 38], ⟨45, true, (31213/125000)⟩⟩, ⟨.polynomial 23, [41, 81, 67, 19, 70, 1, 51], ⟨467, true, (178693/1000000)⟩⟩, ⟨.polynomial 71, [1, 75, 41, 44, 89, 81, 51], ⟨47, true, (83947/500000)⟩⟩, ⟨.polynomial 26, [44, 77, 84, 82, 85, 79, 56], ⟨456, true, (198001/1000000)⟩⟩, ⟨.polynomial 74, [84, 12, 88, 37, 47, 76, 51], ⟨369, true, (200401/1000000)⟩⟩, ⟨.polynomial 77, [90, 9, 33, 77, 37, 35, 51], ⟨689, true, (34133/125000)⟩⟩, ⟨.polynomial 29, [20, 37, 19, 15, 34, 78, 66], ⟨678, true, (3659/31250)⟩⟩, ⟨.polynomial 30, [13, 91, 87], ⟨29, true, (184293/500000)⟩⟩]
def state55 : List Endpoint := [⟨29, true, (184293/500000)⟩, ⟨678, true, (3659/31250)⟩, ⟨689, true, (34133/125000)⟩, ⟨369, true, (200401/1000000)⟩, ⟨456, true, (198001/1000000)⟩, ⟨47, true, (83947/500000)⟩, ⟨467, true, (178693/1000000)⟩, ⟨45, true, (31213/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 67, [16, 18, 82], ⟨13, true, (22817/50000)⟩⟩, ⟨.polynomial 31, [17, 18, 81], ⟨37, true, (380421/1000000)⟩⟩, ⟨.polynomial 33, [7, 94, 13], ⟨49, true, (219519/500000)⟩⟩, ⟨.polynomial 36, [44, 11, 6], ⟨239, true, (48009/100000)⟩⟩, ⟨.polynomial 37, [94, 93, 8], ⟨245, true, (384001/1000000)⟩⟩, ⟨.polynomial 75, [64, 95, 20], ⟨146, false, (617831/1000000)⟩⟩, ⟨.polynomial 76, [96, 49, 12], ⟨247, true, (93907/250000)⟩⟩, ⟨.polynomial 38, [97, 15, 52], ⟨249, true, (121941/250000)⟩⟩]
def state56 : List Endpoint := [⟨249, true, (121941/250000)⟩, ⟨247, true, (93907/250000)⟩, ⟨146, false, (617831/1000000)⟩, ⟨245, true, (384001/1000000)⟩, ⟨239, true, (48009/100000)⟩, ⟨49, true, (219519/500000)⟩, ⟨37, true, (380421/1000000)⟩, ⟨13, true, (22817/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [85, 14, 82], ⟨146, true, (364693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [81, 97, 101, 23, 32, 72], ⟨78, false, (513347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [82, 98, 102, 24, 107, 39, 20], ⟨357, true, (78243/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [83, 99, 103, 25, 48, 7], ⟨379, true, (11537/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [84, 100, 104, 26, 19, 7, 90], ⟨457, true, (179473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [85, 101, 105, 27, 10, 5], ⟨479, true, (179009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,9, false⟩, [68, 94, 31, 30, 14, 74, 102], ⟨269, false, (19387/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [69, 95, 32, 31, 112, 4], ⟨356, true, (102193/500000)⟩⟩]
def state57 : List Endpoint := [⟨356, true, (102193/500000)⟩, ⟨269, false, (19387/62500)⟩, ⟨479, true, (179009/1000000)⟩, ⟨457, true, (179473/1000000)⟩, ⟨379, true, (11537/50000)⟩, ⟨357, true, (78243/250000)⟩, ⟨78, false, (513347/1000000)⟩, ⟨146, true, (364693/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨356, true, (102193/500000)⟩, ⟨269, false, (19387/62500)⟩, ⟨479, true, (179009/1000000)⟩, ⟨457, true, (179473/1000000)⟩, ⟨379, true, (11537/50000)⟩, ⟨78, false, (513347/1000000)⟩, ⟨146, true, (364693/1000000)⟩, ⟨247, true, (93907/250000)⟩, ⟨146, false, (617831/1000000)⟩, ⟨49, true, (219519/500000)⟩, ⟨37, true, (380421/1000000)⟩, ⟨13, true, (22817/50000)⟩, ⟨29, true, (184293/500000)⟩, ⟨678, true, (3659/31250)⟩, ⟨689, true, (34133/125000)⟩, ⟨369, true, (200401/1000000)⟩, ⟨47, true, (83947/500000)⟩, ⟨269, true, (28667/200000)⟩, ⟨589, true, (64967/500000)⟩, ⟨489, true, (130759/1000000)⟩, ⟨27, true, (91293/500000)⟩, ⟨126, true, (5177/31250)⟩, ⟨36, true, (67517/500000)⟩, ⟨67, true, (152387/1000000)⟩, ⟨127, true, (26027/200000)⟩, ⟨138, true, (158759/1000000)⟩, ⟨389, true, (112979/1000000)⟩, ⟨38, true, (25551/250000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨48, true, (354331/1000000)⟩, ⟨39, true, (714543/1000000)⟩, ⟨679, true, (114693/1000000)⟩, ⟨69, true, (74403/200000)⟩, ⟨478, true, (191607/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 29, 30, 31, 32, 33, 35, 36, 37, 38, 44, 46, 48, 53, 55, 56, 58, 60, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 61, 23, 22, 30, 66, 34], ⟨468, true, (8461/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [37, 62, 24, 23, 10, 66, 3], ⟨469, true, (253753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, false⟩, [51, 17, 35, 24, 80, 14], ⟨26, true, (12653/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, true⟩, [52, 7, 75, 13, 14, 77], ⟨17, true, (18673/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 61, 0, 79, 1, 73, 25], ⟨267, true, (52199/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [50, 37, 77, 28, 35, 4, 24], ⟨478, true, (192403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 19, 79, 29, 84, 34, 77], ⟨236, true, (136531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 7, 76, 0, 27, 17, 82], ⟨67, true, (30563/200000)⟩⟩]
def state58 : List Endpoint := [⟨67, true, (30563/200000)⟩, ⟨236, true, (136531/1000000)⟩, ⟨478, true, (192403/1000000)⟩, ⟨267, true, (52199/500000)⟩, ⟨17, true, (18673/200000)⟩, ⟨26, true, (12653/125000)⟩, ⟨469, true, (253753/1000000)⟩, ⟨468, true, (8461/50000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [51, 8, 77, 1, 20, 39, 37], ⟨69, true, (372967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [52, 9, 78, 2, 77, 13, 44], ⟨679, true, (28691/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 16, 31, 80, 81, 76, 35], ⟨368, true, (99977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 69, 35, 18, 82, 77, 36], ⟨378, true, (121181/1000000)⟩⟩, ⟨.polynomial 43, [73, 2], ⟨39, true, (357307/500000)⟩⟩, ⟨.polynomial 45, [8, 68], ⟨124, true, (88031/125000)⟩⟩, ⟨.polynomial 46, [36, 6, 75], ⟨37, true, (380849/1000000)⟩⟩, ⟨.polynomial 47, [64, 37, 6], ⟨369, false, (325487/1000000)⟩⟩]
def state59 : List Endpoint := [⟨369, false, (325487/1000000)⟩, ⟨37, true, (380849/1000000)⟩, ⟨124, true, (88031/125000)⟩, ⟨39, true, (357307/500000)⟩, ⟨378, true, (121181/1000000)⟩, ⟨368, true, (99977/1000000)⟩, ⟨679, true, (28691/250000)⟩, ⟨69, true, (372967/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 1, [65, 1, 88], ⟨379, false, (359639/1000000)⟩⟩, ⟨.polynomial 48, [93, 90, 16], ⟨48, true, (17761/50000)⟩⟩, ⟨.polynomial 49, [34, 90, 20], ⟨49, true, (439903/1000000)⟩⟩, ⟨.polynomial 63, [92, 10, 33], ⟨89, true, (739031/1000000)⟩⟩, ⟨.polynomial 63, [64, 93, 11], ⟨689, false, (12829/31250)⟩⟩, ⟨.polynomial 68, [14, 90, 21], ⟨235, true, (433917/1000000)⟩⟩, ⟨.polynomial 51, [15, 17, 83], ⟨237, true, (333929/1000000)⟩⟩, ⟨.polynomial 52, [16, 40, 38], ⟨239, true, (480267/1000000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (480267/1000000)⟩, ⟨237, true, (333929/1000000)⟩, ⟨235, true, (433917/1000000)⟩, ⟨689, false, (12829/31250)⟩, ⟨89, true, (739031/1000000)⟩, ⟨49, true, (439903/1000000)⟩, ⟨48, true, (17761/50000)⟩, ⟨379, false, (359639/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 3, [94, 41, 22], ⟨249, true, (61261/125000)⟩⟩, ⟨.polynomial 55, [87, 29, 79], ⟨139, true, (20837/50000)⟩⟩, ⟨.polynomial 64, [81, 80, 16], ⟨169, true, (75191/250000)⟩⟩, ⟨.polynomial 72, [105, 18, 39, 49, 76], ⟨26, true, (10133/100000)⟩⟩, ⟨.polynomial 4, [106, 8, 40, 55, 77], ⟨28, true, (127657/1000000)⟩⟩, ⟨.polynomial 69, [107, 55, 16, 100, 71], ⟨38, true, (51107/500000)⟩⟩, ⟨.polynomial 7, [0, 95, 17, 96, 82], ⟨389, true, (11299/100000)⟩⟩, ⟨.polynomial 57, [94, 0, 5, 20, 15], ⟨138, true, (16029/100000)⟩⟩]
def state61 : List Endpoint := [⟨138, true, (16029/100000)⟩, ⟨389, true, (11299/100000)⟩, ⟨38, true, (51107/500000)⟩, ⟨28, true, (127657/1000000)⟩, ⟨26, true, (10133/100000)⟩, ⟨169, true, (75191/250000)⟩, ⟨139, true, (20837/50000)⟩, ⟨249, true, (61261/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 11, [18, 87, 53, 90, 40], ⟨127, true, (2046/15625)⟩⟩, ⟨.polynomial 12, [55, 6, 24, 96, 17], ⟨16, true, (231343/1000000)⟩⟩, ⟨.polynomial 73, [56, 24, 25, 95, 18], ⟨67, true, (77089/500000)⟩⟩, ⟨.polynomial 65, [108, 50, 26, 24, 14], ⟨36, true, (34057/250000)⟩⟩, ⟨.polynomial 70, [29, 9, 53, 99, 20], ⟨126, true, (33423/200000)⟩⟩, ⟨.polynomial 13, [22, 105, 109, 14, 20], ⟨27, true, (46209/250000)⟩⟩, ⟨.polynomial 14, [20, 56, 18, 98, 84], ⟨489, true, (131073/1000000)⟩⟩, ⟨.polynomial 59, [26, 107, 111, 15, 92], ⟨379, true, (57697/250000)⟩⟩]
def state62 : List Endpoint := [⟨379, true, (57697/250000)⟩, ⟨489, true, (131073/1000000)⟩, ⟨27, true, (46209/250000)⟩, ⟨126, true, (33423/200000)⟩, ⟨36, true, (34057/250000)⟩, ⟨67, true, (77089/500000)⟩, ⟨16, true, (231343/1000000)⟩, ⟨127, true, (2046/15625)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨379, true, (57697/250000)⟩, ⟨489, true, (131073/1000000)⟩, ⟨27, true, (46209/250000)⟩, ⟨126, true, (33423/200000)⟩, ⟨36, true, (34057/250000)⟩, ⟨67, true, (77089/500000)⟩, ⟨16, true, (231343/1000000)⟩, ⟨127, true, (2046/15625)⟩, ⟨138, true, (16029/100000)⟩, ⟨389, true, (11299/100000)⟩, ⟨38, true, (51107/500000)⟩, ⟨28, true, (127657/1000000)⟩, ⟨26, true, (10133/100000)⟩, ⟨249, true, (61261/125000)⟩, ⟨237, true, (333929/1000000)⟩, ⟨235, true, (433917/1000000)⟩, ⟨89, true, (739031/1000000)⟩, ⟨49, true, (439903/1000000)⟩, ⟨48, true, (17761/50000)⟩, ⟨39, true, (357307/500000)⟩, ⟨378, true, (121181/1000000)⟩, ⟨679, true, (28691/250000)⟩, ⟨69, true, (372967/1000000)⟩, ⟨236, true, (136531/1000000)⟩, ⟨478, true, (192403/1000000)⟩, ⟨267, true, (52199/500000)⟩, ⟨469, true, (253753/1000000)⟩, ⟨269, false, (19387/62500)⟩, ⟨457, true, (179473/1000000)⟩, ⟨146, true, (364693/1000000)⟩, ⟨13, true, (22817/50000)⟩, ⟨29, true, (184293/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23508609/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 20, 21, 22, 27, 28, 30, 31, 33, 34, 35, 38, 41, 43, 46, 51, 52, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 15, [17, 64, 68, 13, 50], ⟨479, true, (1437/8000)⟩⟩, ⟨.polynomial 16, [20, 57, 33, 62, 46], ⟨359, true, (43849/250000)⟩⟩, ⟨.polynomial 20, [0, 14, 34, 25, 21, 67, 50], ⟨269, true, (143643/1000000)⟩⟩, ⟨.polynomial 66, [59, 15, 35, 69, 20, 68, 30], ⟨45, true, (10151/40000)⟩⟩, ⟨.polynomial 23, [33, 68, 56, 17, 59, 1, 42], ⟨467, true, (179427/1000000)⟩⟩, ⟨.polynomial 71, [1, 63, 33, 35, 76, 68, 42], ⟨47, true, (21257/125000)⟩⟩, ⟨.polynomial 74, [70, 10, 74, 29, 37, 63, 41], ⟨369, true, (100923/500000)⟩⟩, ⟨.polynomial 77, [76, 7, 23, 64, 29, 27, 41], ⟨689, true, (68579/250000)⟩⟩]
def state63 : List Endpoint := [⟨689, true, (68579/250000)⟩, ⟨369, true, (100923/500000)⟩, ⟨47, true, (21257/125000)⟩, ⟨467, true, (179427/1000000)⟩, ⟨45, true, (10151/40000)⟩, ⟨269, true, (143643/1000000)⟩, ⟨359, true, (43849/250000)⟩, ⟨479, true, (1437/8000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 29, [18, 29, 17, 13, 24, 65, 54], ⟨678, true, (23487/200000)⟩⟩, ⟨.polynomial 30, [11, 77, 73], ⟨29, true, (92709/250000)⟩⟩, ⟨.polynomial 67, [14, 16, 69], ⟨13, true, (460571/1000000)⟩⟩, ⟨.polynomial 31, [15, 16, 68], ⟨37, true, (191703/500000)⟩⟩, ⟨.polynomial 78, [0, 58, 80], ⟨379, false, (178541/500000)⟩⟩, ⟨.polynomial 33, [7, 81, 12], ⟨49, true, (442681/1000000)⟩⟩, ⟨.polynomial 36, [37, 11, 7], ⟨239, true, (24101/50000)⟩⟩, ⟨.polynomial 75, [54, 81, 18], ⟨146, false, (30819/50000)⟩⟩]
def state64 : List Endpoint := [⟨146, false, (30819/50000)⟩, ⟨239, true, (24101/50000)⟩, ⟨49, true, (442681/1000000)⟩, ⟨379, false, (178541/500000)⟩, ⟨37, true, (191703/500000)⟩, ⟨13, true, (460571/1000000)⟩, ⟨29, true, (92709/250000)⟩, ⟨678, true, (23487/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 76, [82, 41, 11], ⟨247, true, (15073/40000)⟩⟩, ⟨.polynomial 38, [83, 14, 43], ⟨249, true, (122599/250000)⟩⟩, ⟨.polynomial 41, [73, 13, 70], ⟨146, true, (365427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [69, 83, 87, 21, 30, 61], ⟨78, false, (128313/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [70, 84, 88, 22, 93, 35, 18], ⟨357, true, (313183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [71, 85, 89, 23, 40, 6], ⟨379, true, (231127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [72, 86, 90, 24, 8, 4], ⟨479, true, (180221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [57, 80, 28, 27, 96, 2], ⟨356, true, (205201/1000000)⟩⟩]
def state65 : List Endpoint := [⟨356, true, (205201/1000000)⟩, ⟨479, true, (180221/1000000)⟩, ⟨379, true, (231127/1000000)⟩, ⟨357, true, (313183/1000000)⟩, ⟨78, false, (128313/250000)⟩, ⟨146, true, (365427/1000000)⟩, ⟨249, true, (122599/250000)⟩, ⟨247, true, (15073/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 81, 29, 28, 42, 86, 48], ⟨468, true, (84923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [59, 82, 30, 29, 11, 86, 2], ⟨469, true, (255347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, false⟩, [72, 19, 48, 30, 100, 16], ⟨26, true, (51113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, true⟩, [73, 5, 95, 15, 16, 97], ⟨17, true, (9417/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 82, 0, 99, 1, 93, 31], ⟨267, true, (104743/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [72, 50, 97, 34, 47, 4, 30], ⟨478, true, (192951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 21, 99, 35, 104, 44, 97], ⟨236, true, (27331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [72, 7, 96, 0, 21, 50, 63], ⟨69, true, (186829/500000)⟩⟩]
def state66 : List Endpoint := [⟨69, true, (186829/500000)⟩, ⟨236, true, (27331/200000)⟩, ⟨478, true, (192951/1000000)⟩, ⟨267, true, (104743/1000000)⟩, ⟨17, true, (9417/100000)⟩, ⟨26, true, (51113/500000)⟩, ⟨469, true, (255347/1000000)⟩, ⟨468, true, (84923/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨69, true, (186829/500000)⟩, ⟨236, true, (27331/200000)⟩, ⟨478, true, (192951/1000000)⟩, ⟨267, true, (104743/1000000)⟩, ⟨469, true, (255347/1000000)⟩, ⟨468, true, (84923/500000)⟩, ⟨356, true, (205201/1000000)⟩, ⟨379, true, (231127/1000000)⟩, ⟨146, true, (365427/1000000)⟩, ⟨247, true, (15073/40000)⟩, ⟨146, false, (30819/50000)⟩, ⟨379, false, (178541/500000)⟩, ⟨37, true, (191703/500000)⟩, ⟨29, true, (92709/250000)⟩, ⟨689, true, (68579/250000)⟩, ⟨369, true, (100923/500000)⟩, ⟨269, true, (143643/1000000)⟩, ⟨126, true, (33423/200000)⟩, ⟨36, true, (34057/250000)⟩, ⟨127, true, (2046/15625)⟩, ⟨138, true, (16029/100000)⟩, ⟨389, true, (11299/100000)⟩, ⟨38, true, (51107/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (129891977/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 6, 7, 8, 10, 13, 15, 16, 19, 20, 22, 24, 25, 29, 35, 36, 39, 40, 41, 42, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [31, 6, 53, 1, 52, 7, 24], ⟨679, true, (1794/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [30, 9, 18, 55, 56, 52, 21], ⟨368, true, (100139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [31, 46, 21, 11, 57, 53, 22], ⟨378, true, (121929/1000000)⟩⟩, ⟨.polynomial 43, [49, 2], ⟨39, true, (357333/500000)⟩⟩, ⟨.polynomial 45, [7, 45], ⟨124, true, (704593/1000000)⟩⟩, ⟨.polynomial 47, [40, 23, 5], ⟨369, false, (161801/500000)⟩⟩, ⟨.polynomial 48, [66, 63, 11], ⟨48, true, (177923/500000)⟩⟩, ⟨.polynomial 63, [64, 7, 21], ⟨89, true, (370487/500000)⟩⟩]
def state67 : List Endpoint := [⟨89, true, (370487/500000)⟩, ⟨48, true, (177923/500000)⟩, ⟨369, false, (161801/500000)⟩, ⟨124, true, (704593/1000000)⟩, ⟨39, true, (357333/500000)⟩, ⟨378, true, (121929/1000000)⟩, ⟨368, true, (100139/1000000)⟩, ⟨679, true, (1794/15625)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [40, 65, 8], ⟨689, false, (409837/1000000)⟩⟩, ⟨.polynomial 68, [10, 62, 15], ⟨235, true, (54357/125000)⟩⟩, ⟨.polynomial 51, [11, 13, 56], ⟨237, true, (167199/500000)⟩⟩, ⟨.polynomial 52, [12, 27, 26], ⟨239, true, (15067/31250)⟩⟩, ⟨.polynomial 3, [66, 28, 16], ⟨249, true, (49199/100000)⟩⟩, ⟨.polynomial 55, [60, 20, 53], ⟨139, true, (417127/1000000)⟩⟩, ⟨.polynomial 64, [55, 54, 13], ⟨169, true, (18801/62500)⟩⟩, ⟨.polynomial 72, [77, 15, 28, 33, 50], ⟨26, true, (102303/1000000)⟩⟩]
def state68 : List Endpoint := [⟨26, true, (102303/1000000)⟩, ⟨169, true, (18801/62500)⟩, ⟨139, true, (417127/1000000)⟩, ⟨249, true, (49199/100000)⟩, ⟨239, true, (15067/31250)⟩, ⟨237, true, (167199/500000)⟩, ⟨235, true, (54357/125000)⟩, ⟨689, false, (409837/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 4, [78, 8, 29, 38, 51], ⟨28, true, (64077/500000)⟩⟩, ⟨.polynomial 69, [79, 38, 13, 72, 47], ⟨38, true, (51111/500000)⟩⟩, ⟨.polynomial 7, [0, 68, 14, 69, 56], ⟨389, true, (56499/500000)⟩⟩, ⟨.polynomial 57, [67, 0, 5, 17, 13], ⟨138, true, (80777/500000)⟩⟩, ⟨.polynomial 11, [15, 61, 37, 64, 30], ⟨127, true, (32881/250000)⟩⟩, ⟨.polynomial 12, [39, 6, 21, 69, 15], ⟨16, true, (234021/1000000)⟩⟩, ⟨.polynomial 73, [40, 21, 22, 68, 16], ⟨67, true, (3893/25000)⟩⟩, ⟨.polynomial 65, [80, 38, 23, 21, 14], ⟨36, true, (137101/1000000)⟩⟩]
def state69 : List Endpoint := [⟨36, true, (137101/1000000)⟩, ⟨67, true, (3893/25000)⟩, ⟨16, true, (234021/1000000)⟩, ⟨127, true, (32881/250000)⟩, ⟨138, true, (80777/500000)⟩, ⟨389, true, (56499/500000)⟩, ⟨38, true, (51111/500000)⟩, ⟨28, true, (64077/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 70, [25, 9, 40, 72, 18], ⟨126, true, (84157/500000)⟩⟩, ⟨.polynomial 13, [37, 77, 81, 14, 36], ⟨27, true, (46737/250000)⟩⟩, ⟨.polynomial 59, [22, 78, 82, 14, 65], ⟨379, true, (231161/1000000)⟩⟩, ⟨.polynomial 16, [23, 72, 50, 77, 61], ⟨359, true, (87701/500000)⟩⟩, ⟨.polynomial 20, [0, 12, 51, 29, 24, 81, 65], ⟨269, true, (143887/1000000)⟩⟩, ⟨.polynomial 23, [37, 81, 70, 16, 73, 0, 57], ⟨467, true, (35989/200000)⟩⟩, ⟨.polynomial 74, [82, 6, 86, 31, 43, 76, 56], ⟨369, true, (50717/250000)⟩⟩, ⟨.polynomial 77, [88, 4, 23, 77, 31, 28, 56], ⟨689, true, (8609/31250)⟩⟩]
def state70 : List Endpoint := [⟨689, true, (8609/31250)⟩, ⟨369, true, (50717/250000)⟩, ⟨467, true, (35989/200000)⟩, ⟨269, true, (143887/1000000)⟩, ⟨359, true, (87701/500000)⟩, ⟨379, true, (231161/1000000)⟩, ⟨27, true, (46737/250000)⟩, ⟨126, true, (84157/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 29, [14, 31, 13, 9, 24, 78, 67], ⟨678, true, (11787/100000)⟩⟩, ⟨.polynomial 30, [7, 89, 85], ⟨29, true, (93237/250000)⟩⟩, ⟨.polynomial 67, [10, 12, 82], ⟨13, true, (232061/500000)⟩⟩, ⟨.polynomial 31, [60, 12, 81], ⟨36, false, (244833/1000000)⟩⟩, ⟨.polynomial 31, [12, 13, 82], ⟨37, true, (385821/1000000)⟩⟩, ⟨.polynomial 78, [0, 72, 93], ⟨379, false, (354667/1000000)⟩⟩, ⟨.polynomial 36, [39, 9, 7], ⟨239, true, (48341/100000)⟩⟩, ⟨.polynomial 75, [68, 93, 14], ⟨146, false, (615181/1000000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (615181/1000000)⟩, ⟨239, true, (48341/100000)⟩, ⟨379, false, (354667/1000000)⟩, ⟨37, true, (385821/1000000)⟩, ⟨36, false, (244833/1000000)⟩, ⟨13, true, (232061/500000)⟩, ⟨29, true, (93237/250000)⟩, ⟨678, true, (11787/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨146, false, (615181/1000000)⟩, ⟨239, true, (48341/100000)⟩, ⟨379, false, (354667/1000000)⟩, ⟨37, true, (385821/1000000)⟩, ⟨36, false, (244833/1000000)⟩, ⟨13, true, (232061/500000)⟩, ⟨29, true, (93237/250000)⟩, ⟨678, true, (11787/100000)⟩, ⟨689, true, (8609/31250)⟩, ⟨369, true, (50717/250000)⟩, ⟨467, true, (35989/200000)⟩, ⟨269, true, (143887/1000000)⟩, ⟨359, true, (87701/500000)⟩, ⟨27, true, (46737/250000)⟩, ⟨126, true, (84157/500000)⟩, ⟨36, true, (137101/1000000)⟩, ⟨67, true, (3893/25000)⟩, ⟨127, true, (32881/250000)⟩, ⟨138, true, (80777/500000)⟩, ⟨389, true, (56499/500000)⟩, ⟨38, true, (51111/500000)⟩, ⟨28, true, (64077/500000)⟩, ⟨237, true, (167199/500000)⟩, ⟨235, true, (54357/125000)⟩, ⟨48, true, (177923/500000)⟩, ⟨39, true, (357333/500000)⟩, ⟨69, true, (186829/500000)⟩, ⟨478, true, (192951/1000000)⟩, ⟨267, true, (104743/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 29, 30, 33, 36, 40, 42, 43, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 76, [59, 28, 10], ⟨247, true, (47211/125000)⟩⟩, ⟨.polynomial 41, [50, 11, 47], ⟨146, true, (73189/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [46, 59, 63, 15, 23, 39], ⟨78, false, (128289/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [47, 60, 64, 16, 69, 26, 15], ⟨357, true, (39171/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [48, 61, 65, 17, 29, 5], ⟨379, true, (46281/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [36, 56, 21, 20, 71, 1], ⟨356, true, (205807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 57, 22, 21, 30, 62, 33], ⟨468, true, (42573/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, false⟩, [47, 16, 33, 22, 74, 13], ⟨26, true, (103039/1000000)⟩⟩]
def state72 : List Endpoint := [⟨26, true, (103039/1000000)⟩, ⟨468, true, (42573/250000)⟩, ⟨356, true, (205807/1000000)⟩, ⟨379, true, (46281/200000)⟩, ⟨357, true, (39171/125000)⟩, ⟨78, false, (128289/250000)⟩, ⟨146, true, (73189/200000)⟩, ⟨247, true, (47211/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,1, true⟩, [48, 3, 69, 11, 13, 71], ⟨17, true, (23709/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 57, 0, 73, 1, 67, 23], ⟨267, true, (105027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 17, 72, 26, 77, 32, 70], ⟨236, true, (34187/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [47, 5, 69, 0, 17, 36, 40], ⟨69, true, (187147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [48, 6, 70, 1, 69, 7, 42], ⟨679, true, (114853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 11, 27, 72, 73, 69, 31], ⟨368, true, (100273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 63, 31, 13, 74, 70, 32], ⟨378, true, (6127/50000)⟩⟩, ⟨.polynomial 43, [66, 2], ⟨39, true, (714703/1000000)⟩⟩]
def state73 : List Endpoint := [⟨39, true, (714703/1000000)⟩, ⟨378, true, (6127/50000)⟩, ⟨368, true, (100273/1000000)⟩, ⟨679, true, (114853/1000000)⟩, ⟨69, true, (187147/500000)⟩, ⟨236, true, (34187/250000)⟩, ⟨267, true, (105027/1000000)⟩, ⟨17, true, (23709/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 45, [6, 62], ⟨124, true, (704877/1000000)⟩⟩, ⟨.polynomial 47, [57, 32, 5], ⟨369, false, (322093/1000000)⟩⟩, ⟨.polynomial 48, [83, 80, 11], ⟨48, true, (89073/250000)⟩⟩, ⟨.polynomial 63, [81, 7, 27], ⟨89, true, (371391/500000)⟩⟩, ⟨.polynomial 63, [57, 82, 8], ⟨689, false, (409201/1000000)⟩⟩, ⟨.polynomial 68, [10, 79, 15], ⟨235, true, (87111/200000)⟩⟩, ⟨.polynomial 51, [11, 12, 73], ⟨237, true, (13391/40000)⟩⟩, ⟨.polynomial 52, [12, 34, 32], ⟨239, true, (483503/1000000)⟩⟩]
def state74 : List Endpoint := [⟨239, true, (483503/1000000)⟩, ⟨237, true, (13391/40000)⟩, ⟨235, true, (87111/200000)⟩, ⟨689, false, (409201/1000000)⟩, ⟨89, true, (371391/500000)⟩, ⟨48, true, (89073/250000)⟩, ⟨369, false, (322093/1000000)⟩, ⟨124, true, (704877/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨239, true, (483503/1000000)⟩, ⟨237, true, (13391/40000)⟩, ⟨235, true, (87111/200000)⟩, ⟨689, false, (409201/1000000)⟩, ⟨89, true, (371391/500000)⟩, ⟨48, true, (89073/250000)⟩, ⟨369, false, (322093/1000000)⟩, ⟨124, true, (704877/1000000)⟩, ⟨39, true, (714703/1000000)⟩, ⟨378, true, (6127/50000)⟩, ⟨368, true, (100273/1000000)⟩, ⟨679, true, (114853/1000000)⟩, ⟨69, true, (187147/500000)⟩, ⟨236, true, (34187/250000)⟩, ⟨379, true, (46281/200000)⟩, ⟨146, false, (615181/1000000)⟩, ⟨379, false, (354667/1000000)⟩, ⟨37, true, (385821/1000000)⟩, ⟨36, false, (244833/1000000)⟩, ⟨29, true, (93237/250000)⟩, ⟨369, true, (50717/250000)⟩, ⟨269, true, (143887/1000000)⟩, ⟨126, true, (84157/500000)⟩, ⟨36, true, (137101/1000000)⟩, ⟨389, true, (56499/500000)⟩, ⟨38, true, (51111/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨27, false, (295497/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52638162861/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52010936451/63001000000)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (65862345033749/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 24, 26, 27, 28, 30, 33, 35, 38, 39, 43, 44, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 90, 91] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 55, [46, 14, 40], ⟨139, true, (83481/200000)⟩⟩, ⟨.polynomial 64, [42, 41, 12], ⟨169, true, (300853/1000000)⟩⟩, ⟨.polynomial 72, [59, 14, 21, 25, 37], ⟨26, true, (10311/100000)⟩⟩, ⟨.polynomial 4, [60, 7, 22, 28, 38], ⟨28, true, (64309/500000)⟩⟩, ⟨.polynomial 69, [61, 28, 12, 57, 35], ⟨38, true, (102227/1000000)⟩⟩, ⟨.polynomial 7, [0, 54, 13, 55, 43], ⟨389, true, (28251/250000)⟩⟩, ⟨.polynomial 11, [13, 47, 28, 49, 21], ⟨127, true, (33001/250000)⟩⟩, ⟨.polynomial 12, [30, 5, 19, 54, 13], ⟨16, true, (59033/250000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (59033/250000)⟩, ⟨127, true, (33001/250000)⟩, ⟨389, true, (28251/250000)⟩, ⟨38, true, (102227/1000000)⟩, ⟨28, true, (64309/500000)⟩, ⟨26, true, (10311/100000)⟩, ⟨169, true, (300853/1000000)⟩, ⟨139, true, (83481/200000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 73, [31, 19, 20, 53, 14], ⟨67, true, (981/6250)⟩⟩, ⟨.polynomial 65, [64, 29, 21, 19, 12], ⟨36, true, (5513/40000)⟩⟩, ⟨.polynomial 65, [28, 13, 65, 30, 22], ⟨368, false, (217261/1000000)⟩⟩, ⟨.polynomial 70, [24, 9, 32, 58, 17], ⟨126, true, (6771/40000)⟩⟩, ⟨.polynomial 13, [29, 63, 66, 13, 28], ⟨27, true, (188953/1000000)⟩⟩, ⟨.polynomial 59, [21, 64, 67, 13, 52], ⟨379, true, (23143/100000)⟩⟩, ⟨.polynomial 16, [22, 58, 40, 63, 48], ⟨359, true, (87703/500000)⟩⟩, ⟨.polynomial 20, [0, 12, 41, 28, 23, 67, 52], ⟨269, true, (28817/200000)⟩⟩]
def state76 : List Endpoint := [⟨269, true, (28817/200000)⟩, ⟨359, true, (87703/500000)⟩, ⟨379, true, (23143/100000)⟩, ⟨27, true, (188953/1000000)⟩, ⟨126, true, (6771/40000)⟩, ⟨368, false, (217261/1000000)⟩, ⟨36, true, (5513/40000)⟩, ⟨67, true, (981/6250)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 25, [19, 52, 71, 15, 20, 63, 28], ⟨138, false, (54159/125000)⟩⟩, ⟨.polynomial 74, [68, 7, 71, 30, 36, 62, 46], ⟨369, true, (20379/100000)⟩⟩, ⟨.polynomial 77, [73, 4, 22, 63, 30, 27, 46], ⟨689, true, (553/2000)⟩⟩, ⟨.polynomial 29, [14, 30, 13, 10, 23, 64, 54], ⟨678, true, (59123/500000)⟩⟩, ⟨.polynomial 30, [7, 74, 71], ⟨29, true, (374953/1000000)⟩⟩, ⟨.polynomial 67, [11, 13, 68], ⟨13, true, (466957/1000000)⟩⟩, ⟨.polynomial 31, [50, 13, 67], ⟨36, false, (243593/1000000)⟩⟩, ⟨.polynomial 79, [0, 78, 12], ⟨38, false, (183927/500000)⟩⟩]
def state77 : List Endpoint := [⟨38, false, (183927/500000)⟩, ⟨36, false, (243593/1000000)⟩, ⟨13, true, (466957/1000000)⟩, ⟨29, true, (374953/1000000)⟩, ⟨678, true, (59123/500000)⟩, ⟨689, true, (553/2000)⟩, ⟨369, true, (20379/100000)⟩, ⟨138, false, (54159/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨38, false, (183927/500000)⟩, ⟨13, true, (466957/1000000)⟩, ⟨29, true, (374953/1000000)⟩, ⟨678, true, (59123/500000)⟩, ⟨689, true, (553/2000)⟩, ⟨369, true, (20379/100000)⟩, ⟨138, false, (54159/125000)⟩, ⟨269, true, (28817/200000)⟩, ⟨359, true, (87703/500000)⟩, ⟨27, true, (188953/1000000)⟩, ⟨126, true, (6771/40000)⟩, ⟨36, true, (5513/40000)⟩, ⟨67, true, (981/6250)⟩, ⟨127, true, (33001/250000)⟩, ⟨28, true, (64309/500000)⟩, ⟨169, true, (300853/1000000)⟩, ⟨237, true, (13391/40000)⟩, ⟨235, true, (87111/200000)⟩, ⟨48, true, (89073/250000)⟩, ⟨69, true, (187147/500000)⟩, ⟨236, true, (34187/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨37, false, (493553/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (120374171433/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (3939088467/6250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 20, 22, 25, 26, 29, 36, 37, 50, 51, 52, 54, 56, 57, 61, 63, 64, 66, 67, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 80, [11, 19, 5], ⟨39, true, (715909/1000000)⟩⟩, ⟨.polynomial 81, [41, 20, 5], ⟨89, true, (371897/500000)⟩⟩, ⟨.polynomial 82, [22, 12, 35], ⟨123, true, (399023/1000000)⟩⟩, ⟨.polynomial 36, [23, 10, 8], ⟨239, true, (484623/1000000)⟩⟩, ⟨.polynomial 83, [17, 40, 33], ⟨129, true, (79501/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [33, 41, 44, 14, 19, 31], ⟨78, false, (513067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [34, 42, 45, 15, 47, 23, 14], ⟨357, true, (156753/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [35, 43, 46, 16, 6, 3], ⟨379, true, (5797/25000)⟩⟩]
def state78 : List Endpoint := [⟨379, true, (5797/25000)⟩, ⟨357, true, (156753/500000)⟩, ⟨78, false, (513067/1000000)⟩, ⟨129, true, (79501/250000)⟩, ⟨239, true, (484623/1000000)⟩, ⟨123, true, (399023/1000000)⟩, ⟨89, true, (371897/500000)⟩, ⟨39, true, (715909/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [31, 40, 20, 19, 49, 1], ⟨356, true, (41261/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 12, 49, 21, 51, 25, 47], ⟨236, true, (17103/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,5, true⟩, [36, 14, 29, 50, 37, 44, 34], ⟨356, false, (224691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [36, 2, 48, 1, 13, 10, 32], ⟨69, true, (187521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [37, 3, 49, 2, 48, 4, 34], ⟨679, true, (22983/200000)⟩⟩]
def state79 : List Endpoint := [⟨679, true, (22983/200000)⟩, ⟨69, true, (187521/500000)⟩, ⟨356, false, (224691/500000)⟩, ⟨236, true, (17103/125000)⟩, ⟨356, true, (41261/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-374953/1000000),[])]
def factor1 : Polynomial := [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10]), ((183927/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-715909/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-466957/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-89073/250000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-371897/500000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-87111/200000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-484623/1000000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-79501/250000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5]), ((54159/125000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-17103/125000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-13391/40000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-22983/200000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-187521/500000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (134165889/100000000)
end CoordinateRelation31
def factor31 : Polynomial := [((224691/500000),[4, 13]), ((89227689/100000000),[2, 13]), ((-224691/500000),[12]), ((-89227689/100000000),[2]), ((-134165889/100000000),[6, 13]), ((134165889/100000000),[6]), ((134165889/100000000),[7, 12]), ((-134165889/100000000),[4, 7])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
def factor34 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-399023/1000000),[])]
def factor35 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-300853/1000000),[])]
def factor36 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-5513/40000),[])]
def factor37 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (374953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((374953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, false, (183927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,8)) ≤ (((183927/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (715909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((715909/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (466957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((466957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (89073/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((89073/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (371897/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((371897/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (87111/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((87111/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (484623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((484623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (79501/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((79501/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨138, false, (54159/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,8)) ≤ (((54159/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (17103/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((17103/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (13391/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((13391/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (22983/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((22983/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (187521/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((187521/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (1097/2000) (3049/10000) (134165889/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (1097/2000) (300853/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (300853/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (224691/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((224691/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (399023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((399023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (300853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((300853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (5513/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((5513/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((81927/500000),(219427/1000000)), ((294643/1000000),(21037/62500)), ((100111/125000),(431109/500000)), ((157673/250000),(30599/40000)), ((364183/500000),(30599/40000)), ((373193/500000),(769407/1000000)), ((482879/1000000),(1261/2500)), ((62061/250000),(141887/500000)), ((65579/250000),(355459/1000000)), ((294493/500000),(373337/500000)), ((932417/1000000),1), ((163619/1000000),(59961/250000)), ((90417/250000),(398277/1000000)), ((963689/1000000),1)]

def box0 : Box := [((31/251),(343739/1000000)), ((48437/200000),(440987/1000000)), ((742347/1000000),(220/251)), ((479797/1000000),(220/251)), ((529671/1000000),(220/251)), ((656261/1000000),(220/251)), ((348791/1000000),(110777/200000)), ((43301/200000),(39741/100000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(48767/100000)), ((31/251),(528279/1000000)), ((865853/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(48437/200000)⟩, ⟨1,11,false,(48767/100000)⟩, ⟨2,0,false,(461167/1000000)⟩, ⟨2,2,true,(742347/1000000)⟩, ⟨2,13,true,(865853/1000000)⟩, ⟨3,0,false,(343739/1000000)⟩, ⟨3,5,true,(656261/1000000)⟩, ⟨4,3,true,(479797/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(343739/1000000)), ((48437/200000),(6123/15625)), ((742347/1000000),(436291/500000)), ((253783/500000),(220/251)), ((529671/1000000),(220/251)), ((656261/1000000),(220/251)), ((348791/1000000),(110777/200000)), ((43301/200000),(39741/100000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((17831/20000),1), ((18327/125000),(48767/100000)), ((279313/1000000),(528279/1000000)), ((867299/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(867299/1000000)⟩, ⟨6,11,true,(18327/125000)⟩, ⟨7,1,false,(22047/50000)⟩, ⟨8,1,false,(6123/15625)⟩, ⟨9,12,true,(279313/1000000)⟩, ⟨10,2,false,(436291/500000)⟩, ⟨10,3,true,(253783/500000)⟩, ⟨10,10,true,(17831/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(343739/1000000)), ((48437/200000),(6123/15625)), ((742347/1000000),(436291/500000)), ((253783/500000),(220/251)), ((549867/1000000),(220/251)), ((656261/1000000),(844269/1000000)), ((348791/1000000),(107621/200000)), ((54261/250000),(39741/100000)), ((30803/200000),(193697/500000)), ((265527/500000),(156699/200000)), ((17831/20000),1), ((18327/125000),(19291/40000)), ((279313/1000000),(528279/1000000)), ((174381/200000),1)]
def cutGroup2 : List Cut := [⟨11,11,false,(19291/40000)⟩, ⟨12,4,true,(549867/1000000)⟩, ⟨12,5,false,(844269/1000000)⟩, ⟨12,13,true,(174381/200000)⟩, ⟨13,7,true,(54261/250000)⟩, ⟨14,6,false,(107621/200000)⟩, ⟨15,9,true,(265527/500000)⟩, ⟨16,8,false,(193697/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(343739/1000000)), ((48437/200000),(6123/15625)), ((742347/1000000),(436291/500000)), ((253783/500000),(844269/1000000)), ((549867/1000000),(436291/500000)), ((656261/1000000),(844269/1000000)), ((460093/1000000),(107621/200000)), ((112283/500000),(39741/100000)), ((44287/200000),(193697/500000)), ((265527/500000),(763753/1000000)), ((17831/20000),1), ((18327/125000),(19291/40000)), ((279313/1000000),(528279/1000000)), ((872931/1000000),1)]
def cutGroup3 : List Cut := [⟨17,9,false,(763753/1000000)⟩, ⟨18,7,true,(112283/500000)⟩, ⟨19,8,true,(44287/200000)⟩, ⟨20,6,true,(404279/1000000)⟩, ⟨21,6,true,(460093/1000000)⟩, ⟨21,13,true,(872931/1000000)⟩, ⟨22,3,false,(844269/1000000)⟩, ⟨23,4,false,(436291/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((73763/500000),(343739/1000000)), ((48437/200000),(6123/15625)), ((742347/1000000),(433261/500000)), ((127119/250000),(105203/125000)), ((289297/500000),(433261/500000)), ((656261/1000000),(105203/125000)), ((460093/1000000),(107621/200000)), ((112283/500000),(39741/100000)), ((44287/200000),(193697/500000)), ((265527/500000),(763753/1000000)), ((17831/20000),1), ((73763/500000),(19291/40000)), ((279313/1000000),(528279/1000000)), ((872931/1000000),1)]
def cutGroup4 : List Cut := [⟨24,0,true,(73763/500000)⟩, ⟨25,11,true,(73763/500000)⟩, ⟨26,2,false,(433261/500000)⟩, ⟨26,3,true,(127119/250000)⟩, ⟨27,4,false,(433261/500000)⟩, ⟨28,3,false,(105203/125000)⟩, ⟨29,5,false,(105203/125000)⟩, ⟨30,4,true,(289297/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((74479/500000),(151369/500000)), ((294643/1000000),(6123/15625)), ((748749/1000000),(433261/500000)), ((127119/250000),(105203/125000)), ((289297/500000),(433261/500000)), ((171961/250000),(105203/125000)), ((460093/1000000),(107621/200000)), ((112283/500000),(167473/500000)), ((44287/200000),(193697/500000)), ((265527/500000),(763753/1000000)), ((17831/20000),1), ((73763/500000),(46559/100000)), ((279313/1000000),(528279/1000000)), ((884331/1000000),1)]
def cutGroup5 : List Cut := [⟨31,7,false,(167473/500000)⟩, ⟨32,0,true,(74479/500000)⟩, ⟨0,1,true,(294643/1000000)⟩, ⟨1,11,false,(46559/100000)⟩, ⟨2,2,true,(748749/1000000)⟩, ⟨2,13,true,(884331/1000000)⟩, ⟨3,0,false,(151369/500000)⟩, ⟨3,5,true,(171961/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((74479/500000),(151369/500000)), ((294643/1000000),(381899/1000000)), ((389633/500000),(433261/500000)), ((127119/250000),(105203/125000)), ((318971/500000),(433261/500000)), ((34887/50000),(105203/125000)), ((460093/1000000),(107621/200000)), ((112283/500000),(167473/500000)), ((44287/200000),(193697/500000)), ((265527/500000),(763753/1000000)), ((17831/20000),1), ((162621/1000000),(46559/100000)), ((72581/250000),(507893/1000000)), ((178399/200000),1)]
def cutGroup6 : List Cut := [⟨5,13,true,(178399/200000)⟩, ⟨33,4,true,(318971/500000)⟩, ⟨33,12,false,(507893/1000000)⟩, ⟨6,11,true,(162621/1000000)⟩, ⟨8,1,false,(381899/1000000)⟩, ⟨8,2,true,(389633/500000)⟩, ⟨34,5,true,(34887/50000)⟩, ⟨9,12,true,(72581/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((74479/500000),(151369/500000)), ((294643/1000000),(381899/1000000)), ((389633/500000),(172607/200000)), ((291971/500000),(105203/125000)), ((318971/500000),(433261/500000)), ((34887/50000),(419299/500000)), ((460093/1000000),(107621/200000)), ((240721/1000000),(167473/500000)), ((44287/200000),(193697/500000)), ((265527/500000),(763753/1000000)), ((932417/1000000),1), ((162621/1000000),(420303/1000000)), ((151203/500000),(507893/1000000)), ((28323/31250),1)]
def cutGroup7 : List Cut := [⟨10,2,false,(172607/200000)⟩, ⟨10,3,true,(291971/500000)⟩, ⟨10,10,true,(932417/1000000)⟩, ⟨10,11,false,(420303/1000000)⟩, ⟨12,5,false,(419299/500000)⟩, ⟨12,13,true,(28323/31250)⟩, ⟨13,7,true,(240721/1000000)⟩, ⟨35,12,true,(151203/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((74479/500000),(150843/500000)), ((294643/1000000),(381899/1000000)), ((100111/125000),(172607/200000)), ((291971/500000),(105203/125000)), ((318971/500000),(433261/500000)), ((373193/500000),(419299/500000)), ((460093/1000000),(1261/2500)), ((240721/1000000),(141887/500000)), ((44287/200000),(355459/1000000)), ((294493/500000),(373337/500000)), ((932417/1000000),1), ((162621/1000000),(420303/1000000)), ((151203/500000),(507893/1000000)), ((28323/31250),1)]
def cutGroup8 : List Cut := [⟨14,2,true,(100111/125000)⟩, ⟨14,5,true,(373193/500000)⟩, ⟨14,6,false,(1261/2500)⟩, ⟨14,7,false,(141887/500000)⟩, ⟨15,9,true,(294493/500000)⟩, ⟨16,8,false,(355459/1000000)⟩, ⟨17,9,false,(373337/500000)⟩, ⟨36,0,false,(150843/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((74479/500000),(219427/1000000)), ((294643/1000000),(21037/62500)), ((100111/125000),(172607/200000)), ((291971/500000),(105203/125000)), ((318971/500000),(30599/40000)), ((373193/500000),(419299/500000)), ((14777/31250),(1261/2500)), ((62061/250000),(141887/500000)), ((65579/250000),(355459/1000000)), ((294493/500000),(373337/500000)), ((932417/1000000),1), ((162621/1000000),(59961/250000)), ((151203/500000),(499141/1000000)), ((28323/31250),1)]
def cutGroup9 : List Cut := [⟨18,0,false,(219427/1000000)⟩, ⟨18,7,true,(62061/250000)⟩, ⟨18,11,false,(59961/250000)⟩, ⟨19,8,true,(65579/250000)⟩, ⟨19,12,false,(499141/1000000)⟩, ⟨20,1,false,(21037/62500)⟩, ⟨20,4,false,(30599/40000)⟩, ⟨20,6,true,(14777/31250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((163619/1000000),(219427/1000000)), ((294643/1000000),(21037/62500)), ((100111/125000),(431109/500000)), ((157673/250000),(419299/500000)), ((318971/500000),(30599/40000)), ((373193/500000),(419299/500000)), ((482879/1000000),(1261/2500)), ((62061/250000),(141887/500000)), ((65579/250000),(355459/1000000)), ((294493/500000),(373337/500000)), ((932417/1000000),1), ((163619/1000000),(59961/250000)), ((90417/250000),(499141/1000000)), ((963689/1000000),1)]
def cutGroup10 : List Cut := [⟨37,12,true,(90417/250000)⟩, ⟨21,6,true,(482879/1000000)⟩, ⟨21,13,true,(963689/1000000)⟩, ⟨22,3,false,(419299/500000)⟩, ⟨24,0,true,(163619/1000000)⟩, ⟨25,11,true,(163619/1000000)⟩, ⟨26,2,false,(431109/500000)⟩, ⟨26,3,true,(157673/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨28,3,false,(769407/1000000)⟩, ⟨29,4,true,(364183/500000)⟩, ⟨29,5,false,(769407/1000000)⟩, ⟨29,12,false,(398277/1000000)⟩, ⟨38,3,false,(30599/40000)⟩, ⟨32,0,true,(81927/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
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
  exact coordinate_false p hbox hs hstate79


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmppmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmppmm
